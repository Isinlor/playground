import type { Item } from '@orodlin/server/db/schema'
import type { Fighter, MonsterSpec } from '@orodlin/server/modules/combat/engine'
import type { Stat } from '@orodlin/shared'
import { eq, inArray, isNotNull } from 'drizzle-orm'
import { db, type Hero, schema } from './hero.ts'

const engine = await import('@orodlin/server/modules/combat/engine')
const { monsterSpec } = await import('@orodlin/server/modules/combat/monsters')
const { apGains } = await import('@orodlin/server/modules/combat/growth')
const { DEFAULT_RULES, fightOut, fullActionPoints, refresh, spoils, staffDice, summon } = engine

/** Rozwój postaci: walki na arenie, trening w szkole, Astralne Punkty i ekwipunek. */

export interface Prey {
  id: number
  name: string
  level: number
  town: 'altara' | 'ardulith'
  count: number
  spec: MonsterSpec
  /** Energia za jedną walkę i doświadczenie, jakie daje jej punkt. */
  cost: number
  expPerEnergy: number
  chosenAt: { level: number; might: number }
}
const HERDS = [1, 2, 4, 8, 14, 20]
const TRIALS = 16
const LONGEST_CHAIN = 40
const silent = () => {}

/** Ile walk z rzędu wygrywa ten gracz, zanim przegra albo zremisuje. */
function chain(fighter: Fighter, spec: MonsterSpec, count: number, limit: number) {
  const hero = structuredClone(fighter)
  let wins = 0
  while (wins < limit) {
    hero.actionPoints = fullActionPoints(hero)
    if (hero.gear.staff) {
      const roll = () => 1 + Math.floor(Math.random() * staffDice(hero.gear.staff!))
      hero.staffRolls = { attack: roll(), defence: roll() }
    }
    refresh(hero)
    const herd = summon(spec, count)
    fightOut([hero], [herd], DEFAULT_RULES, silent)
    if (hero.hp <= 0 || herd.hp > 0) break
    wins++
  }
  return { wins, mana: Math.max(0, fighter.mana - hero.mana) / Math.max(1, wins) }
}
/** Bezpieczna liczba walk z rzędu, czyli najgorszy wynik z kilku prób. */
function safeChain(fighter: Fighter, prey: Pick<Prey, 'spec' | 'count'>, limit: number) {
  let wins = limit
  let mana = 0
  for (let i = 0; i < TRIALS && wins > 0; i++) {
    const trial = chain(fighter, prey.spec, prey.count, limit)
    wins = Math.min(wins, trial.wins)
    mana = Math.max(mana, trial.mana)
  }
  return { wins, mana }
}

let arena: (typeof schema.monsters.$inferSelect)[] | undefined
async function arenaMonsters() {
  arena ??= await db
    .select()
    .from(schema.monsters)
    .where(inArray(schema.monsters.location, ['altara', 'ardulith']))
  return arena
}
const MANA_PER_ENERGY = 50
export const might = ({ me }: Hero): number =>
  me.strength + me.agility + me.speed + me.endurance + me.intelligence + me.willpower

/** Szuka przeciwnika, który daje najwięcej doświadczenia, a nie zagraża życiu. */
async function choosePrey(hero: Hero): Promise<Prey | null> {
  const { me } = hero
  const fighter = await hero.fighter()
  fighter.hp = me.maxHp
  const canTravel = me.gold > 30_000
  const options = (await arenaMonsters())
    .filter(({ location, level }) => (canTravel || location === me.location) && level <= me.level * 6 + 5)
    .flatMap((monster) => {
      const spec = monsterSpec(monster, me)
      return HERDS.map((count): Prey => {
        const { exp } = spoils(me.level, [{ ...summon(spec, count), exp: (spec.expMin + spec.expMax) / 2 }])
        const cost = (1 + spec.level / 5) * count
        const town = monster.location as Prey['town']
        const bonus = town === me.location ? 1.05 : 1
        const chosenAt = { level: me.level, might: might(hero) }
        return {
          id: monster.id,
          name: monster.name,
          level: monster.level,
          town,
          count,
          spec,
          cost,
          expPerEnergy: (exp / cost) * bonus,
          chosenAt,
        }
      })
    })
    .filter(({ cost }) => cost <= hero.energy)
    .sort((a, b) => b.expPerEnergy - a.expPerEnergy)
  let best: Prey | null = null
  let bestYield = 0
  for (const prey of options) {
    if (prey.expPerEnergy <= bestYield) break
    const { wins, mana } = safeChain(fighter, prey, 2)
    if (!wins) continue
    // Mag odzyskuje manę odpoczynkiem, a ten też kosztuje energię.
    const real = (prey.expPerEnergy * prey.cost) / (prey.cost + mana / (MANA_PER_ENERGY * me.level))
    if (real > bestYield) [best, bestYield] = [prey, real]
  }
  return best
}

const prey = new WeakMap<Hero, Prey>()
export const preyOf = (hero: Hero) => prey.get(hero)

/** Poluje za podaną energię. */
export async function hunt(hero: Hero, budget: number): Promise<void> {
  let left = budget
  for (let round = 0; round < 60 && left > 0; round++) {
    if (!(await prepare(hero))) return
    let target = prey.get(hero)
    const grown =
      target && (hero.me.level > target.chosenAt.level * 1.04 || might(hero) > target.chosenAt.might * 1.06)
    if (!target || grown) {
      const found = await choosePrey(hero)
      if (!found) return
      prey.set(hero, found)
      target = found
    }
    if (target.town !== hero.me.location && !(await hero.goTo(target.town))) return
    const affordable = Math.floor(Math.min(left, hero.energy) / target.cost)
    if (!affordable) return
    const { wins } = safeChain(await hero.fighter(), target, Math.min(affordable, LONGEST_CHAIN))
    if (!wins) {
      prey.delete(hero)
      continue
    }
    const repeat = Math.max(1, Math.min(affordable, Math.floor(wins * 0.75)))
    const before = hero.energy
    await hero.act('combat.arena.quickFight', { monsterId: target.id, count: target.count, repeat })
    left -= before - hero.energy
  }
}

// --- przygotowanie do walki ----------------------------------------------------------------------
const SPARE_QUIVERS = 12

/** Leczy, naprawia i uzupełnia zapasy. Zwraca, czy gracz może walczyć. */
export async function prepare(hero: Hero): Promise<boolean> {
  if (!(await hero.heal(0.7))) return false
  const worn = await hero.worn()
  if (
    worn.some(({ durability, maxDurability, type }) => type !== 'arrows' && durability < maxDurability * 0.5)
  ) {
    await hero.attempt('equipment.repairWorn')
  }
  if (hero.profile.style === 'bow') await fillQuiver(hero, worn)
  if (hero.profile.style === 'spell') await meditate(hero)
  const armed = worn.some(({ type }) => type === 'weapon' || type === 'bow')
  if (hero.profile.style !== 'spell' && !armed) await outfit(hero)
  return true
}
async function fillQuiver(hero: Hero, worn: Item[]): Promise<void> {
  const quiver = worn.find(({ type }) => type === 'arrows')
  if (quiver && quiver.durability >= 25) return
  const spare = (await hero.items())
    .filter(({ type, place }) => type === 'arrows' && place === 'backpack')
    .sort((a, b) => b.power - a.power)
  if (spare.reduce((sum, { amount }) => sum + amount, 0) < 2) await outfit(hero)
  if (quiver && (await hero.attempt('equipment.fillQuiver'))) return
  if (spare[0]) await hero.attempt('equipment.equip', { id: spare[0].id })
}
async function meditate(hero: Hero): Promise<void> {
  const { me } = hero
  const { missing, perRest } = await hero.ask<{ missing: number; perRest: number }>('equipment.restInfo')
  if (missing < me.mana) return
  const times = Math.min(Math.ceil(missing / perRest), Math.floor(me.energy * 2))
  if (times > 0) await hero.attempt('equipment.rest', { times })
}

/** Rozdaje Astralne Punkty tak, by cechy trzymały się docelowych proporcji. */
export async function spendAstralPoints(hero: Hero): Promise<void> {
  const { me, profile } = hero
  if (!me.ap || !me.race || !me.class) return
  const gains = apGains(me.race, me.class)
  const wanted = Object.entries(profile.shares) as [Stat, number][]
  const stats = Object.fromEntries(wanted.map(([stat]) => [stat, me[stat]])) as Record<Stat, number>
  const points = { strength: 0, agility: 0, intelligence: 0, willpower: 0, speed: 0, endurance: 0 }
  for (let i = 0; i < me.ap; i++) {
    const [stat] = wanted.reduce((low, next) =>
      stats[next[0]] / next[1] < stats[low[0]] / low[1] ? next : low,
    )
    points[stat]++
    stats[stat] += gains[stat]
  }
  await hero.act('combat.astralPoints.spend', points)
}
/** Szkoli najbardziej zaniedbaną cechę. */
export async function train(hero: Hero, energy: number): Promise<void> {
  const times = Math.floor(Math.min(energy, hero.energy) / 10)
  if (times < 1 || !(await hero.heal(0.1))) return
  const wanted = Object.entries(hero.profile.shares) as [Stat, number][]
  const [stat] = wanted.reduce((low, next) =>
    hero.me[next[0]] / next[1] < hero.me[low[0]] / low[1] ? next : low,
  )
  await hero.act('combat.training.train', { stat, times })
}

// --- zakupy --------------------------------------------------------------------------------------
/** Część majątku, którą wolno wydać na jeden przedmiot. */
const SPENDING = 0.3
type Ware = typeof schema.itemCatalog.$inferSelect
let wares: Ware[] | undefined
async function shopWares(): Promise<Ware[]> {
  wares ??= await db.select().from(schema.itemCatalog).where(isNotNull(schema.itemCatalog.shop))
  return wares
}

/** Kupuje i zakłada lepszy ekwipunek, jeśli gracza na niego stać i ma siłę go nosić. */
export async function outfit(hero: Hero): Promise<void> {
  if (!hero.alive) return
  if (hero.me.bank > 0) await hero.attempt('bank.withdraw', { amount: hero.me.bank })
  if (hero.profile.style === 'spell') return outfitMage(hero)
  const wares = await shopWares()
  const { level, endurance } = hero.me
  // Każdy cios i unik męczy tym bardziej, im cięższy jest ekwipunek.
  const portable = Math.max(1, Math.min(level, endurance * 0.03))
  const limits: Partial<Record<Item['type'], number>> = {
    ...(hero.profile.style === 'bow' ? { bow: 1, arrows: level } : { weapon: portable }),
    // Łuk zajmuje obie ręce.
    ...(hero.profile.style === 'bow' ? {} : { shield: level }),
    helmet: level,
    ...(endurance < 1500 ? { armor: portable * 2 } : {}),
  }
  for (const [type, limit] of Object.entries(limits) as [Item['type'], number][]) {
    const current = (await hero.worn()).find((item) => item.type === type)
    const best = wares
      .filter(
        (ware) =>
          ware.type === type &&
          (type !== 'weapon' || !ware.twoHanded) &&
          ware.minLevel <= Math.min(limit, level),
      )
      .filter(({ value }) => value <= hero.me.gold * SPENDING || (!current && value <= hero.me.gold))
      .sort((a, b) => b.minLevel - a.minLevel)[0]
    if (!best) continue
    if (type === 'arrows') {
      await stockUpArrows(hero, best, current)
      continue
    }
    if (current && current.minLevel >= best.minLevel) continue
    if (!(await hero.attempt('equipment.buy', { id: best.id, amount: 1 }))) continue
    const bought = (await hero.items()).find((item) => item.place === 'backpack' && item.name === best.name)
    if (bought) await hero.attempt('equipment.equip', { id: bought.id })
  }
}
/** Tyle pełnych kołczanów łucznik zabiera na Strażnika: sto tysięcy życia to setki strzałów. */
const GREAT_BATTLE_QUIVERS = 25
export async function stockForGuardian(hero: Hero): Promise<void> {
  if (hero.profile.style !== 'bow' || !(await hero.goTo('altara'))) return
  const shelf = await shopWares()
  const spare = (await hero.items())
    .filter(({ type, place }) => type === 'arrows' && place === 'backpack')
    .reduce((sum, { amount }) => sum + amount, 0)
  const amount = GREAT_BATTLE_QUIVERS - spare
  if (amount <= 0) return
  const best = shelf
    .filter((ware) => ware.type === 'arrows' && ware.minLevel <= hero.me.level)
    .filter(({ value }) => value * 40 * amount <= hero.me.gold)
    .sort((a, b) => b.minLevel - a.minLevel)[0]
  if (best) await hero.attempt('equipment.buyArrows', { id: best.id, unit: 'quiver', amount })
  const quiver = (await hero.worn()).find(({ type }) => type === 'arrows')
  const bought = (await hero.items()).find(({ type, place }) => type === 'arrows' && place === 'backpack')
  if (!quiver && bought) await hero.attempt('equipment.equip', { id: bought.id })
}
async function stockUpArrows(hero: Hero, best: Ware, current: Item | undefined): Promise<void> {
  const owned = (await hero.items()).filter(({ type, place }) => type === 'arrows' && place === 'backpack')
  const spare = owned.reduce((sum, { amount }) => sum + amount, 0)
  if (spare >= SPARE_QUIVERS && current && current.minLevel >= best.minLevel) return
  // Strzał idzie wiele, więc kupuje się takie, których starczy na dłużej.
  const cheap = (await shopWares())
    .filter((ware) => ware.type === 'arrows' && ware.minLevel <= hero.me.level)
    .filter(({ value }) => value * SPARE_QUIVERS * 40 <= hero.me.gold || value <= 130)
    .sort((a, b) => b.minLevel - a.minLevel)[0]
  if (!cheap || spare >= SPARE_QUIVERS) return
  const amount = Math.min(SPARE_QUIVERS, Math.floor(hero.me.gold / cheap.value))
  if (amount) await hero.attempt('equipment.buyArrows', { id: cheap.id, unit: 'quiver', amount })
  if (current) return
  const bought = (await hero.items()).find(({ type, place }) => type === 'arrows' && place === 'backpack')
  if (bought) await hero.attempt('equipment.equip', { id: bought.id })
}

/** Tyle strzałów wytrzymuje łuk kompozytowy; zwykły pęka po czterdziestu. */
const LASTING = 600
const BOW_PLAN = 'Łuk ćwiczebny'
/**
 * Łuk zużywa się przy każdym strzale, a w walce ze Strażnikiem wolniejszy łucznik nie zdąży go zmienić.
 * Dlatego sam struga łuk kompozytowy: najpierw nabiera wprawy na leszczynie.
 */
async function carveBow(hero: Hero): Promise<void> {
  const lasting = async () =>
    (await hero.items()).find((item) => item.type === 'bow' && item.maxDurability >= LASTING)
  if (hero.me.level < 60 || (await lasting())) return
  const { pine, hazel, yew, elm } = await hero.stock()
  if (Math.min(pine, hazel - 200, yew, elm) < 60 || !(await hero.goTo('altara'))) return
  const [plan] = await db.select().from(schema.craftPlans).where(eq(schema.craftPlans.name, BOW_PLAN))
  await hero.attempt('crafting.sawmill.buyPlan', { planId: plan!.id })
  const planId = plan!.id
  if (hero.me.fletching < 1 && hero.energy >= 100) {
    await hero.attempt('crafting.sawmill.carve', { planId, wood: 'hazel', energy: 100 })
  }
  for (let i = 0; i < 3 && hero.energy >= 10 && !(await lasting()); i++) {
    await hero.attempt('crafting.sawmill.carve', { planId, wood: 'composite', energy: 10 })
  }
  const bow = await lasting()
  if (bow) await hero.act('equipment.equip', { id: bow.id })
  await hero.attempt('equipment.sellGroup', { group: 'weapons' })
}

interface Tower {
  spells: { id: number; kind: string; level: number; price: number; known: boolean }[]
  staffs: Ware[]
  capes: Ware[]
}
async function outfitMage(hero: Hero): Promise<void> {
  const tower = await hero.ask<Tower>('magic.tower.overview')
  const affordable = (price: number) => price <= hero.me.gold * (hero.me.level < 100 ? 0.5 : 0.95)
  for (const kind of ['battle', 'defence']) {
    const known = tower.spells.filter((spell) => spell.kind === kind)
    const best = known
      .filter(({ level, price }) => level <= hero.me.level && affordable(price))
      .sort((a, b) => b.level - a.level)[0]
    if (!best || best.known || known.some((spell) => spell.known && spell.level > best.level)) continue
    await hero.act('magic.tower.buySpell', { id: best.id })
    await hero.act('magic.spellbook.activate', { spellId: best.id })
  }
  for (const [type, goods] of [
    ['staff', tower.staffs],
    ['cape', tower.capes],
  ] as const) {
    const current = (await hero.worn()).find((item) => item.type === type)
    const best = goods
      .filter(({ minLevel, value }) => minLevel <= hero.me.level && affordable(value))
      .sort((a, b) => b.minLevel - a.minLevel)[0]
    if (!best || (current && current.minLevel >= best.minLevel)) continue
    await hero.act('magic.tower.buyItem', { id: best.id })
    const bought = (await hero.items()).find((item) => item.place === 'backpack' && item.name === best.name)
    if (bought) await hero.act('equipment.equip', { id: bought.id })
  }
}

/** Zwykły dzień: Astralne Punkty, zakupy, a potem na zmianę szkoła i arena. */
export async function growthDay(hero: Hero, schooling = 0.5): Promise<void> {
  if (!(await hero.heal(0.1))) return
  await spendAstralPoints(hero)
  if (hero.me.location !== 'altara' && hero.me.location !== 'ardulith') {
    if (!(await hero.goTo('altara'))) return
  }
  await outfit(hero)
  if (hero.profile.style === 'bow') await carveBow(hero)
  // Nowa broń, zniszczona zbroja albo wyższy poziom zmieniają to, z kim warto walczyć.
  prey.delete(hero)
  const energy = hero.energy
  await hunt(hero, energy * (1 - schooling))
  await train(hero, hero.energy)
}
