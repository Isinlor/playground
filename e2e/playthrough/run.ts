import { appendFileSync } from 'node:fs'
import type { Encounter } from '@orodlin/server/core/world'
import type { TurnFight } from '@orodlin/server/modules/combat/turn-fight'
import { desc, eq } from 'drizzle-orm'
import { ModernPlayer } from '../parity/modern.ts'
import { saveWinner } from '../parity/winners.ts'
import { growthDay, might, preyOf, stockForGuardian } from './growth.ts'
import { db, Hero, type Profile, Refusal, schema, sqlClient } from './hero.ts'
import { Guild } from './machine.ts'
import { heroOdds } from './trials.ts'

const { runReset } = await import('@orodlin/server/core/resets')
const { getSetting } = await import('@orodlin/server/core/settings')
const { grantRole } = await import('@orodlin/server/core/permissions')
const { knownBattleSpells } = await import('@orodlin/server/modules/combat/fighter')

/**
 * Cała gra od pierwszego dnia do obu głównych celów, rozegrana trzema postaciami przez publiczne API:
 * bez zmian w bazie i z prawdziwymi kośćmi. Pierwsza era: cała trójka buduje Astralną Machinę i każdy
 * pokonuje Strażnika Skarbu, a skarb zabiera wojownik. W kolejnych erach robią to barbarzynka i czarodziejka.
 */
const SMALL_RESETS = 10
/** Energia rośnie najwyżej przez tydzień, więc przy samym rozwoju wystarczy grać co parę dni. */
const VISITS = 3
const EARLY_DAYS = 30

const WARRIOR: Profile = {
  name: 'Borwid',
  class: 'warrior',
  race: 'dwarf',
  gender: 'male',
  deity: 'yala',
  style: 'bow',
  shares: { strength: 0.4, endurance: 0.52, agility: 0.08 },
}
const BARBARIAN: Profile = {
  name: 'Grzmisława',
  class: 'barbarian',
  race: 'dwarf',
  gender: 'female',
  deity: 'yala',
  style: 'sword',
  shares: { strength: 0.49, endurance: 0.46, agility: 0.05 },
}
const MAGE: Profile = {
  name: 'Mirella',
  class: 'mage',
  race: 'elf',
  gender: 'female',
  deity: 'dintel',
  style: 'spell',
  shares: { intelligence: 0.46, willpower: 0.32, agility: 0.12, speed: 0.04, endurance: 0.06 },
}

const LOG = process.env.PLAYTHROUGH_LOG
const started = Date.now()
function log(text: string): void {
  const line = `[${Math.round((Date.now() - started) / 1000)}s] ${text}`
  console.log(line)
  if (LOG) appendFileSync(LOG, `${line}\n`)
}
function check(condition: unknown, what: string): asserts condition {
  if (!condition) throw new Error(`NIE ZGADZA SIĘ: ${what}`)
  log(`✓ ${what}`)
}

const heroes = [new Hero(WARRIOR), new Hero(BARBARIAN), new Hero(MAGE)] as const
const [warrior, barbarian, mage] = heroes
const today = () => getSetting(db, 'day')
const deadline = started + Number(process.env.PLAYTHROUGH_SECONDS ?? 36_000) * 1000

async function enter(hero: Hero): Promise<void> {
  const known = await db.select().from(schema.players).where(eq(schema.players.email, hero.email))
  if (!known.length) await hero.register()
  await hero.login()
  if (!hero.me.race) await hero.createCharacter()
}
/** Odmowy zdarzają się w grze stale (pożar lasu, zawał w kopalni, śmierć w górach); liczy je raport. */
const refusals = new Map<string, number>()
async function tolerate(hero: Hero, task: () => Promise<void>): Promise<void> {
  try {
    await task()
  } catch (error) {
    if (!(error instanceof Refusal)) throw error
    const key = `${hero.me.class} ${error.message}`
    refusals.set(key, (refusals.get(key) ?? 0) + 1)
  }
}
async function night(): Promise<void> {
  for (let i = 0; i < SMALL_RESETS; i++) await runReset('small')
  await runReset('main')
  for (const hero of heroes) if (hero.me) await hero.look()
}
const portrait = (hero: Hero) => {
  const { me } = hero
  const prey = preyOf(hero)
  return `${me.name} p.${me.level} cechy ${Math.round(might(hero))} złoto ${me.gold} energia ${Math.round(me.energy)}/${Math.round(me.maxEnergy)} łup ${prey ? `${prey.name}(${prey.level})×${prey.count}` : 'brak'} zgony ${hero.deaths.length}`
}

// --- Strażnik Skarbu -----------------------------------------------------------------------------
/** Zbiera brakujące kawałki mapy skarbów w kanałach pod stolicą. */
async function seekMap(hero: Hero, budget: number): Promise<void> {
  let left = budget
  while (hero.me.mapPieces < 10 && left > 0 && hero.energy >= 1) {
    if (!(await hero.heal(0.6)) || !(await hero.goTo('altara'))) return
    const before = hero.energy
    if (!(await hero.attempt('exploration.sewers.explore'))) return
    left -= before - hero.energy
  }
}
/** Odpoczywa, uzupełnia zapasy i idzie za starcem do zamku Pierwszych. */
async function stand(hero: Hero): Promise<void> {
  if (!(await hero.goTo('altara'))) throw new Error(`${hero.me.name} nie dotarł do stolicy`)
  await hero.heal(1)
  await hero.attempt('equipment.repairWorn')
  if (hero.profile.style === 'spell') {
    const { missing, perRest } = await hero.ask<{ missing: number; perRest: number }>('equipment.restInfo')
    const times = Math.min(Math.ceil(missing / perRest), Math.floor(hero.energy * 5))
    if (times > 0) await hero.act('equipment.rest', { times })
  }
  await stockForGuardian(hero)
  const chance = await heroOdds(hero)
  check(chance >= 0.95, `${hero.me.name} idzie na Strażnika z szansą ${chance}`)
  await hero.act('exploration.stable.followOldMan')
  await portray(hero)
}
/** Zapisuje postać sprzed walki, żeby `pnpm parity rozgrywki` mogło powtórzyć jej walkę w PHP. */
async function portray(hero: Hero): Promise<void> {
  const twin = new ModernPlayer(hero.me.name)
  twin.id = hero.id
  const spell = hero.me.class === 'mage' ? (await knownBattleSpells(db, hero.id)).at(-1)!.name : null
  saveWinner({ name: hero.me.name, era: await getSetting(db, 'era'), spell, state: await twin.take() })
}
/** Prawdziwa walka turowa ze Strażnikiem: każda decyzja to osobna akcja gracza. */
async function defeatGuardian(hero: Hero): Promise<boolean> {
  const maxMana = hero.me.mana
  await hero.raw('portal.treasure.fight')
  let actions = 0
  let rounds = 0
  for (let encounter: Encounter | null = await hero.encounter(); encounter?.kind === 'fight'; actions++) {
    rounds = (encounter.state as TurnFight).round
    await hero.fightOn(encounter)
    encounter = await hero.encounter()
    if (actions > 5000) throw new Error('Walka ze Strażnikiem nie ma końca')
  }
  const won = (await hero.encounter())?.kind === 'treasure'
  const { strength, agility, speed, endurance, intelligence, willpower } = hero.me
  const stats = Object.entries({ strength, agility, speed, endurance, intelligence, willpower })
  log(
    `${hero.me.name} ${won ? 'POKONAŁ(A)' : 'przegrał(a) ze'} Strażnika: poziom ${hero.me.level}, ` +
      `${stats.map(([stat, value]) => `${stat} ${Math.round(value)}`).join(', ')}; ` +
      `${rounds} rund, ${actions} decyzji, życie ${hero.me.hp}/${hero.me.maxHp}, mana ${hero.me.mana}/${maxMana}`,
  )
  return won
}
const NO_MAGIC = 'Barbarzyńcy nie mogą korzystać z magicznych przedmiotów.'
async function tryOn(hero: Hero, relic: { id: number; name: string }): Promise<void> {
  if (hero.energy < 1) await runReset('small')
  await hero.look()
  const answerToEquip = await hero.act('equipment.equip', { id: relic.id }).then(
    ({ message }) => message,
    (error) => (error instanceof Refusal ? error.message : Promise.reject(error)),
  )
  const wears = (await hero.worn()).some(({ name }) => name === relic.name)
  // Wszystkie cztery artefakty są magiczne, a barbarzyńca takich nie nosi: dla niego to samo trofeum.
  if (hero.me.class === 'barbarian') {
    check(!wears && answerToEquip.endsWith(NO_MAGIC), `barbarzyńca nie założy artefaktu: ${answerToEquip}`)
  } else check(wears, 'artefakt daje się założyć')
}
const checkHome = ({ me }: Hero) => check(me.location === 'altara', `${me.name} wraca do stolicy`)
async function claim(hero: Hero, prize: string, first: boolean): Promise<void> {
  const answer = await hero.raw('portal.treasure.claim', { prize })
  log(`${hero.me.name} o nagrodzie: ${answer.message}`)
  const [entry] = await db.select().from(schema.famousHeroes).orderBy(desc(schema.famousHeroes.id)).limit(1)
  const items = await hero.items()
  const relic = items.find(({ power, value, magic }) => magic && value === 1 && power >= 500)
  if (!first) {
    check(answer.message === 'Już ktoś wziął przedmiot!' && !relic, 'drugi zwycięzca nic nie dostaje')
    // Zostaje przed pustym skarbcem i sam musi wrócić przez portal.
    check(hero.me.location === 'portal' && !(await hero.encounter()), `${hero.me.name} stoi przed skarbcem`)
    await hero.act('portal.treasure.retreat')
    checkHome(hero)
    return
  }
  check(!(await hero.encounter()), 'nagroda wybrana')
  checkHome(hero)
  check(relic, `${hero.me.name} ma artefakt: ${relic?.name}`)
  check((await getSetting(db, 'heroId')) === hero.id, 'era ma bohatera')
  check(entry?.playerId === hero.id, `galeria bohaterów pamięta: ${entry?.name}, ${entry?.fame}`)
  await tryOn(hero, relic)
}

// --- era ------------------------------------------------------------------------------------------
interface EraPlan {
  players: readonly Hero[]
  machine: boolean
  winner: Hero
  prize: string
}
/** Pokonał już Strażnika i czeka u starca na wybór nagrody. */
const victorious = async (hero: Hero) => (await hero.encounter())?.kind === 'treasure'
async function firstFree(party: readonly Hero[]): Promise<Hero> {
  for (const hero of party) if (hero.alive && !(await hero.encounter())) return hero
  throw new Error('Nikt nie może teraz działać')
}
async function playEra({ players, machine, winner, prize }: EraPlan): Promise<void> {
  const guild = new Guild(players, {
    smith: warrior,
    jeweller: barbarian,
    alchemist: mage,
    smelter: mage,
  })
  if (machine) await guild.resume()
  const ready = new Set<Hero>()
  const waiting = new Set<Hero>()
  // Wznowiona rozgrywka: skarb tej ery już ktoś ma, reszta czeka jeszcze na odpowiedź starca.
  const owner = await getSetting(db, 'heroId')
  if (owner !== null) {
    check(owner === winner.id, `bohaterem ery jest ${winner.me.name}`)
    const relics = (await winner.items()).filter(({ magic, value }) => magic && value === 1)
    check(relics.length === 1, `${winner.me.name} ma artefakt: ${relics[0]?.name}`)
    if (relics[0]!.place === 'backpack') await tryOn(winner, relics[0]!)
    for (const hero of players)
      if (hero !== winner && (await victorious(hero))) await claim(hero, prize, false)
    return
  }
  for (const hero of players) {
    if (!(await victorious(hero))) continue
    waiting.add(hero)
    ready.add(hero)
  }
  let machineDone = !machine
  if (machine && (await getSetting(db, 'astralTribeId')) !== null) {
    machineDone = true
    await checkMachine(guild)
  }
  for (;;) {
    if (Date.now() > deadline) throw new Error('Koniec czasu')
    const day = await today()
    const busy = machine && !machineDone && players.every((hero) => hero.me.level >= 40)
    if (busy && day % 2 === 0) await guildDay(guild, ready)
    else if (day <= EARLY_DAYS || day % VISITS === 0) {
      await Promise.all(
        players
          .filter((hero) => !waiting.has(hero) && (!busy || !ready.has(hero)))
          .map((hero) => growthDay(hero)),
      )
    }
    if (day % 6 === 0) {
      for (const hero of players) {
        if (ready.has(hero) || might(hero) < 28_000) continue
        await stockForGuardian(hero)
        if ((await heroOdds(hero)) < 0.95) continue
        ready.add(hero)
        log(`dzień ${day}: ${hero.me.name} jest gotów na Strażnika`)
      }
    }
    await Promise.all(
      [...ready]
        .filter((hero) => !waiting.has(hero))
        .map((hero) => seekMap(hero, machineDone ? 10_000 : 100)),
    )
    if (day % 25 === 0) {
      log(`dzień ${day} | ${players.map(portrait).join(' | ')}`)
      if (guild.tribeId !== null) log(`   ${report(guild)}`)
      if (refusals.size)
        log(`   odmowy: ${[...refusals].map(([text, times]) => `${times}× ${text}`).join(' | ')}`)
      refusals.clear()
    }
    if (machine && !machineDone && (await getSetting(db, 'astralTribeId')) !== null) {
      machineDone = true
      await checkMachine(guild)
    }
    if (
      machineDone &&
      players.every((hero) => waiting.has(hero) || (ready.has(hero) && hero.me.mapPieces >= 10))
    )
      break
    await night()
  }
  const winners: Hero[] = []
  for (const hero of players) {
    if (waiting.has(hero)) {
      log(`${hero.me.name} czeka już na wybór nagrody`)
      winners.push(hero)
      continue
    }
    await stand(hero)
    if (await defeatGuardian(hero)) winners.push(hero)
  }
  check(
    winners.length === players.length,
    `Strażnika pokonali: ${winners.map(({ me }) => me.name).join(', ')}`,
  )
  await claim(winner, prize, true)
  for (const hero of players) if (hero !== winner) await claim(hero, prize, false)
  for (const hero of players) log(`${hero.me.name} energia: ${expenses(hero)}`)
}
const expenses = (hero: Hero) =>
  [...hero.spent]
    .sort((a, b) => b[1] - a[1])
    .map(([path, energy]) => `${path.split('.').at(-1)} ${Math.round(energy)}`)
    .join(', ')

// --- Astralna Machina ----------------------------------------------------------------------------
function report(guild: Guild): string {
  const { components, missing, machine, plans, pieces } = guild.state
  const lists = Object.entries(components).map(([kind, owned]) => `${kind}[${owned.join(',')}]`)
  const lacks = Object.entries(missing).filter(([, amount]) => amount > 0)
  return (
    `machina ${machine.used}+${machine.directed} ${lists.join(' ')} plany ${[...plans.keys()].length} ` +
    `fragmenty ${[...pieces.values()].reduce((sum, n) => sum + n, 0)} brak ${guild.fragmentsMissing} | ` +
    `kow ${Math.round(warrior.me.smithing)} hut ${Math.round(mage.me.smelting)} gór ${heroes.map(({ me }) => Math.round(me.mining)).join('/')} ` +
    `drw ${Math.round(mage.me.lumberjacking)} jub ${Math.round(barbarian.me.jewelling)} alch ${Math.round(mage.me.alchemy)} ziel ${Math.round(mage.me.herbalism)} | ` +
    `brakuje ${lacks.map(([name, amount]) => `${name} ${amount}`).join(', ')}`
  )
}
/**
 * Część energii, którą gracz oddaje klanowi, zanim dorośnie do Strażnika. Energia rośnie z poziomem,
 * więc żołnierze najpierw się rozwijają, a pracę zaczyna mag, który dojrzewa najszybciej.
 */
const TITHE = { mage: 0.3, soldier: 0.1 }
/** Dzień pracy dla klanu; kto jest już gotów na Strażnika, poświęca jej cały czas. */
async function guildDay(guild: Guild, ready: ReadonlySet<Hero>): Promise<void> {
  const { smith, jeweller, alchemist, smelter } = guild.roles
  await Promise.all(guild.party.map((hero) => hero.heal(0.5)))
  if (guild.party.some((hero) => !hero.alive)) return
  const settled = await guild.found()
  if (settled) await guild.sortAstralGoods()
  await guild.share()
  await guild.poolGold()
  await guild.buyGoods()
  if (settled && guild.complete) return guild.power()
  await Promise.all(
    guild.party.map(async (hero) => {
      const craft = hero === smith ? 'P' : hero === jeweller ? 'Y' : 'R'
      let purse = hero.energy * (ready.has(hero) ? 1 : hero === mage ? TITHE.mage : TITHE.soldier)
      const work = async (part: number, task: (energy: number) => Promise<void>) => {
        if (!(await hero.heal(0.5)) || purse <= 0) return
        const before = hero.energy
        await tolerate(hero, () => task(Math.min(purse * part, hero.energy)))
        purse -= Math.max(0, before - hero.energy)
      }
      await work(1, () => guild.sendGeologist(hero))
      if (hero === alchemist) await work(1, () => guild.farm(hero))
      await work(1, () => guild.pray(hero, craft))
      await work(1, () => guild.visitPlanes(hero))
      await work(1, () => guild.craft(hero, craft))
      await work(0.3, (energy) => guild.dig(hero, energy))
      if (hero === smelter) await work(0.4, (energy) => guild.smelt(hero, energy))
      if (hero === alchemist) await work(0.5, (energy) => guild.wander(hero, energy))
      await work(ready.has(hero) ? 0.6 : 0.3, (energy) => guild.practise(hero, craft, energy))
      if (hero === alchemist) await work(0.8, (energy) => guild.chop(hero, energy))
      await work(0.5, (energy) => guild.prospect(hero, energy))
      await work(1, (energy) => guild.wander(hero, energy))
      await work(1, (energy) => guild.dig(hero, energy))
      if (!ready.has(hero)) await growthDay(hero)
    }),
  )
}
const ALREADY_BUILT = 'Klan nie może budować astralnej machiny, ponieważ została ona już wybudowana!'
async function checkMachine(guild: Guild): Promise<void> {
  log(`dzień ${await today()}: klan ukończył Astralną Machinę`)
  check((await getSetting(db, 'astralTribeId')) === guild.tribeId, 'era ma klan zwycięzców')
  // Galeria przechowuje też klany z dawnych er, więc liczy się najnowszy wpis.
  const [fame] = await db.select().from(schema.famousTribes).orderBy(desc(schema.famousTribes.id)).limit(1)
  check(
    fame?.name === 'Kuźnia Gwiazd' && fame.members === 3,
    `galeria klanów pamięta: ${fame?.name}, członków ${fame?.members}`,
  )
  // Jak w PHP: znikają tylko magiczne składniki, a dzieła rzemieślników zostają w magazynie klanu.
  const { components } = await guild.survey()
  check(
    components.C.every((amount) => amount <= 5),
    `machina zużyła magiczne składniki (zostało ${components.C.join(', ')})`,
  )
  const works = [components.O, components.T, components.J]
  check(
    works.every((owned) => [10, 8, 6, 4, 2].every((needed, tier) => owned[tier]! >= needed)),
    `dzieła rzemieślników zostały (${works.map((owned) => owned.join(', ')).join(' | ')})`,
  )
  // Próbuje ktoś, kto może działać: kto czeka u starca na nagrodę, dostałby odmowę z innego powodu.
  const builder = await firstFree(guild.party)
  if (builder.energy < 1) await night()
  await builder.goTo('altara')
  const answer = await builder.raw('tribes.astral.buildMachine', { energy: 1 }).then(
    () => 'zgoda',
    (error) => (error instanceof Refusal ? error.message : Promise.reject(error)),
  )
  check(answer.endsWith(ALREADY_BUILT), `drugiej machiny nie można zbudować: ${answer}`)
}
async function newEra(admin: Hero): Promise<void> {
  await admin.raw('admin.world.setAdminGate', { open: false, reason: 'Zmiana ery' })
  const { message } = await admin.raw('admin.world.newEra', { phrase: 'NOWA ERA' })
  await admin.raw('admin.world.setAdminGate', { open: true, reason: '' })
  log(message)
  for (const hero of heroes) {
    await hero.look()
    check(hero.me.level === 1 && !hero.me.class && !hero.me.mapPieces, `${hero.me.name} zaczyna od nowa`)
    hero.spent.clear()
    await hero.createCharacter()
  }
  check(
    (await getSetting(db, 'heroId')) === null && (await getSetting(db, 'astralTribeId')) === null,
    'cele wracają',
  )
}

async function administrator(): Promise<Hero> {
  const admin = new Hero({ ...WARRIOR, name: 'Kronikarz', class: 'artisan' })
  const known = await db.select().from(schema.players).where(eq(schema.players.email, admin.email))
  if (!known.length) await admin.register()
  await admin.login()
  await db.transaction((tx) => grantRole(tx, admin.id, 1, true))
  return admin
}

for (const hero of heroes) await enter(hero)
const eras: EraPlan[] = [
  { players: heroes, machine: true, winner: warrior, prize: 'armor' },
  { players: [barbarian], machine: false, winner: barbarian, prize: 'sword' },
  { players: [mage], machine: false, winner: mage, prize: 'staff' },
]
// Wznowiona rozgrywka zaczyna od ery, w której ją przerwano.
const current = await getSetting(db, 'era')
try {
  for (const [index, era] of eras.entries()) {
    if (index + 1 < current) continue
    log(`=== Era ${index + 1}: ${era.players.map(({ me }) => me.name).join(', ')} ===`)
    await playEra(era)
    if (index < eras.length - 1) await newEra(await administrator())
  }
  log('=== Oba cele osiągnięte ===')
} catch (error) {
  log(`PRZERWANE: ${error instanceof Error ? error.stack : error}`)
  for (const hero of heroes)
    log(`${hero.me.name} energia: ${expenses(hero)}; zgony: ${hero.deaths.slice(-3).join(' / ')}`)
  process.exitCode = 1
} finally {
  await sqlClient.end()
}
