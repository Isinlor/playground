import {
  formatDecimal,
  formatNumber,
  playerTag,
  plural,
  RESOURCE_LABELS,
  RESOURCES,
  type Resource,
  rules,
} from '@orodlin/shared'
import { and, asc, desc, eq, gt, inArray, lt, ne, type SQL, sql } from 'drizzle-orm'
import { z } from 'zod'
import { type Actor, giveGold, giveResource, resourcesOf } from '../../core/actor.ts'
import { useBlessing } from '../../core/bonuses.ts'
import { fail, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { DEAD_SOUL, playerRefs } from '../../core/player-ref.ts'
import { players } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { chanceLabel, coreCrimeEnergy, coreCrimeOdds } from '../rogue/service.ts'
import { assassinateCore, spyOnCore } from './crime.ts'
import {
  arenaFee,
  breed,
  breedingCost,
  type Cost,
  FIGHT_ENERGY,
  fight,
  fightReward,
  healCost,
  LICENCE_COST,
  MAX_FIGHTS_PER_RESET,
  restAfterBreeding,
  resurrectionCost,
  SUMMON_EXP,
  SUMMON_OFFERING,
  SUMMON_RESERVE,
  statSum,
  summon,
  train,
  trainingCost,
  victoryHp,
  wildCore,
} from './formulas.ts'
import { coreMarketRouter } from './market.ts'
import { ARENAS, type Arena, CORE_STATS, type CoreStat, coreSpecies, cores } from './schema.ts'
import { addCore, type Core, coreLabel, coreTag, lockCores, selectCores } from './service.ts'

const GLADES = ['altara', 'ardulith'] as const
const MAX_NAME = 30
const BEST_CORES = 20
/** Tyle chowańców można zaznaczyć do jednej akcji. */
const MAX_SELECTED = 500

const NO_LICENCE = 'Najpierw kup licencję na chowańca.'
const glade = page.meta({ at: GLADES }).use(({ ctx, next }) => {
  if (!ctx.me.corePass) fail(NO_LICENCE)
  return next()
})
const act = action.meta({ at: GLADES }).use(({ ctx, next }) => {
  if (!ctx.actor.row.corePass) fail(NO_LICENCE)
  return next()
})
const one = z.object({ id: rules.id })
const many = z.array(rules.id).min(1, 'Nie wybrałeś ani jednego chowańca.').max(MAX_SELECTED)

const strength = sql<number>`${cores.attack} + ${cores.defence} + ${cores.speed}`
const isOnGlade = ne(cores.status, 'outpost')

async function ownCore(actor: Actor, id: number): Promise<Core> {
  const core = must((await lockCores(actor.tx, [id])).get(id), 'Nie ma takiego chowańca!')
  if (core.ownerId !== actor.id) fail('To nie Twój chowaniec!')
  if (core.status === 'outpost') fail('Ten chowaniec znajduje się aktualnie w Strażnicy!')
  return core
}

const updateCore = (actor: Actor, id: number, patch: Partial<typeof cores.$inferInsert>) =>
  actor.tx.update(cores).set(patch).where(eq(cores.id, id))

const mineralsOf = (cost: Cost) => Object.entries(cost.minerals) as [Resource, number][]
async function charge(actor: Actor, cost: Cost, refusal: string): Promise<void> {
  if (cost.energy) await actor.spendEnergy(cost.energy, 'Nie masz wystarczająco energii.')
  if (cost.gold) await actor.pay(cost.gold, refusal)
  for (const [resource, amount] of mineralsOf(cost)) await actor.take(resource, amount, refusal)
}
const describeMinerals = (minerals: Cost['minerals']): string =>
  RESOURCES.filter((resource) => minerals[resource])
    .map((resource) => `${RESOURCE_LABELS[resource]}: ${formatNumber(minerals[resource]!)}`)
    .join(', ')

const describeExp = (exp: number): string =>
  `${formatNumber(exp)} ${plural(exp, 'punkt', 'punkty', 'punktów')} doświadczenia`
const sentences = (...parts: string[]): string => parts.filter(Boolean).join(' ')

/** „Wilk × 3 (Burek, Reksio), Sokół” – do dziennika i komunikatu po akcji na wielu chowańcach. */
function describeCores(list: readonly Core[]): string {
  const bySpecies = Map.groupBy(list, (core) => core.species)
  return [...bySpecies]
    .map(([species, group]) => {
      const names = group.filter((core) => core.name).map((core) => coreTag({ name: '', species: core.name }))
      const amount = group.length > 1 ? ` × ${group.length}` : ''
      return `${species}${amount}${names.length ? ` (${names.join(', ')})` : ''}`
    })
    .join(', ')
}

/** Te spośród zaznaczonych chowańców, które należą do gracza i odpoczywają na polanie. */
async function idleCores(actor: Actor, ids: readonly number[]): Promise<Core[]> {
  const locked = [...(await lockCores(actor.tx, ids)).values()]
  return locked.filter((core) => core.ownerId === actor.id && core.status === 'idle')
}
const idsOf = (list: readonly Core[]) => list.map((core) => core.id)

const species = {
  id: coreSpecies.id,
  name: coreSpecies.name,
  arena: coreSpecies.arena,
  talents: coreSpecies.talents,
}

export const coresRouter = router({
  market: coreMarketRouter,

  // --- katalog gatunków -----------------------------------------------------------------
  species: page.query(({ ctx }) => ctx.db.select(species).from(coreSpecies).orderBy(asc(coreSpecies.id))),

  speciesDetails: page.input(one).query(async ({ ctx, input }) => {
    const [found] = await ctx.db
      .select({ ...species, description: coreSpecies.description })
      .from(coreSpecies)
      .where(eq(coreSpecies.id, input.id))
    return must(found, 'Nie ma takiego gatunku chowańca.')
  }),

  // --- licencja -------------------------------------------------------------------------
  overview: page.meta({ at: GLADES }).query(({ ctx }) => ({
    town: ctx.me.location,
    licensed: ctx.me.corePass,
    licenceCost: LICENCE_COST,
    affordable: ctx.me.gold >= LICENCE_COST,
  })),

  buyLicence: action.meta({ at: GLADES }).mutation(async ({ ctx }) => {
    if (ctx.actor.row.corePass) fail('Masz już licencję na chowańca.')
    await ctx.actor.pay(
      LICENCE_COST,
      `Licencja kosztuje ${LICENCE_COST} sztuk złota, których akurat nie masz przy sobie. Proszę, wróć, kiedy będziesz miał odpowiednią sumę.`,
    )
    await ctx.actor.update({ corePass: true })
    return done('Świetnie - masz już Licencję na Chowańca.')
  }),

  // --- moje chowańce ----------------------------------------------------------------------
  mine: glade.query(({ ctx }) =>
    selectCores(ctx.db)
      .where(and(eq(cores.ownerId, ctx.me.id), isOnGlade))
      .orderBy(asc(cores.status), asc(cores.speciesId), asc(strength), asc(cores.id)),
  ),

  details: glade.input(one).query(async ({ ctx, input }) => {
    const [core] = await selectCores(ctx.db).where(eq(cores.id, input.id))
    if (!core) fail('Nie ma takiego chowańca!')
    if (core.ownerId !== ctx.me.id) fail('To nie Twój chowaniec!')
    if (core.status === 'outpost') fail('Ten chowaniec znajduje się aktualnie w Strażnicy!')
    const [text] = await ctx.db
      .select({ description: coreSpecies.description })
      .from(coreSpecies)
      .where(eq(coreSpecies.id, core.speciesId))
    return {
      ...core,
      description: text!.description,
      arenaFee: arenaFee({ id: core.speciesId, arena: core.arena }),
      healCost: core.hp > 0 && core.hp < core.maxHp ? healCost(core) : null,
      resurrectionCost: core.hp <= 0 ? resurrectionCost(core) : null,
    }
  }),

  rename: act
    .input(
      one.extend({ name: z.string().trim().max(MAX_NAME, `Imię może mieć najwyżej ${MAX_NAME} znaków`) }),
    )
    .mutation(async ({ ctx, input }) => {
      const core = await ownCore(ctx.actor, input.id)
      await updateCore(ctx.actor, core.id, { name: input.name })
      return done('Imię zostało zmienione.')
    }),

  heal: act.input(one).mutation(async ({ ctx, input }) => {
    const core = await ownCore(ctx.actor, input.id)
    if (core.hp <= 0) fail('Chowaniec potrzebuje wskrzeszenia, a nie leczenia.')
    if (core.hp >= core.maxHp) fail('Chowaniec nie potrzebuje uzdrowienia.')
    await charge(ctx.actor, healCost(core), 'Nie stać Cię na uleczenie chowańca.')
    await updateCore(ctx.actor, core.id, { hp: core.maxHp })
    return done('Twój chowaniec jest uleczony.')
  }),

  resurrect: act.input(one).mutation(async ({ ctx, input }) => {
    const core = await ownCore(ctx.actor, input.id)
    if (core.hp > 0) fail('Chowaniec nie potrzebuje wskrzeszenia.')
    await charge(ctx.actor, resurrectionCost(core), 'Nie stać Cię na wskrzeszenie chowańca.')
    await updateCore(ctx.actor, core.id, { hp: core.maxHp })
    return done('Twój chowaniec został wskrzeszony.')
  }),

  enterArena: act.input(one).mutation(async ({ ctx, input }) => {
    const core = await ownCore(ctx.actor, input.id)
    if (core.hp <= 0) fail('Możesz zapisać na arenę tylko żywe chowańce.')
    if (core.status !== 'idle') fail('Możesz zapisać na arenę tylko odpoczywające chowańce.')
    await charge(ctx.actor, arenaFee({ ...core, id: core.speciesId }), 'Nie stać Cię na to.')
    await updateCore(ctx.actor, core.id, { status: 'arena' })
    return done('Zapisałeś swojego chowańca na arenę.')
  }),

  leaveArena: act.input(one).mutation(async ({ ctx, input }) => {
    const core = await ownCore(ctx.actor, input.id)
    if (core.status !== 'arena') fail('Chowaniec nie jest zapisany na arenę.')
    await charge(ctx.actor, arenaFee({ ...core, id: core.speciesId }), 'Nie stać Cię na to.')
    await updateCore(ctx.actor, core.id, { status: 'idle' })
    return done('Wypisałeś swojego chowańca z areny.')
  }),

  free: act.input(one).mutation(async ({ ctx, input }) => {
    const core = await ownCore(ctx.actor, input.id)
    await ctx.tx.delete(cores).where(eq(cores.id, core.id))
    return done(`Uwolniłeś: ${describeCores([core])}.`)
  }),

  // Zaznaczone chowańce, które akurat są na arenie albo na rynku, zostają tam, gdzie były.
  freeSelected: act.input(z.object({ ids: many })).mutation(async ({ ctx, input }) => {
    const freed = await idleCores(ctx.actor, input.ids)
    if (!freed.length) fail('Uwolnić razem możesz tylko odpoczywające chowańce.')
    await ctx.tx.delete(cores).where(inArray(cores.id, idsOf(freed)))
    return done(`Uwolniłeś: ${describeCores(freed)}.`)
  }),
  movePen: act.input(z.object({ ids: many, separate: z.boolean() })).mutation(async ({ ctx, input }) => {
    const moved = await idleCores(ctx.actor, input.ids)
    if (!moved.length) fail('Możesz przenosić tylko odpoczywające chowańce.')
    await ctx.tx
      .update(cores)
      .set({ separatePen: input.separate })
      .where(inArray(cores.id, idsOf(moved)))
    return done(`Przeniosłeś wybrane chowańce: ${describeCores(moved)}.`)
  }),

  pass: act.input(z.object({ ids: many, playerId: rules.id })).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    if (input.playerId === actor.id) {
      fail(
        'Dajesz swojemu stajennemu kawałek pergaminu i każesz zaprowadzić chowańce pod wskazany adres. Ten, nie patrząc na świstek, zaczyna sprawnie wypuszczać zwierzęta z ich przegród i wyprowadza je przez bramę. Po chwili wraca wraz ze wszystkimi zwierzętami i zażenowany pokazuje wręczoną przez Ciebie kartkę, na której widnieje... Twój własny adres. Zaparzasz ziółka wspomagające koncentrację i próbujesz sobie przypomnieć, komu właściwie chciałeś wysłać te chowańce.',
      )
    }
    const passed = await idleCores(actor, input.ids)
    if (passed.length < new Set(input.ids).size) {
      fail(
        'Zrobiłeś coś nie tak podczas przekazywania chowańców. Usiądź spokojnie i sprawdź, czy wszystkie należą do Ciebie i czy odpoczywają: nie mogą być zapisane na arenę, wystawione na sprzedaż ani służyć w Strażnicy.',
      )
    }
    const [found] = await tx
      .select({ id: players.id, name: players.name })
      .from(players)
      .where(eq(players.id, input.playerId))
    const recipient = must(found, 'Nie ma takiego gracza.')
    await tx.update(cores).set({ ownerId: recipient.id }).where(inArray(cores.id, input.ids))
    const list = describeCores(passed)
    const message = `Przekazałeś następujące chowańce graczowi ${playerTag(recipient)}: ${list}.`
    await actor.log(message, 'cores')
    await addLog(
      tx,
      recipient.id,
      `Dostałeś następujące chowańce od gracza ${playerTag(actor)}: ${list}.`,
      'cores',
    )
    return done(message)
  }),

  // --- przywoływanie ------------------------------------------------------------------------
  altar: glade.query(({ ctx }) => ({
    tries: Math.floor(ctx.me.energy),
    offering: SUMMON_OFFERING,
    reserve: SUMMON_RESERVE,
  })),

  summon: act.input(z.object({ times: rules.amount })).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    if (input.times > Math.floor(actor.row.energy)) {
      fail('Nie masz wystarczającej ilości energii do przywołania chowańca.')
    }
    const owned = await actor.resources()
    const spent = { adamantium: 0, crystal: 0, meteor: 0 }
    const minerals = Object.keys(spent) as (keyof typeof spent)[]
    const canOffer = () => minerals.every((m) => owned[m] - spent[m] >= SUMMON_RESERVE[m])
    if (!canOffer()) {
      fail(
        'Przygotuj więcej minerałów. Lepiej nie sprawdzać, co Ci zrobi chowaniec, jeżeli nie będziesz mógł złożyć ofiary.',
      )
    }
    const catalogue = await tx.select().from(coreSpecies).orderBy(asc(coreSpecies.id))
    const found = new Map<string, number>()
    let tries = 0
    let exp = 0
    while (tries < input.times && canOffer()) {
      tries++
      const answer = summon(catalogue)
      if (!answer) continue
      await addCore(tx, actor.id, wildCore(answer))
      found.set(answer.name, (found.get(answer.name) ?? 0) + 1)
      for (const mineral of minerals) spent[mineral] += SUMMON_OFFERING[answer.arena][mineral]
      exp += SUMMON_EXP[answer.arena]
    }
    await charge(actor, { energy: tries, minerals: spent }, 'Nie stać Cię na ofiarę.')
    const used = `Zużyłeś ${tries} energii.`
    if (!found.size) {
      return done(`${used} Nie udało Ci się przywołać żadnego chowańca.`, { tone: 'info' })
    }
    const promotion = await actor.gainExp(exp)
    const list = [...found].map(([name, amount]) => `${name} × ${amount}`).join(', ')
    return done(
      sentences(
        `Przywołałeś: [b]${list}[/b].`,
        used,
        `Poświęciłeś na ołtarzu: ${describeMinerals(spent)}.`,
        `Zdobyłeś ${describeExp(exp)}.`,
        promotion,
      ),
    )
  }),

  // --- trening ------------------------------------------------------------------------------
  training: glade.query(async ({ ctx }) => {
    const owned = await resourcesOf(ctx.db, ctx.me.id)
    const trainees = await selectCores(ctx.db)
      .where(and(eq(cores.ownerId, ctx.me.id), eq(cores.status, 'idle'), gt(cores.hp, 0)))
      .orderBy(asc(cores.speciesId), asc(strength), asc(cores.id))
    return trainees.map((core) => {
      const cost = trainingCost(core)
      const limits = mineralsOf(cost).map(([resource, amount]) => Math.floor(owned[resource] / amount))
      return { ...core, cost, maxTimes: Math.min(Math.floor(ctx.me.energy / core.tier), ...limits) }
    })
  }),

  train: act
    .input(one.extend({ stat: z.enum(CORE_STATS, 'Co Ty właściwie chcesz trenować?'), times: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      const { actor } = ctx
      const core = await ownCore(actor, input.id)
      if (core.status !== 'idle') {
        fail('Nie możesz trenować chowańców wystawionych na sprzedaż lub zapisanych na arenę.')
      }
      if (core.hp <= 0) fail('Nie możesz trenować martwego chowańca.')
      const single = trainingCost(core)
      const cost: Cost = {
        energy: single.energy! * input.times,
        minerals: Object.fromEntries(mineralsOf(single).map(([r, amount]) => [r, amount * input.times])),
      }
      await charge(actor, cost, 'Nie stać Cię na taki trening.')
      const breeding = actor.row.breeding + (await useBlessing(actor, 'breeding', Number.POSITIVE_INFINITY))
      // Trening pochłania uwagę hodowcy tak bardzo, że traci każde błogosławieństwo, także nieprzydatne.
      await actor.update({ blessing: null, blessingValue: 0 })
      const result = train(core, input.stat, breeding, input.times)
      await updateCore(actor, core.id, { [input.stat]: core[input.stat] + result.gain })
      await actor.raise('breeding', result.breeding)
      const promotion = await actor.gainExp(result.exp)
      const trained: Record<CoreStat, string> = {
        attack: 'siły ataku',
        defence: 'obrony',
        speed: 'szybkości',
      }
      return done(
        sentences(
          `Wytrenowałeś ${formatDecimal(result.gain)} ${trained[input.stat]}.`,
          `Zdobyłeś ${formatDecimal(result.breeding)} umiejętności hodowla i ${describeExp(result.exp)}.`,
          `Wydałeś: energia: ${formatNumber(cost.energy!)}, ${describeMinerals(cost.minerals)}.`,
          promotion,
        ),
      )
    }),

  // --- arena --------------------------------------------------------------------------------
  arena: glade.input(z.object({ arena: z.enum(ARENAS) })).query(async ({ ctx, input }) => {
    const { me, db } = ctx
    const fighting = [
      eq(cores.status, 'arena'),
      eq(coreSpecies.arena, input.arena),
      gt(cores.hp, 0),
      lt(cores.fights, MAX_FIGHTS_PER_RESET),
    ]
    const find = (...conditions: SQL[]) =>
      selectCores(db)
        .where(and(...fighting, ...conditions))
        .orderBy(asc(cores.speciesId), asc(cores.id))
    const opponents = await find(ne(cores.ownerId, me.id))
    const ownerIds = opponents.map((core) => core.ownerId)
    const owners = await playerRefs(db, ownerIds)
    // Cech przeciwnika nie widać: odkryć je może tylko szpieg.
    const visible = opponents.map((core) => ({
      id: core.id,
      label: coreLabel(core),
      owner: owners.get(core.ownerId) ?? DEAD_SOUL,
    }))
    return {
      energy: me.energy,
      fightEnergy: FIGHT_ENERGY,
      mine: await find(eq(cores.ownerId, me.id)),
      opponents: visible,
      crimes: me.class === 'rogue' ? await crimeOptions(db, me, opponents) : null,
    }
  }),

  fight: act.input(z.object({ coreId: rules.id, opponentId: rules.id })).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    const both = await lockCores(tx, [input.coreId, input.opponentId])
    const mine = both.get(input.coreId)
    if (mine?.status !== 'arena') fail('Nie masz takiego chowańca na arenie.')
    if (mine.ownerId !== actor.id) fail('To nie Twój chowaniec!')
    if (mine.fights >= MAX_FIGHTS_PER_RESET) fail('Twój chowaniec jest zbyt zmęczony, by dalej walczyć.')
    if (mine.hp <= 0) fail('Twój chowaniec jest martwy.')
    const opponent = both.get(input.opponentId)
    if (opponent?.status !== 'arena') fail('Nie ma takiego przeciwnika.')
    if (opponent.ownerId === actor.id) fail('Twoje chowańce nie mogą walczyć przeciw sobie.')
    if (opponent.arena !== mine.arena) fail('Chowańce z innych aren nie mogą walczyć przeciwko sobie.')
    if (opponent.fights >= MAX_FIGHTS_PER_RESET) {
      fail('Chowaniec przeciwnika jest zbyt zmęczony, by dalej walczyć.')
    }
    if (opponent.hp <= 0) fail('Wrogi chowaniec jest martwy.')
    await actor.spendEnergy(
      FIGHT_ENERGY,
      `Nie masz wystarczająco energii, żeby walczyć (każda walka kosztuje Cię ${formatDecimal(FIGHT_ENERGY)} energii).`,
    )

    const result = fight(mine, opponent)
    const record = async (core: Core, hp: number, won: boolean | null, loserTier: number) =>
      updateCore(actor, core.id, {
        hp,
        fights: core.fights + 1,
        ...(won ? { wins: core.wins + 1, maxHp: core.maxHp + victoryHp(loserTier) } : {}),
        ...(won === false ? { losses: core.losses + 1 } : {}),
      })
    const wonBy = (side: 'attacker' | 'defender') => (result.winner ? result.winner === side : null)
    await record(mine, result.hp.attacker, wonBy('attacker'), opponent.tier)
    await record(opponent, result.hp.defender, wonBy('defender'), mine.tier)

    const intro = `Chowaniec ${coreTag(mine)} gracza ${playerTag(actor)} zaatakował Twojego chowańca ${coreTag(opponent)}.`
    const describeReward = (loser: Core) => {
      const { gold, mithril } = fightReward(loser)
      return `Zdobywasz ${formatNumber(gold)} sztuk złota i ${formatNumber(mithril)} sztuk mithrilu.`
    }
    const owners = await playerRefs(tx, [opponent.ownerId])
    const report = {
      attacker: { label: coreLabel(mine), owner: actor.name },
      defender: { label: coreLabel(opponent), owner: owners.get(opponent.ownerId)!.name },
      blows: result.blows,
    }
    if (result.winner === 'attacker') {
      const { gold, mithril } = fightReward(opponent)
      await actor.earn(gold)
      await actor.give('mithril', mithril)
      await addLog(tx, opponent.ownerId, `${intro} Twój chowaniec przegrywa.`, 'cores')
      return done(`Twój chowaniec zwycięża. ${describeReward(opponent)}`, { report })
    }
    if (result.winner === 'defender') {
      const { gold, mithril } = fightReward(mine)
      await giveGold(tx, opponent.ownerId, gold)
      await giveResource(tx, opponent.ownerId, 'mithril', mithril)
      await addLog(tx, opponent.ownerId, `${intro} Twój chowaniec zwycięża. ${describeReward(mine)}`, 'cores')
      return done('Twój chowaniec przegrywa.', { tone: 'danger', report })
    }
    await addLog(tx, opponent.ownerId, `${intro} Walka została nierozstrzygnięta.`, 'cores')
    return done('Walka została nierozstrzygnięta.', { tone: 'info', report })
  }),

  spy: act.input(one).mutation(({ ctx, input }) => spyOnCore(ctx.actor, input.id)),
  assassinate: act.input(one).mutation(({ ctx, input }) => assassinateCore(ctx.actor, input.id, 'arena')),

  // --- zagroda (rozmnażanie) ------------------------------------------------------------------
  /** Pary, które można dziś skrzyżować. Chowańce z osobnej zagrody nie są tu pokazywane. */
  breeding: glade.query(async ({ ctx }) => {
    const ready = await selectCores(ctx.db)
      .where(
        and(
          eq(cores.ownerId, ctx.me.id),
          eq(cores.status, 'idle'),
          gt(cores.hp, 0),
          eq(cores.rest, 0),
          eq(cores.separatePen, false),
          sql`${cores.age} >= ${coreSpecies.maturity}`,
        ),
      )
      .orderBy(asc(cores.speciesId), desc(strength), asc(cores.id))
    return {
      males: ready.filter((core) => core.gender === 'male'),
      females: ready.filter((core) => core.gender === 'female'),
    }
  }),

  breedingCost: glade
    .input(z.object({ maleId: rules.id, femaleId: rules.id }))
    .query(async ({ ctx, input }) => {
      const pair = await selectCores(ctx.db).where(
        and(eq(cores.ownerId, ctx.me.id), inArray(cores.id, [input.maleId, input.femaleId])),
      )
      const male = pair.find((core) => core.id === input.maleId)
      const female = pair.find((core) => core.id === input.femaleId)
      if (!male || !female || male.speciesId !== female.speciesId) return null
      const cost = breedingCost(male, statSum(male) + statSum(female))
      const owned = await resourcesOf(ctx.db, ctx.me.id)
      return {
        cost,
        enoughEnergy: ctx.me.energy >= cost.energy!,
        enoughMinerals: mineralsOf(cost).every(([resource, amount]) => owned[resource] >= amount),
      }
    }),

  breed: act.input(z.object({ maleId: rules.id, femaleId: rules.id })).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    const male = await ownCore(actor, input.maleId)
    const female = await ownCore(actor, input.femaleId)
    for (const [core, gender] of [[male, 'male'] as const, [female, 'female'] as const]) {
      if (core.status !== 'idle') {
        fail('Nie możesz skrzyżować chowańców wystawionych na sprzedaż lub zapisanych na arenę.')
      }
      if (core.hp <= 0) fail('Zwłoki mi tu przynosisz?')
      if (core.gender !== gender) fail('Natura tego tak nie zaprojektowała.')
      if (core.age < core.maturity) fail('Czy ten chowaniec aby nie jest za młody?')
      if (core.rest > 0) fail('Spokojnie, ogierze, chowańce też muszą odpocząć.')
    }
    if (male.speciesId !== female.speciesId) {
      fail('Laboratorium genetyczne drugie drzwi na prawo, doktorze Frankenstein.')
    }
    const cost = breedingCost(male, statSum(male) + statSum(female))
    await charge(actor, cost, 'Nie stać Cię na to. Wróć, gdy zdobędziesz minerały.')
    const breeding = actor.row.breeding + (await useBlessing(actor, 'breeding', Number.POSITIVE_INFINITY))
    const result = breed(male, female, male.tier, breeding)
    await tx
      .update(cores)
      .set({ rest: restAfterBreeding(male.maturity) })
      .where(inArray(cores.id, [male.id, female.id]))
    await actor.raise('breeding', result.breeding)
    const learned = `Zdobyłeś ${formatDecimal(result.breeding)} umiejętności hodowla`
    if (!result.child) return done(`Nie udało Ci się skrzyżować chowańców. ${learned}.`, { tone: 'danger' })
    await addCore(tx, actor.id, { speciesId: male.speciesId, ...result.child })
    const promotion = await actor.gainExp(result.exp)
    return done(
      sentences(`Udało Ci się skrzyżować chowańce. ${learned} i ${describeExp(result.exp)}.`, promotion),
    )
  }),

  // --- ranking --------------------------------------------------------------------------------
  best: glade.query(async ({ ctx }) => {
    const top = (arena: Arena) =>
      selectCores(ctx.db)
        .where(and(eq(coreSpecies.arena, arena), isOnGlade))
        .orderBy(desc(cores.wins), asc(cores.id))
        .limit(BEST_CORES)
    const [normal, magic] = await Promise.all([top('normal'), top('magic')])
    const owners = await playerRefs(
      ctx.db,
      [...normal, ...magic].map((core) => core.ownerId),
    )
    const entry = (core: Core) => ({
      id: core.id,
      label: coreLabel(core),
      wins: core.wins,
      owner: owners.get(core.ownerId) ?? DEAD_SOUL,
    })
    return { normal: normal.map(entry), magic: magic.map(entry) }
  }),
})

/** Opcje łotrzyka wobec każdego przeciwnika na arenie: opis szansy i potrzebna energia. */
async function crimeOptions(db: Executor, me: typeof players.$inferSelect, opponents: readonly Core[]) {
  if (!opponents.length) return []
  const rows = await db
    .select({ id: players.id, espionage: players.espionage })
    .from(players)
    .where(
      inArray(
        players.id,
        opponents.map((core) => core.ownerId),
      ),
    )
  const guard = new Map(rows.map((row) => [row.id, row.espionage]))
  const odds = await coreCrimeOdds(db, me)
  return opponents.map((core) => {
    const target = { ...core, ownerEspionage: guard.get(core.ownerId) ?? 0 }
    const option = (crime: 'espionage' | 'assassination') => ({
      energy: coreCrimeEnergy(crime, core.speciesId),
      chance: chanceLabel(odds(crime, target)),
    })
    return { coreId: core.id, espionage: option('espionage'), assassination: option('assassination') }
  })
}
