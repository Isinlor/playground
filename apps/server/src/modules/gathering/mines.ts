import {
  formatDecimal,
  formatNumber,
  PLACES,
  plural,
  RESOURCE_GENITIVE,
  type Resource,
} from '@orodlin/shared'
import { and, eq, gt, sql } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { useSkill } from '../../core/bonuses.ts'
import { fail, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import { players } from '../../core/schema.ts'
import type { ActionResult } from '../../core/trpc.ts'
import { done } from '../../core/trpc.ts'
import { activeEvent, EVENT_STRENGTH } from '../../core/world.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { DEPOSITS, type Deposit, mineDeposits, mineSearches } from './schema.ts'

interface DepositRules {
  genitive: string
  ore: Resource
  /** Twardość skały: dzieli urobek z każdego punktu energii. */
  hardness: number
  /** Rzadkość złoża: dzieli to, co znajdzie geolog. */
  rarity: number
}
export const DEPOSIT_RULES: Record<Deposit, DepositRules> = {
  copper: { genitive: 'miedzi', ore: 'copper_ore', hardness: 1, rarity: 0.8 },
  zinc: { genitive: 'cynku', ore: 'zinc_ore', hardness: 2, rarity: 1.4 },
  tin: { genitive: 'cyny', ore: 'tin_ore', hardness: 3, rarity: 2 },
  iron: { genitive: 'żelaza', ore: 'iron_ore', hardness: 4, rarity: 3 },
  coal: { genitive: 'węgla', ore: 'coal', hardness: 1, rarity: 0.5 },
}

// --- geolog ------------------------------------------------------------------------
export const SEARCH_CHOICES = [1, 2, 3] as const
export type SearchChoice = (typeof SEARCH_CHOICES)[number]
type Price = [gold: number, mithril: number, adamantium: number, crystal: number]
/** Cena jednego raportu po jednym, dwóch i trzech dniach. */
const SEARCH_PRICES: Record<Deposit, Record<SearchChoice, Price>> = {
  copper: { 1: [500, 1, 2, 1], 2: [1000, 2, 4, 2], 3: [1500, 3, 6, 3] },
  zinc: { 1: [1000, 2, 4, 2], 2: [2000, 4, 8, 4], 3: [3000, 6, 12, 6] },
  tin: { 1: [1500, 3, 6, 3], 2: [3000, 6, 12, 6], 3: [4500, 9, 18, 9] },
  iron: { 1: [2000, 4, 8, 4], 2: [4000, 8, 16, 8], 3: [6000, 12, 24, 12] },
  coal: { 1: [375, 0, 1, 0], 2: [750, 2, 4, 2], 3: [1125, 3, 6, 3] },
}
/** Mnożnik ceny za jeden, dwa i trzy raporty z rzędu. */
const REPORTS_PRICE: Record<SearchChoice, number> = { 1: 1, 2: 2.89, 3: 5.823 }
/** Największe złoże na punkt rzutu k10, zależnie od długości poszukiwań. */
const SEARCH_YIELD: Record<SearchChoice, number> = { 1: 750, 2: 2000, 3: 5000 }

export interface SearchPrice {
  gold: number
  mithril: number
  adamantium: number
  crystal: number
}
export function searchPrice(deposit: Deposit, days: SearchChoice, reports: SearchChoice): SearchPrice {
  const [gold, mithril, adamantium, crystal] = SEARCH_PRICES[deposit][days].map((price) =>
    Math.floor(price * REPORTS_PRICE[reports]),
  ) as Price
  return { gold, mithril, adamantium, crystal }
}

export const searchOf = async (tx: Executor, playerId: number) => {
  const [search] = await tx.select().from(mineSearches).where(eq(mineSearches.playerId, playerId))
  return search ?? null
}
const everyDays = (days: number) => (days === 1 ? 'codziennie' : `co ${days} dni`)

export async function searchDeposits(
  actor: Actor,
  deposit: Deposit,
  days: SearchChoice,
  reports: SearchChoice,
): Promise<string> {
  const running = await searchOf(actor.tx, actor.id)
  if (running) {
    fail(
      `Nie możesz szukać złóż, ponieważ Twój geolog jest zajęty jeszcze przez ` +
        `${running.daysLeft} ${plural(running.daysLeft, 'dzień', 'dni', 'dni')}.`,
    )
  }
  const price = searchPrice(deposit, days, reports)
  const have = await actor.resources()
  const missing = [
    actor.row.gold < price.gold && `złota, potrzeba ${formatNumber(price.gold)}`,
    have.mithril < price.mithril && `mithrilu, potrzeba ${price.mithril}`,
    have.adamantium < price.adamantium && `adamantium, potrzeba ${price.adamantium}`,
    have.crystal < price.crystal && `kryształów, potrzeba ${price.crystal}`,
  ].filter((entry) => entry !== false)
  if (missing.length) {
    fail(
      'Nie możesz wysłać geologa na poszukiwania, ponieważ nie masz wystarczającej ilości sztuk: ' +
        `${missing.join('; ')}.`,
    )
  }
  await actor.pay(price.gold)
  for (const resource of ['mithril', 'adamantium', 'crystal'] as const) {
    await actor.take(resource, price[resource])
  }
  await actor.tx
    .insert(mineSearches)
    .values({ playerId: actor.id, deposit, interval: days, daysLeft: days, reportsLeft: reports })
  const raports =
    reports === 1
      ? `Dostaniesz raport za ${days} ${plural(days, 'dzień', 'dni', 'dni')}.`
      : `Dostaniesz ${reports} raporty, ${everyDays(days)}.`
  return (
    `Wydałeś geologowi polecenie poszukiwania złóż ${DEPOSIT_RULES[deposit].genitive}. ${raports} ` +
    `Zapłaciłeś za to ${formatNumber(price.gold)} sztuk złota, ${price.mithril} sztuk mithrilu, ` +
    `${price.crystal} sztuk kryształu i ${price.adamantium} sztuk adamantium.`
  )
}

export const PHRASES = ['aha', 'cancel', 'elves', 'oro', 'insult'] as const
/** Rozmowa z krasnoludem, który prowadzi kapownik poszukiwań. */
export async function talkToGeologist(actor: Actor, phrase: (typeof PHRASES)[number]): Promise<ActionResult> {
  must(await searchOf(actor.tx, actor.id), 'Krasnolud nie ma Cię w kapowniku i nie chce z Tobą rozmawiać.')
  switch (phrase) {
    case 'aha':
      return done('Krasnolud wrócił do swoich spraw.', { tone: 'info' })
    case 'cancel':
      await actor.tx.delete(mineSearches).where(eq(mineSearches.playerId, actor.id))
      return done('- [i]Zapomnij, że oddamy pieniądze![/i] - rzucił, wykreślając wpis z kapownika.', {
        tone: 'info',
      })
    case 'elves':
      return done('- [i]To samo co o teściowej. Mam w rzyci, póki kręci się pod nosem… Brr…[/i]', {
        tone: 'info',
      })
    case 'oro':
      return done(
        '- [i]A co ma być? Stołki co chwilę mają nowy tyłek do trzymania, a robić nie ma komu.[/i]',
        { tone: 'info' },
      )
    case 'insult':
      return done(
        'Krasnolud uśmiechnął się paskudnie i nic nie odpowiedział. Nie musiał. Trzech krępych górników ' +
          '„delikatnie” wyprowadziło Cię za drzwi.',
        { tone: 'danger', goto: PLACES.city.path },
      )
  }
}

/** Złoże, które geolog znajduje po `days` dniach; umiejętność zleceniodawcy trochę pomaga. */
const foundDeposit = (deposit: Deposit, days: SearchChoice, mining: number): number =>
  Math.ceil((rng.int(1, 10) * SEARCH_YIELD[days] + mining / 2) / DEPOSIT_RULES[deposit].rarity)

export async function addDeposit(tx: Tx, playerId: number, deposit: Deposit, amount: number): Promise<void> {
  await tx
    .insert(mineDeposits)
    .values({ playerId, deposit, amount })
    .onConflictDoUpdate({
      target: [mineDeposits.playerId, mineDeposits.deposit],
      set: { amount: sql`${mineDeposits.amount} + excluded.amount` },
    })
}

/** Główny reset: geolodzy kończą kolejny dzień pracy i przysyłają raporty. */
export async function geologistReports(tx: Tx): Promise<void> {
  const reports = await tx
    .select({ search: mineSearches, mining: players.mining })
    .from(mineSearches)
    .innerJoin(players, eq(players.id, mineSearches.playerId))
    .where(eq(mineSearches.daysLeft, 1))
  await tx
    .update(mineSearches)
    .set({ daysLeft: sql`${mineSearches.daysLeft} - 1` })
    .where(gt(mineSearches.daysLeft, 1))
  for (const { search, mining } of reports) {
    const { playerId, deposit, interval } = search
    const found = foundDeposit(deposit, interval as SearchChoice, mining)
    await addDeposit(tx, playerId, deposit, found)
    const reportsLeft = search.reportsLeft - 1
    const thisSearch = eq(mineSearches.playerId, playerId)
    if (reportsLeft) await tx.update(mineSearches).set({ daysLeft: interval, reportsLeft }).where(thisSearch)
    else await tx.delete(mineSearches).where(thisSearch)
    const days = reportsLeft * interval
    const plans = reportsLeft
      ? `Geolog będzie poszukiwał surowca jeszcze przez [b]${days}[/b] ${plural(days, 'dzień', 'dni', 'dni')}.`
      : 'Geolodzy skończyli poszukiwania - jest to ostatni raport.'
    await addLog(
      tx,
      playerId,
      `Otrzymałeś raport od wynajętego geologa, z którego wynika, że odnalazł on [b]${formatNumber(found)} ` +
        `złóż ${DEPOSIT_RULES[deposit].genitive}[/b]. ${plans} ` +
        `Zajrzyj do swojej [url=${PLACES.mines.path}]kopalni[/url].`,
    )
  }
}

// --- wydobycie ---------------------------------------------------------------------
export async function depositsOf(tx: Executor, playerId: number): Promise<Record<Deposit, number>> {
  const rows = await tx.select().from(mineDeposits).where(eq(mineDeposits.playerId, playerId))
  const all = Object.fromEntries(DEPOSITS.map((deposit) => [deposit, 0])) as Record<Deposit, number>
  for (const row of rows) all[row.deposit] = row.amount
  return all
}

/** Przyrost umiejętności, który w trakcie pracy zwiększa kolejne uderzenia. */
const SKILL_PER_ENERGY = 0.1

export type MineState = 'rich' | 'poor' | 'blocked' | null
/** Stan szybów: bogata żyła zwiększa wydobycie, a zawalony szyb jest zamknięty, dopóki trwa zdarzenie. */
export async function mineStates(tx: Executor): Promise<Record<Deposit, MineState>> {
  const rich = await activeEvent(tx, 'rich_mine')
  const caveIn = await activeEvent(tx, 'cave_in')
  const stateOf = (deposit: Deposit): MineState => {
    if (caveIn?.detail === deposit) return caveIn.main ? 'blocked' : 'poor'
    return rich?.detail === deposit ? 'rich' : null
  }
  return Object.fromEntries(DEPOSITS.map((deposit) => [deposit, stateOf(deposit)])) as Record<
    Deposit,
    MineState
  >
}

export async function dig(actor: Actor, deposit: Deposit, energy: number): Promise<string> {
  const { tx, id } = actor
  const { ore, hardness } = DEPOSIT_RULES[deposit]
  actor.requireAlive('Nie możesz kopać, ponieważ jesteś martwy!')
  const state = (await mineStates(tx))[deposit]
  if (state === 'blocked' || state === 'poor') {
    fail(
      'Wchodzisz do odnóża kopalni. Idziesz parę stóp i natrafiasz na blokadę ze skał - przejście jest zablokowane.',
    )
  }
  const available = (await depositsOf(tx, id))[deposit]
  if (!available) fail('Nie ma złóż w tej kopalni!')
  if (actor.row.energy < energy) fail('Nie masz tyle energii!')

  let skill = await useSkill(actor, 'mining')
  // Praca pod ziemią odbiera każde błogosławieństwo, nie tylko górnicze.
  await actor.update({ blessing: null, blessingValue: 0 })
  let spent = 0
  let dug = 0
  // Kopie tylko do wyczerpania złoża, więc nadmiar energii nie przepada.
  for (; spent < energy && dug - hardness < available; spent++) {
    dug += (rng.int(1, 20) / hardness) * (1 + skill / 20 + spent / 200)
    skill += SKILL_PER_ENERGY
  }
  dug = Math.min(available, Math.max(1, Math.ceil(dug - hardness)))
  await tx
    .update(mineDeposits)
    .set({ amount: available - dug })
    .where(and(eq(mineDeposits.playerId, id), eq(mineDeposits.deposit, deposit)))
  await actor.spendEnergy(spent)
  // Bogata żyła węgla jest tylko z nazwy: wydobycie zwiększa się wyłącznie w kopalniach rud.
  const amount = state === 'rich' && deposit !== 'coal' ? Math.floor(dug * EVENT_STRENGTH.rich_mine) : dug
  await actor.give(ore, amount)
  const gain = spent / 10
  const exp = spent * Math.ceil(actor.row.level / 3)
  await actor.raise('mining', gain)
  const levels = await actor.gainExp(exp)
  return (
    `Przeznaczyłeś na wydobycie ${formatNumber(spent)} energii. Zdobyłeś w zamian ${formatNumber(amount)} ` +
    `${plural(amount, 'sztukę', 'sztuki', 'sztuk')} ${RESOURCE_GENITIVE[ore]}, ${formatDecimal(gain)} do ` +
    `umiejętności górnictwo oraz ${formatNumber(exp)} ${plural(exp, 'punkt', 'punkty', 'punktów')} ` +
    `doświadczenia. ${levels}`
  ).trim()
}
