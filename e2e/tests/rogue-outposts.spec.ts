import type { Outpost } from '@orodlin/server/modules/outposts/schema'
import { eq } from 'drizzle-orm'
import { coreRow, giveCore, lastLog } from '../support/cores.ts'
import { expect, type Game, type PlayerSetup, test } from '../support/fixtures.ts'
import { buildOutpost, updateOutpost } from '../support/outposts.ts'
import { crimeRow, crimes, lockUp, offencesOf, ROGUE, rowOf, sentenceOf, visit } from '../support/rogue.ts'

const COMMANDER = { level: 10, age: 10 } as const satisfies PlayerSetup
/** Strażnica, w której wywiad kosztuje 2 energii i daje 120 PD. */
const GARRISON = {
  size: 40,
  gold: 4321,
  morale: 12.5,
  fatigue: 7,
  turns: 4,
  warriors: 300,
  archers: 100,
  catapults: 11,
  barricades: 22,
  attackBonus: 6,
  taxBonus: 9,
} as const satisfies Partial<Outpost>
const OUTPOST = 'Wywiad strażnicy'
const SPY = 'Szpieguj strażnicę'
const HUNT = 'Zabij bestię'
const SPIED = 'Twoje obserwacje nie poszły na marne!'
const ALL_FACTS = 11

/** Bestia trzeciego gatunku: polowanie kosztuje 9 energii. */
async function giveBeast(game: Game, owner: { id: number }, name: string) {
  const core = await giveCore(game, owner, { status: 'outpost' })
  const { outpostBeasts } = game.schema
  const [beast] = await game.db
    .insert(outpostBeasts)
    .values({ playerId: owner.id, coreId: core.id, name, attack: 5, defence: 6, morale: 9 })
    .returning()
  return beast!
}
async function forgetOffences(game: Game, rogue: { id: number }) {
  const { rogueOffences } = game.schema
  await game.db.delete(rogueOffences).where(eq(rogueOffences.rogueId, rogue.id))
}
async function knownBeastsOf(game: Game, rogue: { id: number }) {
  const { rogueKnownBeasts } = game.schema
  const rows = await game.db.select().from(rogueKnownBeasts).where(eq(rogueKnownBeasts.rogueId, rogue.id))
  return rows.map(({ beastId }) => beastId)
}
/** Łotrzyk, który wypatrzył już bestię dowódcy. */
async function trackBeast(game: Game, setup: PlayerSetup = {}) {
  const commander = await game.play(COMMANDER)
  await buildOutpost(game, commander.id, GARRISON)
  const beast = await giveBeast(game, commander, 'Wilk Azor')
  const rogue = await game.play({ ...ROGUE, ...setup })
  await game.db.insert(game.schema.rogueKnownBeasts).values({ rogueId: rogue.id, beastId: beast.id })
  await visit(rogue, commander)
  await expect(crimeRow(rogue, 'Skrytobójstwo bestii: Wilk Azor')).toContainText('9')
  return { commander, beast, rogue }
}

test('im lepszy szpieg, tym więcej wie o strażnicy', async ({ game }) => {
  const commander = await game.createPlayer(COMMANDER)
  await buildOutpost(game, commander.id, GARRISON)
  await game.db
    .insert(game.schema.outpostVeterans)
    .values({ playerId: commander.id, name: 'Stary [b]Zbyszko' })
  const rogue = await game.play({ ...ROGUE, blessing: 'willpower', blessingValue: 5 })
  const report = rogue.section('Raport szpiega')
  const spy = async (espionage: number, ...rolls: number[]) => {
    await rogue.set({ espionage })
    await forgetOffences(game, rogue)
    await visit(rogue, commander)
    await rogue.roll(1, ...rolls)
    await rogue.act(SPY, SPIED)
    // Tytuł, dowódca i liczba ziem są zawsze; szczegóły premii i załogi zaczynają się od myślnika.
    return (await lastLog(game, rogue)).split('\n').filter((line) => !line.startsWith('- ')).length - 3
  }
  expect(await spy(8, 0)).toBe(1)
  await expect(report).toContainText(`Dowódca: ${commander.name}`)
  await expect(report).toContainText('Liczba ziem: 40')
  await expect(report).toContainText('Sztuk złota: 4 321')
  await expect(rogue.flash).toContainText(
    'Podczas szpiegowania zużyłeś energii: 2, otrzymałeś 120 PD, a umiejętność szpiegostwa wzrosła o 0,12.',
  )
  expect(await rogue.row()).toMatchObject({ energy: 98, espionage: 8.12, exp: 120, blessing: null })
  expect(await offencesOf(game, rogue, commander)).toEqual([['player_espionage', 1]])
  expect(await lastLog(game, commander)).toBe('')

  expect(await spy(20, 0, 0, 0)).toBe(3)
  expect(await spy(40, 0, 0, 0, 0, 0, 0)).toBe(6)
  expect(await spy(41)).toBe(ALL_FACTS)
  for (const fact of [
    'Morale armii: 12,5',
    'Zmęczenie armii: 7',
    'Punktów Akcji: 4',
    'Wojowników: 300',
    'Łuczników: 100',
    'Katapult: 11',
    'Barykad: 22',
    'Siła ataku: 6%',
    'Wpływy z danin: 9%',
    // Znaczniki w imieniu weterana nie działają w raporcie.
    'Stary (b)Zbyszko (atak: 0, obrona: 0)',
    'Bestie: brak',
  ]) {
    await expect(report).toContainText(fact)
  }
})

test('schwytany szpieg trafia do lochów, a próby liczą się razem z wywiadem u dowódcy', async ({ game }) => {
  const commander = await game.createPlayer(COMMANDER)
  await buildOutpost(game, commander.id, GARRISON)
  const rogue = await game.play(ROGUE)
  await visit(rogue, commander)
  await rogue.roll(100)
  await rogue.act(SPY, 'wartownicy zorientowali się co do Twoich intencji')
  await expect(rogue.page).toHaveURL(/\/lochy$/)
  expect(await sentenceOf(game, rogue)).toMatchObject({ verdict: 'Szpiegostwo', duration: 2, bail: 20_000 })
  expect(await rogue.row()).toMatchObject({ location: 'jail', energy: 98, espionage: 20.03, exp: 0 })
  expect(await lastLog(game, commander)).toContain('dowódca strażnicy doniósł Ci')

  await visit(rogue, commander)
  await expect(crimeRow(rogue, OUTPOST)).toContainText('kiedy siedzisz za kratkami')
  await rogue.set({ location: 'altara' })
  for (const button of ['Szpieguj', SPY]) {
    await visit(rogue, commander)
    await rogue.roll(1, 0, 0, 0)
    await rogue.act(button, SPIED)
  }
  expect(await offencesOf(game, rogue, commander)).toEqual([['player_espionage', 3]])
  await expect(crimeRow(rogue, OUTPOST)).toContainText('więcej niż 3 razy na reset')
})

test('nie każdą strażnicę da się szpiegować', async ({ game }) => {
  const commander = await game.createPlayer(COMMANDER)
  const rogue = await game.play({ ...ROGUE, energy: 1.6 })
  await visit(rogue, commander)
  await expect(crimeRow(rogue, 'Wywiad')).toBeVisible()
  await expect(crimeRow(rogue, OUTPOST)).toHaveCount(0)

  await buildOutpost(game, commander.id, { size: 20 })
  await visit(rogue, commander)
  await expect(crimes(rogue).getByRole('button', { name: SPY })).toBeVisible()
  await updateOutpost(game, commander.id, { size: 40 })
  await rogue.act(SPY, 'Jesteś zbyt zmęczony, odpocznij!')
  await expect(crimeRow(rogue, OUTPOST)).toContainText('Jesteś zbyt zmęczony, odpocznij!')

  await rogue.set({ energy: 50 })
  await visit(rogue, commander)
  await expect(crimes(rogue).getByRole('button', { name: SPY })).toBeVisible()
  const { outposts } = game.schema
  await game.db.delete(outposts).where(eq(outposts.playerId, commander.id))
  await rogue.act(SPY, 'Ten mieszkaniec nie ma strażnicy.')
  expect(await rogue.row()).toMatchObject({ energy: 50, location: 'altara' })
})

test('wypatrzoną bestię można zabić na zawsze', async ({ game }) => {
  const commander = await game.createPlayer(COMMANDER)
  await buildOutpost(game, commander.id, GARRISON)
  const beast = await giveBeast(game, commander, 'Wilk Azor')
  const rogue = await game.play({ ...ROGUE, blessing: 'speed', blessingValue: 5 })
  await visit(rogue, commander)
  await expect(crimeRow(rogue, OUTPOST)).toBeVisible()
  const hunt = crimeRow(rogue, 'Skrytobójstwo bestii: Wilk Azor')
  await expect(hunt).toHaveCount(0)
  // Jedyny fakt, którego szpieg się dowiaduje, to lista bestii.
  await rogue.set({ espionage: 8 })
  await rogue.roll(1, ALL_FACTS - 1)
  await rogue.act(SPY, SPIED)
  await expect(rogue.section('Raport szpiega')).toContainText(
    'Wilk Azor (atak: 5, obrona: 6, modyfikator morale: 9)',
  )
  await expect(hunt).toBeVisible()
  expect(await knownBeastsOf(game, rogue)).toEqual([beast.id])

  await rogue.set({ blessing: 'speed', blessingValue: 5, exp: 0 })
  await rogue.roll(1)
  await rogue.act(HUNT, 'podszedłeś niezauważenie do bestii', { confirm: true })
  await expect(rogue.flash).toContainText('Na skrytobójstwo zużyłeś energii: 9 i otrzymałeś 300 PD.')
  await expect(hunt).toHaveCount(0)
  expect(await rogue.row()).toMatchObject({ energy: 89, exp: 300, blessing: null })
  expect(await coreRow(game, beast.coreId)).toBeUndefined()
  expect(await knownBeastsOf(game, rogue)).toEqual([])
  const notice = await lastLog(game, commander)
  expect(notice).toContain('bezpowrotnie zabił Twoją bestię [b]Wilk Azor[/b]')
  expect(notice).not.toContain(rogue.name)
})

test('schwytany łowca bestii trafia do lochów', async ({ game }) => {
  const { commander, beast, rogue } = await trackBeast(game)
  await rogue.roll(100)
  await rogue.act(HUNT, 'straż zauważyła Twój ruch', { confirm: true })
  await expect(rogue.page).toHaveURL(/\/lochy$/)
  expect(await sentenceOf(game, rogue)).toMatchObject({
    verdict: 'Próba skrytobójstwa bestii',
    duration: 2,
    bail: 150_000,
  })
  expect(await rogue.row()).toMatchObject({ energy: 91, exp: 0 })
  expect(await coreRow(game, beast.coreId)).toMatchObject({ status: 'outpost' })
  expect(await offencesOf(game, rogue, commander)).toEqual([])
  expect(await lastLog(game, commander)).toContain('ktoś próbował zabić jedną z Twoich bestii')
})

test('nie na każdą bestię wolno polować', async ({ game }) => {
  const { commander, beast, rogue } = await trackBeast(game)
  const row = crimeRow(rogue, 'Skrytobójstwo bestii: Wilk Azor')
  const refuse = async (message: string, change: () => Promise<unknown>, restore: () => Promise<unknown>) => {
    await visit(rogue, commander)
    await expect(row.getByRole('button', { name: HUNT })).toBeVisible()
    await change()
    await rogue.act(HUNT, message, { confirm: true })
    await expect(row).toContainText(message)
    await restore()
  }
  const { hp } = await rogue.row()
  const rogueState = (state: PlayerSetup, message: string, healthy: PlayerSetup) =>
    refuse(
      message,
      () => rogue.set(state),
      () => rogue.set(healthy),
    )
  await rogueState({ hp: 0 }, 'jesteś martwy!', { hp })
  await rogueState({ immune: true }, 'posiadasz immunitet!', { immune: false })
  await rogueState({ energy: 8.9 }, 'Jesteś zbyt zmęczony, odpocznij!', { energy: 100 })
  await refuse(
    'konto jej właściciela jest zablokowane',
    () => commander.set({ frozenDays: 2 }),
    () => commander.set({ frozenDays: 0 }),
  )
  const { tribes, tribeMembers, jailSentences } = game.schema
  await refuse(
    'w strażnicach członków swojego klanu',
    async () => {
      const [tribe] = await game.db
        .insert(tribes)
        .values({ name: `Klan ${commander.name}`, tag: '', ownerId: commander.id })
        .returning()
      await game.db
        .insert(tribeMembers)
        .values([rogue, commander].map(({ id }) => ({ playerId: id, tribeId: tribe!.id, active: true })))
    },
    () => game.db.delete(tribes).where(eq(tribes.ownerId, commander.id)),
  )
  await refuse(
    'kiedy siedzisz za kratkami',
    () => lockUp(game, rogue),
    async () => {
      await game.db.delete(jailSentences).where(eq(jailSentences.playerId, rogue.id))
      await rogue.set({ location: 'altara' })
    },
  )

  // Dowódca odesłał bestię, zanim łotrzyk zdążył się do niej podkraść.
  await visit(rogue, commander)
  await expect(row.getByRole('button', { name: HUNT })).toBeVisible()
  const { outpostBeasts } = game.schema
  await game.db.delete(outpostBeasts).where(eq(outpostBeasts.id, beast.id))
  await rogue.act(HUNT, 'Nie wiesz o takiej bestii w tej strażnicy.', { confirm: true })
  await expect(row).toHaveCount(0)
  expect(await rogue.row()).toMatchObject({ energy: 100, location: 'altara' })
  expect((await rowOf(game, commander)).location).toBe('altara')
})
