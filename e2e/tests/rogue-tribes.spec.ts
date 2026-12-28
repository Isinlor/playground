import type { AstralKey } from '@orodlin/server/core/inventory'
import { addAstral } from '@orodlin/server/core/inventory'
import { eq } from 'drizzle-orm'
import { lastLog } from '../support/cores.ts'
import { expect, type Game, type PlayerSetup, type Session, test } from '../support/fixtures.ts'
import { crimeRow, crimes, offencesOf, ROGUE, sentenceOf } from '../support/rogue.ts'
import { type Clan, foundClan } from '../support/tribes.ts'

/** Jedyny klanowicz na poziomie 10: włamanie kosztuje 1,05 energii, a wywiad 0,05. */
const LEADER = { level: 10 } as const satisfies PlayerSetup
const BLESSED = { blessing: 'agility', blessingValue: 5 } as const
const TREASURY = 'Włam się do skarbca'
const STORE = 'Włam się do magazynów'
const SPY = 'Szpieguj klan'
const SPIED = 'Twoje obserwacje nie poszły na marne!'
const EMPTY = 'spoglądając na pustą skrzynkę!'
const STORES = ['warehouse', 'herbarium', 'astral'] as const
/** Miejsca towarów na liście, z której losuje włamywacz. */
const CRATES = { mithril: 0, pine: 6, coal: 10, illani_seeds: 0, illani: 4 }

const inspect = (rogue: Session, clan: Clan) => rogue.goto(`/klany/${clan.id}`)
async function forgetOffences(game: Game, rogue: { id: number }) {
  const { rogueOffences } = game.schema
  await game.db.delete(rogueOffences).where(eq(rogueOffences.rogueId, rogue.id))
}
async function piecesOf(game: Game, rogue: { id: number }) {
  const { astralPieces } = game.schema
  const rows = await game.db.select().from(astralPieces).where(eq(astralPieces.ownerId, rogue.id))
  return rows.map(({ kind, tier, piece, amount }) => [kind, tier, piece, amount])
}

test('włamywacz wynosi część złota ze skarbca klanu', async ({ game }) => {
  const clan = await foundClan(game, { leader: LEADER, gold: 1000 })
  const rogue = await game.play({ ...ROGUE, ...BLESSED, gold: 10 })
  await inspect(rogue, clan)
  await expect(crimeRow(rogue, 'Włamanie do skarbca')).toContainText('1,05')
  await rogue.roll(1, 2)
  await rogue.act(TREASURY, 'zabrałeś stamtąd 20 sztuk złota')
  await expect(rogue.flash).toContainText(
    'Na kradzież zużyłeś energii: 1,05, otrzymałeś 30 PD, a umiejętność złodziejstwo wzrosła o 0,04.',
  )
  expect(await rogue.row()).toMatchObject({
    gold: 30,
    energy: 98.95,
    exp: 30,
    robbery: 20.04,
    blessing: null,
  })
  expect((await clan.row()).gold).toBe(980)
  expect(await offencesOf(game, rogue, clan)).toEqual([['tribe_theft', 1]])
  const notice = await lastLog(game, clan.leader)
  expect(notice).toContain('Po drobnych obliczeniach doszedłeś do wniosku, że nie ma [b]20[/b] sztuk złota.')
  expect(notice).not.toContain(rogue.name)
})

test('w pustym klanie łup przepada', async ({ game }) => {
  const clan = await foundClan(game, { leader: LEADER, gold: 0 })
  const rogue = await game.play({ ...ROGUE, gold: 10 })
  await inspect(rogue, clan)
  await rogue.roll(1)
  await rogue.act(TREASURY, EMPTY)
  expect(await rogue.row()).toMatchObject({ gold: 10, exp: 20, robbery: 20.1 })
  expect(await lastLog(game, clan.leader)).toContain('odkryłeś, że niczego nie brakuje')

  // Trzy puste skrzynie w magazynie i zupełnie pusty magazyn astralny.
  await rogue.roll(1, 0, 0, 1, 2)
  await rogue.act(STORE, EMPTY)
  await rogue.roll(1, 2)
  await rogue.act(STORE, EMPTY)
  expect(await rogue.row()).toMatchObject({ exp: 60, robbery: 20.3 })
  expect(await offencesOf(game, rogue, clan)).toEqual([['tribe_theft', 3]])
})

test('włamywacz trafia do przypadkowego magazynu, a mistrz wybiera sam', async ({ game }) => {
  const clan = await foundClan(game, {
    leader: { level: 1 },
    goods: { mithril: 100, pine: 200, coal: 300, illani: 50, illani_seeds: 40 },
  })
  const rogue = await game.play({ ...ROGUE, robbery: 5 })
  const before = await rogue.resources()
  await inspect(rogue, clan)
  await expect(crimeRow(rogue, 'Włamanie do magazynów')).toBeVisible()
  await expect(crimes(rogue).getByLabel('Dokąd się włamać')).toHaveCount(0)
  await rogue.roll(1, STORES.indexOf('warehouse'), CRATES.pine, 1)
  await rogue.act(STORE, 'zabrałeś stamtąd 2 drewna sosnowego')
  await expect(rogue.flash).toContainText('otrzymałeś 1 000 PD, a umiejętność złodziejstwo wzrosła o 3,2.')
  expect(await lastLog(game, clan.leader)).toContain('że nie ma [b]2[/b] drewna sosnowego.')
  expect(await clan.stock()).toMatchObject({ pine: 198, coal: 300 })
  expect((await rogue.resources()).pine).toBe(before.pine + 2)

  const steal = async (store: string, rolls: number[], message: string) => {
    await rogue.set({ robbery: 40, exp: 0 })
    await forgetOffences(game, rogue)
    await inspect(rogue, clan)
    await crimes(rogue).getByLabel('Dokąd się włamać').selectOption(store)
    await rogue.roll(1, ...rolls)
    await rogue.act(STORE, message)
  }
  await steal('Magazyn', [CRATES.coal, 2], 'zabrałeś stamtąd 6 brył węgla')
  await steal('Magazyn', [CRATES.mithril, 1], 'zabrałeś stamtąd 1 mithrilu')
  await steal('Zielnik', [CRATES.illani_seeds, 2], 'zabrałeś stamtąd 1 nasion illani')
  await steal('Zielnik', [1, CRATES.illani, 2], 'zabrałeś stamtąd 1 illani')
  expect(await clan.stock()).toMatchObject({ coal: 294, mithril: 99, illani: 49, illani_seeds: 39 })

  // Klan urósł, więc wybór magazynu przestał być możliwy, choć strona jeszcze go pokazuje.
  await inspect(rogue, clan)
  await crimes(rogue).getByLabel('Dokąd się włamać').selectOption('Zielnik')
  await clan.leader.set({ level: 50 })
  await rogue.act(STORE, 'by wybierać sobie magazyn')
})

test('z magazynu astralnego ginie kawałek planu albo cały komponent', async ({ game }) => {
  const clan = await foundClan(game, { leader: LEADER })
  const give = (key: AstralKey, amount?: number) => addAstral(game.db, { tribeId: clan.id }, key, amount)
  await give({ kind: 'M', tier: 0, piece: 1 }, 2)
  await give({ kind: 'C', tier: 2, piece: 0 })
  const rogue = await game.play(ROGUE)
  await inspect(rogue, clan)
  await rogue.roll(1, STORES.indexOf('astral'), 12, 0)
  await rogue.act(STORE, 'zabrałeś stamtąd kawałek mapy lub planu')
  await expect(rogue.flash).toContainText('otrzymałeś 400 PD, a umiejętność złodziejstwo wzrosła o 1,6.')
  expect(await piecesOf(game, rogue)).toEqual([['M', 0, 1, 1]])
  await rogue.roll(1, STORES.indexOf('astral'), 11, 0)
  await rogue.act(STORE, 'zabrałeś stamtąd kompletny komponent')
  expect(await piecesOf(game, rogue)).toEqual([
    ['M', 0, 1, 1],
    ['C', 2, 0, 1],
  ])
  const { astralPieces } = game.schema
  const left = await game.db.select().from(astralPieces).where(eq(astralPieces.tribeId, clan.id))
  expect(left).toMatchObject([{ kind: 'M', amount: 1 }])
})

for (const { button, crime, verdict, bail, gain, message, notice } of [
  {
    button: TREASURY,
    crime: 'tribe_theft',
    verdict: 'Próba włamania do klanu',
    bail: 90_000,
    gain: { robbery: 20.08, energy: 98.95 },
    message: 'Kiedy próbowałeś zakraść się do siedziby klanu',
    notice: 'próbował okraść siedzibę Twojego klanu',
  },
  {
    button: STORE,
    crime: 'tribe_theft',
    verdict: 'Próba włamania do klanu',
    bail: 63_000,
    gain: { robbery: 20.002, energy: 98.95 },
    message: 'Kiedy próbowałeś zakraść się do siedziby klanu',
    notice: 'próbował okraść siedzibę Twojego klanu',
  },
  {
    button: SPY,
    crime: 'tribe_espionage',
    verdict: 'Szpiegostwo',
    bail: 5000,
    gain: { espionage: 20.01, energy: 99.95 },
    message: 'członkowie zorientowali się co do Twoich intencji',
    notice: 'Członkowie klanu donieśli Ci',
  },
]) {
  test(`„${button}”: schwytany łotrzyk trafia do lochów`, async ({ game }) => {
    const clan = await foundClan(game, { leader: LEADER, gold: 1000 })
    const rogue = await game.play(ROGUE)
    await inspect(rogue, clan)
    await rogue.roll(100)
    await rogue.act(button, message)
    await expect(rogue.page).toHaveURL(/\/lochy$/)
    expect(await sentenceOf(game, rogue)).toMatchObject({ verdict, duration: 4, bail })
    expect(await rogue.row()).toMatchObject({ location: 'jail', exp: 0, ...gain })
    expect((await clan.row()).gold).toBe(1000)
    expect(await offencesOf(game, rogue, clan)).toEqual([[crime, 1]])
    const log = await lastLog(game, clan.leader)
    expect(log).toContain(notice)
    expect(log).toContain(rogue.name)
  })
}

test('im lepszy szpieg, tym więcej wie o majątku klanu', async ({ game }) => {
  const clan = await foundClan(game, { leader: LEADER, gold: 2222, goods: { coal: 77 } })
  const rogue = await game.play({ ...ROGUE, ...BLESSED })
  const report = rogue.section('Raport szpiega')
  const spy = async (espionage: number, ...rolls: number[]) => {
    await rogue.set({ espionage })
    await inspect(rogue, clan)
    await rogue.roll(1, ...rolls)
    await rogue.act(SPY, SPIED)
    return (await lastLog(game, rogue)).split('\n').length - 1
  }
  expect(await spy(5, 26)).toBe(1)
  await expect(report).toContainText(`Nazwa klanu: ${clan.name}`)
  await expect(report).toContainText('Sztuki złota: 2 222')
  await expect(rogue.flash).toContainText(
    'Podczas szpiegowania zużyłeś energii: 0,05, otrzymałeś 70 PD, a umiejętność szpiegostwa wzrosła o 0,1.',
  )
  expect(await rogue.row()).toMatchObject({ energy: 99.95, espionage: 5.1, exp: 70, blessing: null })
  expect(await lastLog(game, clan.leader)).toBe('')

  expect(await spy(10, 0, 0, 0, 0, 0, 0, 0)).toBe(7)
  expect(await spy(20, ...Array<number>(14).fill(0))).toBe(14)
  await expect(crimeRow(rogue, 'Wywiad')).toContainText(
    'Nie możesz szpiegować klanu więcej niż 3 razy na reset.',
  )
  expect(await offencesOf(game, rogue, clan)).toEqual([['tribe_espionage', 3]])

  await forgetOffences(game, rogue)
  expect(await spy(21)).toBe(27)
  await expect(report).toContainText('Bryły węgla: 77')
})

test('nie każdy i nie zawsze może skrzywdzić klan', async ({ game }) => {
  const clan = await foundClan(game, { leader: LEADER, gold: 1000 })
  const rogue = await game.play({ ...ROGUE, energy: 100 })
  const healthy = { hp: (await rogue.row()).hp, energy: 100, immune: false, location: 'altara' } as const
  const { rogueOffences, tribeMembers } = game.schema
  for (const button of [TREASURY, STORE, SPY]) {
    const offer = crimes(rogue).getByRole('button', { name: button })
    const refuse = async (message: string, change: () => Promise<unknown>) => {
      await rogue.set(healthy)
      await inspect(rogue, clan)
      await expect(offer).toBeVisible()
      await change()
      await rogue.act(button, message)
      await expect(offer).toHaveCount(0)
    }
    await refuse('jesteś martwy!', () => rogue.set({ hp: 0 }))
    await refuse('posiadasz immunitet!', () => rogue.set({ immune: true }))
    await refuse('Jesteś zbyt zmęczony, odpocznij!', () => rogue.set({ energy: 0.04 }))
    const own = button === SPY ? 'szpiegować własnego klanu' : 'włamać do własnego klanu'
    await refuse(own, () =>
      game.db.insert(tribeMembers).values({ playerId: rogue.id, tribeId: clan.id, active: true }),
    )
    await game.db.delete(tribeMembers).where(eq(tribeMembers.playerId, rogue.id))
  }
  await rogue.set(healthy)
  await inspect(rogue, clan)
  await expect(crimes(rogue).getByRole('button', { name: SPY })).toBeVisible()
  await game.db.insert(rogueOffences).values({
    rogueId: rogue.id,
    kind: 'tribe_espionage',
    targetId: clan.id,
    times: 3,
  })
  await rogue.act(SPY, 'więcej niż 3 razy na reset')

  // Siedziby klanów stoją tylko w miastach.
  for (const button of [TREASURY, STORE]) {
    await rogue.set({ location: 'altara' })
    await inspect(rogue, clan)
    await expect(crimes(rogue).getByRole('button', { name: button })).toBeVisible()
    await rogue.set({ location: 'forest' })
    await crimes(rogue).getByRole('button', { name: button }).click()
    await expect(crimes(rogue)).toHaveCount(0)
  }

  await rogue.set({ location: 'altara', class: 'mage' })
  await inspect(rogue, clan)
  await expect(rogue.section('Członkowie')).toBeVisible()
  await expect(crimes(rogue)).toHaveCount(0)
  expect(await rogue.row()).toMatchObject({ energy: 100, exp: 0 })
  expect((await clan.row()).gold).toBe(1000)
})
