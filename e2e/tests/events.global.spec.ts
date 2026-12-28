import type { WorldEvent } from '@orodlin/shared'
import { and, desc, eq, isNull } from 'drizzle-orm'
import { expect, type Game, test } from '../support/fixtures.ts'

/** Losowe zdarzenia przychodzą z głównym resetem. Rzuty podajemy w kolejności, w jakiej pyta o nie los. */
const EVENTFUL = 2
const GOOD = 0
const BAD = 1
const RUMOUR = 'Plotki głoszą, że w krainie wydarzyło się coś nowego.'

const calm = async (game: Game): Promise<void> => {
  const { updates, worldEventLog, worldEvents } = game.schema
  await game.db.delete(worldEvents)
  await game.db.delete(worldEventLog)
  await game.db.delete(updates).where(and(isNull(updates.authorId), eq(updates.title, 'Obwieszczenie')))
}
test.beforeEach(({ game }) => calm(game))
test.afterEach(({ game }) => calm(game))

async function running(game: Game, name: WorldEvent) {
  const { worldEvents } = game.schema
  const [row] = await game.db.select().from(worldEvents).where(eq(worldEvents.name, name))
  return row
}
async function chronicled(game: Game) {
  const { worldEventLog } = game.schema
  const [row] = await game.db.select().from(worldEventLog).orderBy(desc(worldEventLog.id)).limit(1)
  return row
}
async function herald(game: Game): Promise<string> {
  const { updates } = game.schema
  const [row] = await game.db.select().from(updates).orderBy(desc(updates.id)).limit(1)
  return row!.body
}
/** Wpisy o zdarzeniach w dzienniku gracza, od najstarszego. */
async function news(game: Game, playerId: number): Promise<string[]> {
  const { logEntries } = game.schema
  const rows = await game.db
    .select({ body: logEntries.body })
    .from(logEntries)
    .where(and(eq(logEntries.playerId, playerId), eq(logEntries.category, 'event')))
    .orderBy(logEntries.id)
  return rows.map(({ body }) => body)
}
/** Miejsce numeru wśród wszystkich, spośród których losuje los. */
function place(ids: { id: number }[], id: number): number {
  const sorted = [...new Set(ids.map((row) => row.id))].sort((a, b) => a - b)
  expect(sorted).toContain(id)
  return sorted.indexOf(id)
}

test('spokojny dzień nie przynosi żadnych zdarzeń', async ({ game }) => {
  const hero = await game.createPlayer()
  await game.reset('small')
  await game.reset('main', [3])
  expect(await chronicled(game)).toBeUndefined()
  expect(await news(game, hero.id)).toEqual([])
})

test('gracz dowiaduje się o zdarzeniu z dziennika, wieści i kronik', async ({ game }) => {
  const hero = await game.play()
  // Klęska nr 9: pożar, dwa dni ognia i pięć dni reperkusji.
  await game.reset('main', [EVENTFUL, BAD, 9, 2, 5])
  await hero.goto('/dziennik')
  await expect(hero.page.getByText(RUMOUR)).toBeVisible()
  await hero.page.getByRole('link', { name: 'Kronik Orodlinu' }).click()
  await expect(hero.page).toHaveURL('/kroniki/zdarzenia')
  const active = hero.section('Aktywne').getByRole('row').filter({ hasText: 'Pożar w lesie' })
  await expect(active).toContainText('cała kraina')
  await expect(active).toContainText('22')
  await expect(active).toContainText('55')
  await hero.goto('/wiesci')
  await expect(hero.page.getByRole('main')).toContainText('Obwieszczenie')
  await expect(hero.page.getByRole('main')).toContainText('Rzucił kulę ognia pod własne nogi.')
  await expect(hero.page.getByRole('main')).toContainText('Czas trwania zdarzenia: 2 dni.')
  await expect(hero.page.getByRole('main')).toContainText('Reperkusje zdarzenia: 5 dni.')
})

const REALM: { name: WorldEvent; fate: number[]; row: object; tale: string[] }[] = [
  {
    name: 'trees_on_ground',
    fate: [GOOD, 5, 7],
    row: { good: true, mainResets: 0, afterResets: 77, location: null, detail: null },
    tale: ['Niesamowita wichura', 'Reperkusje zdarzenia: 7 dni.'],
  },
  {
    name: 'rich_mine',
    fate: [GOOD, 6, 1, 3],
    row: { good: true, mainResets: 0, afterResets: 11, location: null, detail: 'iron' },
    tale: ['urodzajnymi złożami żelaza', 'Reperkusje zdarzenia: 1 dzień.'],
  },
  {
    name: 'magic_breakthrough',
    fate: [GOOD, 7, 3],
    row: { good: true, mainResets: 33, afterResets: 0, location: null, detail: null },
    tale: ['Telion', 'Czas trwania zdarzenia: 3 dni.'],
  },
  {
    name: 'eclipse',
    fate: [GOOD, 8, 2],
    row: { good: true, mainResets: 22, afterResets: 0, location: null, detail: null },
    tale: ['kradzież to pestka'],
  },
  {
    name: 'blood_frenzy',
    fate: [GOOD, 9, 1],
    row: { good: true, mainResets: 11, afterResets: 0, location: null, detail: null },
    tale: ['Do brrroni!'],
  },
  {
    name: 'fire_in_forest',
    fate: [BAD, 9, 3, 7],
    row: { good: false, mainResets: 33, afterResets: 77, location: null, detail: null },
    tale: ['Zachary'],
  },
  {
    name: 'cave_in',
    fate: [BAD, 10, 1, 2, 0],
    row: { good: false, mainResets: 11, afterResets: 22, location: null, detail: 'copper' },
    tale: ['wydobycie miedzi będzie mniejsze'],
  },
  {
    name: 'antimagic_field',
    fate: [BAD, 11, 5, 0],
    row: { good: false, mainResets: 55, afterResets: 0, location: 'altara', detail: null },
    tale: ['pole antymagiczne', 'Zdarzenie objęło miasto Meredith.'],
  },
  {
    name: 'high_crime',
    fate: [BAD, 12, 4, 1],
    row: { good: false, mainResets: 44, afterResets: 0, location: 'ardulith', detail: null },
    tale: ['kradzież będzie znacznie utrudniona', 'Zdarzenie objęło miasto Agarakar.'],
  },
  {
    name: 'rusty_weapons',
    fate: [BAD, 13, 1, 1],
    row: { good: false, mainResets: 11, afterResets: 0, location: 'ardulith', detail: null },
    tale: ['rdza pojawiła się'],
  },
]
test('każde zdarzenie w krainie ma swój czas, miejsce i obwieszczenie', async ({ game }) => {
  const hero = await game.createPlayer()
  for (const { name, fate, row, tale } of REALM) {
    await calm(game)
    await game.reset('main', [EVENTFUL, ...fate])
    expect(await running(game, name)).toEqual({ name, ...row })
    const body = await herald(game)
    for (const fragment of tale) expect(body).toContain(fragment)
    expect(body).not.toContain('{')
    expect(await chronicled(game)).toMatchObject({ name, players: 0 })
  }
  expect(await news(game, hero.id)).toHaveLength(REALM.length)
})

test('trwające zdarzenie nie przychodzi drugi raz, a złoża się nie powtarzają', async ({ game }) => {
  await game.reset('main', [EVENTFUL, BAD, 10, 3, 7, 0])
  // Miedź zajął już zawał, więc druga na liście, po cynku, jest cyna.
  await game.reset('main', [EVENTFUL, GOOD, 6, 7, 1])
  expect(await running(game, 'rich_mine')).toMatchObject({ detail: 'tin' })
  // Bez zawału dziesiąte miejsce wśród klęsk zajmuje pole antymagiczne.
  await game.reset('main', [EVENTFUL, BAD, 10, 1, 0])
  expect(await running(game, 'antimagic_field')).toMatchObject({ mainResets: 11 })
  expect(await running(game, 'cave_in')).toMatchObject({ mainResets: 31, afterResets: 77, detail: 'copper' })
})

test('z każdym resetem mija zdarzenie, a po nim jego reperkusje', async ({ game }) => {
  const { worldEvents } = game.schema
  await game.db.insert(worldEvents).values([
    { name: 'cave_in', good: false, mainResets: 1, afterResets: 2, detail: 'tin' },
    { name: 'high_crime', good: false, mainResets: 1, location: 'altara' },
  ])
  const caveIn = () => running(game, 'cave_in')
  await game.reset('small')
  expect(await caveIn()).toMatchObject({ mainResets: 0, afterResets: 2, detail: 'tin' })
  expect(await running(game, 'high_crime')).toMatchObject({ mainResets: 0, afterResets: 0, location: null })
  await game.reset('small')
  expect(await caveIn()).toMatchObject({ mainResets: 0, afterResets: 1, detail: 'tin' })
  await game.reset('main')
  expect(await caveIn()).toMatchObject({ mainResets: 0, afterResets: 0, detail: null })
  await game.reset('small')
  expect(await caveIn()).toMatchObject({ mainResets: 0, afterResets: 0 })
})

/** Sprowadza zdarzenie na samego bohatera: los wybiera jedną ofiarę i trafia właśnie na niego. */
async function strikeHero(
  game: Game,
  hero: { id: number },
  event: [side: number, index: number],
  eligible: { id: number }[],
  rolls: number[],
): Promise<string> {
  await game.reset('main', [EVENTFUL, ...event, 1, place(eligible, hero.id), ...rolls])
  const [own, rumour] = (await news(game, hero.id)).slice(-2)
  expect(rumour).toContain(RUMOUR)
  return own!
}
const everyone = (game: Game) => game.db.select({ id: game.schema.players.id }).from(game.schema.players)

test('zwrot podatku i kradzież depozytów zmieniają stan konta w banku', async ({ game }) => {
  const hero = await game.play({ bank: 12_345 })
  // Bank dolicza przy resecie odsetki, więc procent liczymy od tego, co zostało po nich.
  const refund = await strikeHero(game, hero, [GOOD, 2], await everyone(game), [5])
  const [, gained] = /^Otrzymałeś zwrot podatku w wysokości 5% \((.+)\) kwoty posiadanej w banku\.$/.exec(
    refund,
  )!
  const rich = (await hero.row()).bank
  const before = rich - Number(gained!.replaceAll(/\s/g, ''))
  expect(rich).toBe(before + Math.floor(before * 0.05))
  expect(await chronicled(game)).toMatchObject({ name: 'tax_ref', players: 1 })

  await hero.set({ bank: 1000 })
  const robbery = await strikeHero(game, hero, [BAD, 8], await everyone(game), [3])
  expect(robbery).toMatch(/^Zdefraudowano 3% \(\d+\) kwoty posiadanej w banku\.$/)
  const stolen = Number(/\((\d+)\)/.exec(robbery)![1])
  expect(stolen).toBeGreaterThan(0)
  expect(await chronicled(game)).toMatchObject({ name: 'stole_deposit', players: 1 })
  await hero.goto('/dziennik')
  await expect(hero.page.getByText('Zdefraudowano 3%')).toBeVisible()
  await hero.goto('/kroniki/zdarzenia')
  const recent = hero.section('Ostatnie').getByRole('row').filter({ hasText: 'Kradzież depozytów' })
  await expect(recent).toContainText('1')
})

test('gody chowańców przynoszą nowego pupilka, a zaraza osłabia chore zwierzęta', async ({ game }) => {
  const hero = await game.play()
  const { cores } = game.schema
  const born = await strikeHero(
    game,
    hero,
    [GOOD, 1],
    await everyone(game),
    [1, 1000, 1000, 1000, 1000, 0, 1],
  )
  expect(born).toContain('to Łasica! Nowy pupilek został umieszczony w zagrodzie chowańców.')
  const mine = () => game.db.select().from(cores).where(eq(cores.ownerId, hero.id))
  const [weasel] = await mine()
  expect(weasel).toMatchObject({ speciesId: 1, attack: 10, defence: 10, speed: 120, hp: 20, status: 'idle' })

  const all = await game.db.select({ id: cores.id }).from(cores)
  await game.reset('main', [EVENTFUL, BAD, 6, 1, place(all, weasel!.id), 5])
  expect((await mine())[0]).toMatchObject({ attack: 9.5, defence: 9.5, speed: 114, maxHp: 20 })
  expect((await news(game, hero.id)).at(-2)).toContain('część Twoich chowańców straciła do 5% statystyk')
  expect(await chronicled(game)).toMatchObject({ name: 'familiar_illness', players: 1 })
  await hero.goto('/wiesci')
  await expect(hero.page.getByRole('main')).toContainText('Liczba graczy, których objęło zdarzenie: 1.')
})

test('zdarzenia na polach i w kopalniach trafiają tylko w tych, którzy je mają', async ({ game }) => {
  const hero = await game.createPlayer()
  const { farmFields, farms, mineDeposits } = game.schema
  await game.db.insert(farms).values({ playerId: hero.id, town: 'altara' })
  await game.db.insert(farmFields).values({ playerId: hero.id, town: 'altara', herb: 'illani', amount: 20 })
  await game.db.insert(mineDeposits).values({ playerId: hero.id, deposit: 'copper', amount: 1000 })
  const farmers = await game.db.select({ id: farmFields.playerId }).from(farmFields)
  const miners = await game.db.select({ id: mineDeposits.playerId }).from(mineDeposits)
  const field = async () =>
    (await game.db.select().from(farmFields).where(eq(farmFields.playerId, hero.id)))[0]
  const copper = async () =>
    (await game.db.select().from(mineDeposits).where(eq(mineDeposits.playerId, hero.id)))[0]!.amount

  expect(await strikeHero(game, hero, [GOOD, 0], farmers, [4])).toContain('niezwykle rozrośnięte rośliny')
  expect(await field()).toMatchObject({ amount: 20, richFields: 4 })
  expect(await strikeHero(game, hero, [BAD, 0], farmers, [7])).toContain('straciłeś 7')
  expect(await field()).toMatchObject({ amount: 13 })
  expect(await strikeHero(game, hero, [GOOD, 3], miners, [0, 15])).toContain('bogatą żyłę miedzi')
  expect(await copper()).toBe(1150)
  expect(await strikeHero(game, hero, [BAD, 2], miners, [0, 20])).toContain('Straciłeś 20% zasobów miedzi')
  expect(await copper()).toBe(920)

  // Los trafił na złoże, którego gracz nie ma: plotka jest, ale nikomu nic się nie stało.
  await game.reset('main', [EVENTFUL, BAD, 3, 1, place(miners, hero.id), 1])
  expect(await chronicled(game)).toMatchObject({ name: 'cave_in_player', players: 0 })
})

test('łaska króla i najazd goblinów zmieniają Punkty Akcji strażnicy', async ({ game }) => {
  const hero = await game.createPlayer()
  const { outposts } = game.schema
  await game.db.insert(outposts).values({ playerId: hero.id, turns: 5, gold: 100_000 })
  const owners = await game.db.select({ id: outposts.playerId }).from(outposts)
  const turns = async () =>
    (await game.db.select().from(outposts).where(eq(outposts.playerId, hero.id)))[0]!.turns
  // Każdy reset daje strażnicy dwa Punkty Akcji.
  expect(await strikeHero(game, hero, [GOOD, 4], owners, [25])).toBe(
    'Król nadał Twojej strażnicy Punkty Akcji: 25.',
  )
  expect(await turns()).toBe(32)
  expect(await strikeHero(game, hero, [BAD, 4], owners, [10])).toContain(
    'straciłeś jedynie Punkty Akcji: 10.',
  )
  expect(await turns()).toBe(24)
  await game.db.update(outposts).set({ turns: 1 }).where(eq(outposts.playerId, hero.id))
  await strikeHero(game, hero, [BAD, 5], owners, [25])
  expect(await turns()).toBe(0)
})
