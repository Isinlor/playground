import { desc, eq } from 'drizzle-orm'
import {
  changeFight,
  enterArena,
  HERO,
  learnSpell,
  SWORD,
  strike,
  summoned,
  worn,
} from '../support/combat.ts'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

/**
 * Gracz gotowy do pojedynków i jego słaba, ale bogata ofiara. Każdy test ma własny poziom postaci,
 * bo lista rywali pokazuje najwyżej 50 osób, a pierwszy poziom mają postacie ze wszystkich testów.
 */
const KNIGHT = { ...HERO, age: 3, exp: 0 } as const
const VICTIM = { age: 3, hp: 5, maxHp: 5, gold: 1000, class: 'artisan', endurance: 3 } as const
/** Cios pięścią kończący walkę: siła, premia, obrona, trafienie i trafiona część zbroi (żadna). */
const KNOCKOUT = [50, 1, 1, 1, 4]
/** Łup: doświadczenie, fragment mapy (20 = jest) i cecha, którą traci pokonany. */
const LOOT = [5, 20, 0]

test.beforeEach(({ game }) => game.setSetting('truceUntil', null))

const attackButton = (hero: Session, victim: { name: string }) =>
  hero.page.getByRole('row', { name: new RegExp(victim.name) }).getByRole('button', { name: 'Atakuj' })
async function lastLog(game: Game, player: { id: number }) {
  const { logEntries } = game.schema
  const [entry] = await game.db
    .select()
    .from(logEntries)
    .where(eq(logEntries.playerId, player.id))
    .orderBy(desc(logEntries.id))
    .limit(1)
  return entry!
}

test('zwycięstwo w pojedynku: łup, wpisy w dziennikach i szczegółowy zapis walki', async ({ game }) => {
  const hero = await game.play({ ...KNIGHT, level: 66, preferences: { logAttacks: true } })
  const victim = await game.play({ ...VICTIM, level: 66, mapPieces: 1, strength: 5 })
  await hero.goto('/arena/rywale')
  await hero.roll(...KNOCKOUT, ...LOOT)
  await hero.act(attackButton(hero, victim), `Zaatakowałeś ${victim.name} i zwyciężyłeś!`)
  const report = hero.section('Przebieg walki')
  await expect(report).toContainText(`${hero.name} atakuje ${victim.name}`)
  await expect(report).toContainText(/otrzymuje 2\s508 PD oraz 100 sztuk złota\./)
  await expect(report).toContainText('Zdobywasz fragment mapy skarbu!')
  expect(await hero.row()).toMatchObject({
    gold: 100,
    exp: 2508,
    energy: 42.4,
    wins: 1,
    mapPieces: 1,
    lastKilledName: victim.name,
  })
  expect(await victim.row()).toMatchObject({
    gold: 900,
    hp: 0,
    losses: 1,
    mapPieces: 0,
    strength: 4.34,
    lastKilledByName: hero.name,
  })

  expect((await lastLog(game, hero)).body).toContain('Zaatakowałeś i pokonałeś')
  const { body } = await lastLog(game, victim)
  expect(body).toContain('Zaatakowano cię i zostałeś pokonany')
  expect(body).toContain('(poziom atakującego: 66)')
  // Pokonany nie włączył w opcjach szczegółów obrony, więc zapisu nie dostaje.
  expect(body).not.toContain('Przebieg walki')

  await hero.goto('/historia-walk')
  await expect(hero.page.getByLabel('Bilans walk')).toContainText('Wygrane1')
  await hero.page.getByRole('link', { name: 'Przebieg walki' }).click()
  await expect(hero.section('Kolejne ciosy')).toContainText(`${hero.name} atakuje ${victim.name}`)
  await expect(hero.page.getByText(`Zwycięża ${hero.name}!`)).toBeVisible()
  const reportUrl = hero.page.url()

  // Cudzą historię może czytać każdy, ale zapisu ciosów już nie.
  await victim.goto(`/historia-walk/${hero.id}`)
  const table = victim.page.getByRole('table', { name: 'Walki' })
  await expect(table).toContainText(`${hero.name} zaatakował(a) ${victim.name} i wygrał(a).`)
  await expect(victim.page.getByRole('link', { name: 'Przebieg walki' })).toHaveCount(0)
  await victim.goto(reportUrl)
  await expect(victim.page.getByRole('alert')).toContainText('Nie masz takiego zapisu walki.')
  await victim.goto('/historia-walk')
  await expect(victim.page.getByLabel('Bilans walk')).toContainText('Przegrane1')
  await victim.goto('/historia-walk/999999999')
  await expect(victim.page.getByRole('alert')).toContainText('Nie ma takiego gracza.')
})

test('porażka atakującego i walka nierozstrzygnięta', async ({ game }) => {
  const weak = await game.play({ ...VICTIM, level: 67, energy: 50, speed: 1, gender: 'female' })
  const strong = await game.play({ ...KNIGHT, level: 67, preferences: { logDefences: true } })
  await weak.goto('/arena/rywale')
  await weak.roll(...KNOCKOUT, 5, 1, 0)
  await weak.act(attackButton(weak, strong), `Zaatakowałaś ${strong.name} i niestety przegrałaś.`)
  await expect(weak.section('Przebieg walki')).toContainText(`${strong.name} zabiera ci 100 sztuk złota.`)
  expect(await weak.row()).toMatchObject({ hp: 0, gold: 900, losses: 1, wins: 0 })
  expect(await strong.row()).toMatchObject({ gold: 100, wins: 1 })
  const { body } = await lastLog(game, strong)
  expect(body).toContain('Zostałeś zaatakowany i pokonałeś')
  await strong.goto('/historia-walk')
  await strong.page.getByRole('link', { name: 'Przebieg walki' }).click()
  await expect(strong.page.getByText(`Zwycięża ${strong.name}!`)).toBeVisible()
  await weak.act(attackButton(weak, strong), 'Nie możesz walczyć, ponieważ jesteś martwy!')

  // Dwóch niezwykle odpornych graczy nie zrobi sobie krzywdy.
  const wall = { age: 5, hp: 500, maxHp: 500, endurance: 5000, gold: 10 } as const
  const first = await game.play({ ...wall, level: 68, preferences: { logAttacks: true } })
  const second = await game.play({ ...wall, level: 68 })
  await first.goto('/arena/rywale')
  await first.act(attackButton(first, second), 'jednak walka pozostała nierozstrzygnięta.')
  expect(await first.row()).toMatchObject({ gold: 10, wins: 0, losses: 0, energy: 42.2 })
  expect((await lastLog(game, second)).body).toContain(
    'zaatakował cię, ale walka pozostała nierozstrzygnięta.',
  )
  await first.goto('/historia-walk')
  await expect(first.page.getByRole('table', { name: 'Walki' })).toContainText(
    'a walka nie została rozstrzygnięta.',
  )
  await first.page.getByRole('link', { name: 'Przebieg walki' }).click()
  await expect(first.page.getByText('Walka pozostała nierozstrzygnięta.')).toBeVisible()
})

test('lista rywali pokazuje wybrane poziomy i pomija chronionych', async ({ game }) => {
  const level = 61
  const hero = await game.play({ ...KNIGHT, level })
  const common = { ...VICTIM, level }
  const rival = await game.createPlayer(common)
  const stronger = await game.createPlayer({ ...common, level: level + 2 })
  const hidden = [
    await game.createPlayer({ ...common, immune: true }),
    await game.createPlayer({ ...common, hp: 0 }),
    await game.createPlayer({ ...common, age: 2 }),
    await game.createPlayer({ ...common, frozenDays: 1 }),
    await game.createPlayer({ ...common, location: 'ardulith' }),
    await game.createPlayer({ ...common, class: null }),
  ]
  await hero.goto('/arena/rywale')
  const table = hero.page.getByRole('table', { name: 'Rywale' })
  await expect(table.getByRole('link', { name: rival.name })).toBeVisible()
  await expect(table.getByRole('link', { name: stronger.name })).toHaveCount(0)
  await hero.page.getByLabel('Do poziomu').fill(String(level + 5))
  await hero.page.getByRole('button', { name: 'Pokaż' }).click()
  await expect(table.getByRole('link', { name: stronger.name })).toBeVisible()
  await expect(hero.page.getByRole('row', { name: new RegExp(stronger.name) })).toContainText('7,3')
  for (const { name } of hidden) await expect(table.getByText(name)).toHaveCount(0)
  await hero.page.getByLabel('Od poziomu').fill('70')
  await hero.page.getByLabel('Do poziomu').fill('71')
  await hero.page.getByRole('button', { name: 'Pokaż' }).click()
  await expect(hero.page.getByText('Nikogo takiego tu teraz nie ma.')).toBeVisible()
})

test('odmowy pojedynku', async ({ game }) => {
  test.slow()
  const level = 62
  const mine = {
    ...KNIGHT,
    level,
    location: 'altara',
    energy: 50,
    class: 'warrior',
    immune: false,
    mana: 6,
  } as const
  const theirs = {
    level,
    hp: 50,
    age: 5,
    immune: false,
    frozenDays: 0,
    location: 'altara',
    class: 'warrior',
  } as const
  const hero = await game.play(mine)
  const victim = await game.play(theirs)
  /** Stan zmienia się, gdy gracz ma już otwartą listę rywali. */
  async function refuse(change: () => Promise<unknown>, message: string) {
    await hero.set(mine)
    await victim.set(theirs)
    await hero.goto('/arena/rywale')
    await expect(attackButton(hero, victim)).toBeVisible()
    await change()
    await hero.act(attackButton(hero, victim), message)
  }
  await refuse(() => victim.set({ hp: 0 }), 'jest teraz bez życia.')
  await refuse(() => hero.set({ energy: 7 }), 'Nie masz wystarczająco dużo energii.')
  await refuse(() => hero.set({ age: 2 }), 'ponieważ jesteś młodym graczem.')
  await refuse(() => victim.set({ age: 2 }), 'Nie możesz atakować młodych graczy!')
  await refuse(() => victim.set({ class: null }), 'nie wybrał jeszcze profesji!')
  await refuse(() => victim.set({ level: level - 1 }), 'Nie możesz zaatakować gracza na niższym poziomie.')
  await refuse(() => hero.set({ immune: true }), 'Nie możesz walczyć, ponieważ masz immunitet!')
  await refuse(() => victim.set({ immune: true }), 'Nie możesz zaatakować gracza z immunitetem!')
  await refuse(() => victim.set({ location: 'jail' }), 'nie przebywa on w tym samym miejscu co ty!')
  await refuse(() => victim.set({ frozenDays: 2 }), 'jego konto jest zamrożone.')
  await refuse(() => hero.set({ location: 'forest' }), 'Nie znajdujesz się w mieście.')

  // Broń, która nie nadaje się do pojedynku.
  await hero.giveItem({ name: 'Łuk próbny', type: 'bow', power: 1, durability: 5 }, { place: 'equipped' })
  await refuse(async () => undefined, 'nie masz strzał w kołczanie!')
  await learnSpell(game, hero, 16, true)
  const { items, playerSpells, tribes, tribeMembers } = game.schema
  await hero.giveItem({ name: 'Strzały', type: 'arrows', power: 1, durability: 5 }, { place: 'equipped' })
  await refuse(() => hero.set({ class: 'mage' }), 'Nie możesz jednocześnie walczyć bronią i czarem.')
  await game.db.delete(items).where(eq(items.ownerId, hero.id))
  await refuse(() => hero.set({ class: 'mage', mana: 0 }), 'ponieważ nie masz punktów magii!')
  await game.db.delete(playerSpells).where(eq(playerSpells.playerId, hero.id))

  const [tribe] = await game.db
    .insert(tribes)
    .values({ name: `Klan ${hero.name}`, ownerId: hero.id })
    .returning()
  await game.db.insert(tribeMembers).values([
    { playerId: hero.id, tribeId: tribe!.id, active: true },
    { playerId: victim.id, tribeId: tribe!.id, active: true },
  ])
  await refuse(async () => undefined, 'Nie atakuj członków swojego klanu!')
  await game.db.delete(tribes).where(eq(tribes.id, tribe!.id))
  expect((await hero.row()).energy).toBe(50)
})

test('walczącego z potworem można zaatakować dopiero, gdy porzuci walkę', async ({ game }) => {
  const hero = await game.play({ ...KNIGHT, level: 63 })
  const busy = await game.play({
    ...VICTIM,
    level: 63,
    energy: 50,
    hp: 5,
    maxHp: 5,
    speed: 500,
  })
  await busy.roll(...summoned(20, 2))
  await enterArena(busy, 1)
  await hero.goto('/arena/rywale')
  await hero.act(attackButton(hero, busy), 'ponieważ właśnie walczy z potworem.')
  await changeFight(game, busy, { activeAt: new Date(Date.now() - 16 * 60_000).toISOString() })
  await busy.set({ speed: 1 })
  await hero.roll(...KNOCKOUT, 5, 1, 0)
  await hero.act(attackButton(hero, busy), 'i zwyciężyłeś!')
  await busy.goto('/walka')
  await busy.act('Normalny atak', 'Giniesz w walce…')
})

test('dwóch graczy atakuje się w tej samej chwili', async ({ game }) => {
  const wall = { age: 5, level: 64, hp: 500, maxHp: 500, endurance: 5000 } as const
  const one = await game.play(wall)
  const two = await game.play(wall)
  await one.goto('/arena/rywale')
  await two.goto('/arena/rywale')
  await expect(attackButton(one, two)).toBeVisible()
  await expect(attackButton(two, one)).toBeVisible()
  await Promise.all([
    one.act(attackButton(one, two), 'nierozstrzygnięta'),
    two.act(attackButton(two, one), 'nierozstrzygnięta'),
  ])
  const { fightLogs } = game.schema
  const logs = await game.db.select().from(fightLogs).where(eq(fightLogs.ownerId, one.id))
  expect(logs.map(({ attackerId }) => attackerId).sort()).toEqual([one.id, two.id].sort())
})

test('po resecie obowiązuje rozejm, a stare zapisy walk blakną', async ({ game }) => {
  const hero = await game.play({ ...KNIGHT, level: 65 })
  const victim = await game.createPlayer({ ...VICTIM, level: 65 })
  const { fightLogs } = game.schema
  const entry = { ownerId: hero.id, attackerId: hero.id, defenderId: victim.id, winner: 'attacker' } as const
  const [old, fresh] = await game.db
    .insert(fightLogs)
    .values([
      { ...entry, report: ['Dawny cios'], createdAt: new Date(Date.now() - 15 * 24 * 3600_000) },
      { ...entry, report: ['Świeży cios'] },
    ])
    .returning()
  await hero.goto(`/historia-walk/raport/${old!.id}`)
  await expect(hero.page.getByText('Dawny cios')).toBeVisible()
  await game.reset('main')
  await hero.goto(`/historia-walk/raport/${old!.id}`)
  await expect(hero.page.getByRole('alert')).toContainText('Zapis tej walki już wyblakł.')
  await hero.goto(`/historia-walk/raport/${fresh!.id}`)
  await expect(hero.page.getByText('Świeży cios')).toBeVisible()

  await hero.goto('/arena/rywale')
  await hero.act(attackButton(hero, victim), /Minęło zbyt mało czasu.*Możesz zaatakować po \d+:\d\d/)
  await game.setSetting('truceUntil', new Date(Date.now() - 1000).toISOString())
  await hero.roll(...KNOCKOUT, 5, 1, 0)
  await hero.act(attackButton(hero, victim), 'i zwyciężyłeś!')
})

test('zdarzenia świata wpływają na broń, czary i wojowników', async ({ game }) => {
  const { worldEvents } = game.schema
  type Event = typeof worldEvents.$inferInsert
  const happen = async (event: Pick<Event, 'name' | 'location'>) => {
    await game.db.delete(worldEvents)
    await game.db.insert(worldEvents).values({ good: true, mainResets: 3, ...event })
  }
  const soldier = await game.play({ ...HERO, hp: 500, maxHp: 500 })
  await soldier.giveItem(SWORD, { place: 'equipped' })
  await soldier.goto('/arena/potwory/1')
  await happen({ name: 'rusty_weapons', location: 'altara' })
  await soldier.roll(...summoned(20, 2), ...strike())
  await soldier.act('Walcz', 'zwyciężyłeś')
  await expect(soldier.section('Przebieg walki')).toContainText('Twoja broń traci 2 wytrzymałości.')
  await happen({ name: 'rusty_weapons', location: 'ardulith' })
  await soldier.roll(...summoned(20, 2), ...strike())
  await soldier.act('Walcz', 'zwyciężyłeś')
  expect((await worn(game, soldier, 'weapon'))[0]).toMatchObject({ durability: 37 })

  // Bez bitewnego szału żołnierz bez wprawy nie zadaje ciosów krytycznych: tu rzut 1,0% na 1,59%.
  await happen({ name: 'blood_frenzy', location: null })
  await soldier.set({ attack: 0 })
  await soldier.roll(...summoned(20, 2), 10, 100)
  await soldier.act('Walcz', 'zwyciężyłeś')
  await expect(soldier.section('Przebieg walki')).toContainText('jednym potężnym ciosem i zabija!')

  const mage = await game.play({ ...HERO, hp: 500, maxHp: 500, class: 'mage', level: 5, mana: 10 })
  await learnSpell(game, mage, 12, true)
  await mage.goto('/arena/potwory/1')
  await happen({ name: 'magic_breakthrough', location: null })
  await mage.roll(...summoned(20, 2), 10, 100)
  await mage.act('Walcz', 'zwyciężyłeś')
  await expect(mage.section('Przebieg walki')).toContainText('jednym potężnym zaklęciem i zabija!')
  // Czar 5. poziomu nie udaje się w 5% rzutów, a w polu antymagicznym w 10%.
  await happen({ name: 'antimagic_field', location: 'altara' })
  await mage.set({ mana: 10, magic: 0 })
  await mage.roll(...summoned(20, 2), 1000, 7)
  await mage.act('Walcz', 'zwyciężyłeś')
  await expect(mage.section('Przebieg walki')).toContainText(
    'nie udaje się opanować mocy. Traci przez to 5 punktów magii.',
  )
  await game.db.delete(worldEvents)
})
