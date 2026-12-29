import { and, eq } from 'drizzle-orm'
import { learnSpell } from '../support/combat.ts'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

const MAGE = { class: 'mage', level: 20, magic: 90, mana: 100, energy: 100, exp: 0 } as const
const SWORD = {
  name: 'Miecz próbny',
  type: 'weapon',
  power: 20,
  minLevel: 10,
  durability: 30,
  maxDurability: 40,
} as const

async function backpack(game: Game, hero: Session) {
  const { items } = game.schema
  return game.db
    .select()
    .from(items)
    .where(and(eq(items.ownerId, hero.id), eq(items.place, 'backpack')))
    .orderBy(items.id)
}
/** Wybiera czar i przedmiot w księdze, a potem rzuca. */
async function cast(hero: Session, spell: string, item: string, message: string | RegExp) {
  const form = hero.section('Czary użytkowe')
  await form.getByLabel('Czar', { exact: true }).selectOption({ label: spell })
  await form.getByLabel('Przedmiot').selectOption({ label: item })
  await hero.act('Rzuć ten czar', message)
}

test('mag aktywuje, zmienia i wyłącza czary', async ({ game }) => {
  const mage = await game.play({ ...MAGE, level: 5 })
  for (const spell of [16, 12, 11, 24]) await learnSpell(game, mage, spell)
  await mage.goto('/ksiega-czarow')
  const active = mage.section('Obecnie używane czary')
  await expect(active).toContainText('Czar bojowy: brak')
  const spell = (section: string, name: string) =>
    mage.section(section).getByRole('listitem').filter({ hasText: name })
  await mage.act('Aktywuj czar', 'Czar Kamienny pocisk został aktywowany.', {
    within: spell('Czary bojowe', 'Kamienny pocisk'),
  })
  await expect(active).toContainText('Kamienny pocisk (+1 x Inteligencja obrażeń)')
  await mage.act('Aktywuj czar', 'Czar Ognisty pocisk został aktywowany.', {
    within: spell('Czary bojowe', 'Ognisty pocisk'),
  })
  await expect(active).not.toContainText('Kamienny pocisk')
  await mage.act('Aktywuj czar', 'Nie masz odpowiednio wysokiego poziomu!', {
    within: spell('Czary bojowe', 'Wodny pocisk'),
  })
  await mage.act('Aktywuj czar', 'został aktywowany.', { within: mage.section('Czary obronne') })
  await expect(mage.section('Czary obronne')).toContainText('Nie masz w księdze innych takich czarów.')
  // Czar obronny nie wyłącza bojowego.
  await expect(active).toContainText('Ognisty pocisk')
  await expect(active).toContainText('x Siła Woli obrony')
  await mage.act('Deaktywuj czar', 'Czar Ognisty pocisk został deaktywowany.', {
    within: active.getByRole('listitem').first(),
  })
  await expect(active).toContainText('Czar bojowy: brak')

  await mage.giveItem(SWORD, { place: 'equipped' })
  await mage.act('Aktywuj czar', 'Masz już założoną broń!', {
    within: spell('Czary bojowe', 'Ognisty pocisk'),
  })
  await mage.set({ class: 'warrior' })
  await mage.act('Aktywuj czar', 'Nie możesz używać czarów, ponieważ nie jesteś magiem!', {
    within: spell('Czary bojowe', 'Ognisty pocisk'),
  })
  await expect(mage.page.getByText('ponieważ nie jesteś magiem!').first()).toBeVisible()
  await mage.goto('/ksiega-czarow')
  await expect(spell('Czary bojowe', 'Ognisty pocisk')).toBeVisible()
  const { playerSpells } = game.schema
  await game.db.delete(playerSpells).where(eq(playerSpells.playerId, mage.id))
  await mage.act('Aktywuj czar', 'Nie posiadasz takiego czaru!', {
    within: spell('Czary bojowe', 'Ognisty pocisk'),
  })
})

test('utwardzenie, ulepszenie i umagicznienie przedmiotu', async ({ game }) => {
  const mage = await game.play(MAGE)
  for (const spell of [6, 7, 8]) await learnSpell(game, mage, spell)
  await mage.giveItem(SWORD, { amount: 2 })
  await mage.giveItem({ ...SWORD, name: 'Zbroja próbna', type: 'armor', agilityPenalty: 7 })
  await mage.giveItem({ ...SWORD, name: 'Łuk próbny', type: 'bow', speedBonus: 1 })
  await mage.goto('/ksiega-czarow')

  // 90 − 10 − 5 + 26 = 101. Premia: 90 / 5 = 18.
  await mage.roll(26)
  await cast(
    mage,
    'Utwardzenie przedmiotu (poziom 5)',
    'Miecz próbny (2 szt.)',
    'Zwiększyłeś wytrzymałość przedmiotu Miecz próbny o 18! Jest to teraz przedmiot magiczny! Zdobyłeś 125',
  )
  expect(await mage.row()).toMatchObject({ mana: 95, energy: 95, exp: 125, magic: 90.05 })
  await mage.roll(31)
  await cast(
    mage,
    'Ulepszenie przedmiotu (poziom 10)',
    'Miecz próbny (1 szt.)',
    'Zwiększyłeś siłę przedmiotu',
  )
  await mage.roll(41)
  await cast(
    mage,
    'Umagicznienie przedmiotu (poziom 20)',
    'Zbroja próbna (1 szt.)',
    'Zwiększyłeś ograniczenie zręczności',
  )
  await mage.roll(41)
  await cast(mage, 'Umagicznienie przedmiotu (poziom 20)', 'Łuk próbny (1 szt.)', 'premię do szybkości')
  expect(await backpack(game, mage)).toEqual([
    expect.objectContaining({
      name: 'Magiczny Miecz próbny',
      magic: true,
      durability: 48,
      maxDurability: 58,
    }),
    expect.objectContaining({ name: 'Magiczny Miecz próbny', magic: true, power: 30, durability: 30 }),
    // Czar pogłębia to, co jest: zbroja, która utrudniała ruchy, krępuje je jeszcze bardziej.
    expect.objectContaining({ name: 'Magiczna Zbroja próbna', agilityPenalty: 12 }),
    expect.objectContaining({ name: 'Magiczny Łuk próbny', speedBonus: 6 }),
  ])
  // Magicznych przedmiotów nie da się zaczarować drugi raz.
  await expect(mage.page.getByLabel('Przedmiot').getByRole('option')).toHaveCount(1)
})

test('nieudany czar niszczy przedmiot, a błogosławieństwo w zaklinaniu nie pomaga', async ({ game }) => {
  const mage = await game.play({ ...MAGE, blessing: 'magic', blessingValue: 10, gender: 'female' })
  await learnSpell(game, mage, 6)
  await mage.giveItem(SWORD, { amount: 2 })
  await mage.goto('/ksiega-czarow')
  // 90 − 10 − 5 + 24 = 99, a do sukcesu potrzeba więcej niż 100.
  await mage.roll(24)
  await cast(
    mage,
    'Utwardzenie przedmiotu (poziom 5)',
    'Miecz próbny (2 szt.)',
    'Próbowałaś umagicznić Miecz próbny',
  )
  expect(await backpack(game, mage)).toHaveLength(1)
  expect(await mage.row()).toMatchObject({ magic: 90.01, mana: 95, energy: 95, exp: 0, blessing: 'magic' })
})

test('odmowy przy zaklinaniu przedmiotów', async ({ game }) => {
  const mage = await game.play(MAGE)
  for (const spell of [6, 7, 8]) await learnSpell(game, mage, spell)
  await mage.goto('/ksiega-czarow')
  await expect(mage.page.getByLabel('Przedmiot').getByRole('option')).toHaveCount(1)
  await mage.giveItem(SWORD)
  await mage.giveItem({ ...SWORD, name: 'Strzały', type: 'arrows' })
  await mage.giveItem({ ...SWORD, name: 'Łuk', type: 'bow' })
  await mage.giveItem({ ...SWORD, name: 'Spodnie', type: 'legs', minLevel: 4 })
  await mage.giveItem({ ...SWORD, name: 'Różdżka', type: 'staff' })
  await mage.giveItem({ ...SWORD, name: 'Czarny miecz', magic: true })
  await mage.goto('/ksiega-czarow')
  await expect(mage.page.getByLabel('Przedmiot').getByRole('option')).toHaveCount(5)
  const harden = 'Utwardzenie przedmiotu (poziom 5)'
  const improve = 'Ulepszenie przedmiotu (poziom 10)'
  const enchant = 'Umagicznienie przedmiotu (poziom 20)'
  await cast(mage, harden, 'Strzały (1 szt.)', 'Nie można zwiększyć wytrzymałości strzał!')
  await cast(mage, improve, 'Łuk (1 szt.)', 'Nie można zwiększyć siły łuków!')
  // Zły rodzaj przedmiotu wychodzi na jaw dopiero, gdy czar się uda; nieudany niszczy przedmiot.
  await mage.roll(100)
  await cast(mage, enchant, 'Miecz próbny (1 szt.)', 'Nie możesz umagicznić tego przedmiotu!')
  // Zbyt prostym spodniom czar nic nie daje, ale i tak czyni je magicznymi.
  await mage.roll(100)
  await cast(mage, enchant, 'Spodnie (1 szt.)', 'przedmiotu Spodnie o 0!')
  await mage.set(MAGE)
  await mage.set({ energy: 1 })
  await cast(mage, harden, 'Miecz próbny (1 szt.)', 'Nie masz tyle energii!')
  await mage.set({ mana: 1 })
  await cast(mage, harden, 'Miecz próbny (1 szt.)', 'Nie masz tyle punktów magii!')
  await mage.set({ level: 4 })
  await cast(mage, harden, 'Miecz próbny (1 szt.)', 'Nie masz odpowiednio wysokiego poziomu!')
  await mage.set({ ...MAGE, class: 'warrior' })
  await cast(mage, harden, 'Miecz próbny (1 szt.)', 'Nie możesz używać czarów, ponieważ nie jesteś magiem!')
  expect(await backpack(game, mage)).toHaveLength(6)
  await mage.goto('/ksiega-czarow')
  await mage.act('Rzuć ten czar', /./)

  // Strona sprzed zaczarowania przedmiotu w innym oknie.
  await mage.set(MAGE)
  await mage.goto('/ksiega-czarow')
  await expect(mage.page.getByLabel('Przedmiot').getByRole('option')).toHaveCount(4)
  const { items } = game.schema
  await game.db.update(items).set({ magic: true }).where(eq(items.ownerId, mage.id))
  await cast(mage, harden, 'Miecz próbny (1 szt.)', 'Ten przedmiot jest już magiczny!')
})

test('magiczna wieża sprzedaje czary', async ({ game }) => {
  const mage = await game.play({ class: 'mage', gold: 600, level: 1 })
  await mage.goto('/ksiega-czarow')
  await mage.page.getByRole('link', { name: 'Magicznej wieży' }).click()
  await expect(mage.page.getByText('stojącą na samym środku miasta')).toBeVisible()
  const row = (name: string) => mage.page.getByRole('row', { name: new RegExp(name) })
  await expect(row('Kamienny pocisk')).toContainText('+1 x Int obrażeń')
  await expect(row('Utwardzenie przedmiotu')).toContainText('Zwiększa wytrzymałość przedmiotu')
  await mage.act('Kup', 'Zapłaciłeś 500 sztuk złota i kupiłeś za to nowy czar: Kamienny pocisk.', {
    within: row('Kamienny pocisk'),
  })
  await expect(row('Kamienny pocisk')).toContainText('masz')
  await mage.act('Kup', 'Nie stać cię!', { within: row('Pomoc') })
  await mage.act('Kup', 'Twój poziom jest za niski dla tej rzeczy!', { within: row('Ognisty pocisk') })
  expect((await mage.row()).gold).toBe(100)

  // Czar kupiony w drugim oknie.
  await mage.set({ gold: 1000 })
  await mage.goto('/magiczna-wieza')
  await expect(row('Pomoc').getByRole('button', { name: 'Kup' })).toBeVisible()
  await learnSpell(game, mage, 24)
  await mage.act('Kup', 'Masz już taki czar!', { within: row('Pomoc') })

  const smith = await game.play({ class: 'artisan', gold: 30_000, level: 5, location: 'ardulith' })
  await smith.goto('/magiczna-wieza')
  await expect(smith.page.getByText('wyróżniającą się spośród całego sadu')).toBeVisible()
  const ware = (name: string) => smith.page.getByRole('row', { name: new RegExp(name) })
  await smith.act('Kup', 'Tylko mag może używać tego typu czarów!', { within: ware('Kamienny pocisk') })
  await smith.act('Kup', 'nowy czar: Utwardzenie przedmiotu.', { within: ware('Utwardzenie przedmiotu') })
  expect((await smith.row()).gold).toBe(5000)
  await smith.set({ location: 'forest' })
  await smith.goto('/magiczna-wieza')
  await expect(smith.page.getByRole('alert')).toContainText('Nie znajdujesz się w mieście.')
})

test('magiczna wieża sprzedaje szaty i różdżki', async ({ game }) => {
  const mage = await game.play({ class: 'mage', gold: 1500, level: 5, gender: 'female' })
  await mage.goto('/magiczna-wieza')
  const row = (name: string) => mage.page.getByRole('row', { name: new RegExp(name) })
  await mage.page.getByRole('link', { name: 'Szaty' }).click()
  await expect(row('elfie szaty')).toContainText('+10% many')
  await mage.act('Kup', 'Zapłaciłaś 1 000 sztuk złota i kupiłaś za to nowy przedmiot: elfie szaty.', {
    within: row('elfie szaty'),
  })
  await mage.page.getByRole('link', { name: 'Różdżki' }).click()
  // Kość sześcienna razy 10/6 poziomu maga.
  await expect(row('elfia różdżka')).toContainText('8 - 50')
  await mage.act('Kup', 'Nie stać cię!', { within: row('elfia różdżka') })
  await mage.act('Kup', 'Twój poziom jest za niski dla tej rzeczy!', { within: row('różdżka arcymaga') })
  expect(await backpack(game, mage)).toEqual([
    expect.objectContaining({ name: 'elfie szaty', type: 'cape', power: 10, value: 750, amount: 1 }),
  ])
  await mage.set({ class: 'rogue', gold: 5000 })
  await mage.act('Kup', 'Tylko mag może używać tych przedmiotów!', { within: row('elfia różdżka') })
  expect((await mage.row()).gold).toBe(5000)
})
