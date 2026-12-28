import { eq } from 'drizzle-orm'
import { coresOf, giveCore } from '../support/cores.ts'
import { expect, type Session, test } from '../support/fixtures.ts'
import { buildOutpost, outpostOf, updateOutpost } from '../support/outposts.ts'
import { foundClan, journalOf } from '../support/tribes.ts'

const alert = (session: Session) => session.page.getByRole('main').getByRole('alert')

test('wykupienie strażnicy', async ({ game }) => {
  const hero = await game.play({ gold: 499, class: 'barbarian' })
  await hero.goto('/straznica')
  await expect(hero.page.getByText('Nie masz dostępu do strażnicy!')).toBeVisible()
  await hero.act('Kupuję', 'Nie stać cię, potrzebujesz 500 sztuk złota!')
  await hero.set({ gold: 600 })
  await hero.act('Kupuję', 'wykupiłeś kawałek ziemi')
  await expect(hero.section('Dziedziniec')).toBeVisible()
  expect((await hero.row()).gold).toBe(100)
  expect(await outpostOf(game, hero.id)).toMatchObject({
    size: 1,
    gold: 500,
    turns: 3,
    attackBonus: 5,
    defenceBonus: 0,
  })
})

test('każda klasa dostaje inną premię, a drugiej strażnicy nie można kupić', async ({ game }) => {
  const bonuses = {
    warrior: { attackBonus: 3, defenceBonus: 2 },
    mage: { upkeepBonus: 5 },
    rogue: { lossesBonus: 5 },
    artisan: { taxBonus: 5 },
  } as const
  for (const [name, bonus] of Object.entries(bonuses)) {
    const hero = await game.play({ gold: 5000, class: name as keyof typeof bonuses })
    await hero.goto('/straznica')
    const second = await game.enter(hero.player)
    await second.goto('/straznica')
    await expect(second.page.getByRole('button', { name: 'Kupuję' })).toBeVisible()
    await hero.act('Kupuję', 'wykupiłeś kawałek ziemi')
    expect(await outpostOf(game, hero.id)).toMatchObject(bonus)
    await second.act('Kupuję', 'Posiadasz już strażnicę!')
  }
})

test('kto może wejść do strażnicy', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/straznica/skarbiec')
  await expect(alert(hero)).toContainText('Nie masz dostępu do strażnicy!')
  await buildOutpost(game, hero.id)
  await hero.set({ location: 'forest' })
  await hero.goto('/straznica')
  await expect(alert(hero)).toContainText('Nie możesz tego zrobić w tym miejscu.')
  // Martwy dowódca widzi kwaterę główną, ale niczego nie zmieni.
  await hero.set({ location: 'altara', hp: 0 })
  await hero.goto('/straznica/kwatera-glowna')
  await expect(hero.section('Premie dowódcy')).toBeVisible()
  for (const path of ['poborca', 'skarbiec', 'komnata-zbrojen', 'sztab', 'legowiska', 'kwatery']) {
    await hero.goto(`/straznica/${path}`)
    await expect(alert(hero)).toContainText('jesteś martwy!')
  }
})

test('kwatera główna i premie dowódcy', async ({ game }) => {
  const hero = await game.play({ leadership: 4.7 })
  await buildOutpost(game, hero.id, {
    size: 12,
    warriors: 100,
    archers: 40,
    catapults: 10,
    barricades: 20,
    morale: 60,
    attackBonus: 5,
    upkeepBonus: 0,
  })
  await hero.goto('/straznica/kwatera-glowna')
  const stats = hero.section('Informacje o strażnicy')
  await expect(stats).toContainText('100 (wolne: 100)')
  await expect(stats).toContainText('20 (wolne: 90)')
  await expect(stats).toContainText('Bojowe')
  await expect(stats).toContainText(
    `${100 * 9 + 40 * 9 + 10 * 3 + 20} sztuk złota`.replace(/(\d)(\d{3})/, '$1 $2'),
  )
  const by = hero.page.getByLabel('O ile', { exact: true })
  await by.fill('5')
  await hero.act('Dodaj premię', 'Twoja umiejętność dowodzenia nie pozwala na tak dużą premię.')
  await by.fill('3')
  await hero.page.getByLabel('Premia', { exact: true }).selectOption({ label: 'Obrona' })
  await hero.act('Dodaj premię', 'Premia dodana.')
  expect(await outpostOf(game, hero.id)).toMatchObject({ attackBonus: 5, defenceBonus: 3 })
  await expect(hero.section('Premie dowódcy')).toContainText('+3%')

  await updateOutpost(game, hero.id, { attackBonus: 0, defenceBonus: 0, taxBonus: 49 })
  await hero.set({ leadership: 80 })
  await hero.page.reload()
  await hero.page.getByLabel('Premia', { exact: true }).selectOption({ label: 'Wpływy z danin' })
  await by.fill('10')
  await hero.act('Dodaj premię', 'Premia dodana.')
  expect(await outpostOf(game, hero.id)).toMatchObject({ taxBonus: 50 })
  await by.fill('1')
  await hero.act('Dodaj premię', 'Osiągnąłeś już maksymalny poziom tej premii.')
  await hero.set({ leadership: 0.01 })
  await hero.page.reload()
  await expect(hero.page.getByText('Nie możesz teraz podnieść żadnej premii.')).toBeVisible()
})

test('daniny z wiosek', async ({ game }) => {
  const hero = await game.play({ leadership: 1 })
  await buildOutpost(game, hero.id, { gold: 0, turns: 3.5, taxBonus: 10, size: 1 })
  await hero.goto('/straznica/poborca')
  const times = hero.page.getByLabel('Ile razy do wiosek', { exact: true })
  await times.fill('1')
  await hero.act('Wyślij żołnierzy', 'Nie masz żołnierzy, aby zbierali podatki!')
  await updateOutpost(game, hero.id, { warriors: 8, archers: 7 })
  await hero.roll(2, 1)
  await times.fill('2')
  await hero.act('Wyślij żołnierzy', '(razy: 2) i zebrali w ten sposób 50 sztuk złota')
  // (2 + 1) sztuki × 15 żołnierzy × 110%, zaokrąglone w górę.
  expect(await outpostOf(game, hero.id)).toMatchObject({ gold: 50, turns: 1.5 })
  expect((await hero.row()).leadership).toBeCloseTo(1.02, 3)
  // Więcej wypraw niż Punktów Akcji: ostatni, niepełny punkt też wysyła żołnierzy.
  await hero.roll(1, 2)
  await times.fill('9')
  await hero.act('Wyślij żołnierzy', '(razy: 1,5) i zebrali w ten sposób 50 sztuk złota')
  expect(await outpostOf(game, hero.id)).toMatchObject({ gold: 100, turns: 0 })
  await times.fill('1')
  await hero.act('Wyślij żołnierzy', 'Poczekaj do następnego resetu.')
})

test('skarbiec strażnicy', async ({ game }) => {
  const hero = await game.play({ gold: 300 })
  await buildOutpost(game, hero.id, { gold: 100 })
  await hero.goto('/straznica/skarbiec')
  const deposit = hero.page.getByLabel('Sztuk złota do strażnicy', { exact: true })
  const withdraw = hero.page.getByLabel('Sztuk złota ze strażnicy', { exact: true })
  // Kto wpisze za dużo, wpłaca albo wypłaca wszystko.
  await deposit.fill('301')
  await hero.act('Dodaj', 'Dodałeś 300 sztuk złota do strażnicy.')
  await deposit.fill('1')
  await hero.act('Dodaj', 'Nie masz tyle sztuk złota!')
  await withdraw.fill('1')
  await hero.act('Zabierz', 'Zamieniłeś 1 sztuk złota ze strażnicy na 0 sztuk złota do ręki.')
  await withdraw.fill('100')
  await hero.act('Zabierz', 'Zamieniłeś 100 sztuk złota ze strażnicy na 50 sztuk złota do ręki.')
  expect((await hero.row()).gold).toBe(50)
  expect(await outpostOf(game, hero.id)).toMatchObject({ gold: 299 })
  await withdraw.fill('999')
  await hero.act('Zabierz', 'Zamieniłeś 299 sztuk złota ze strażnicy na 149 sztuk złota do ręki.')
  await withdraw.fill('1')
  await hero.act('Zabierz', 'Nie masz tyle sztuk złota!')
})

test('rozbudowa strażnicy', async ({ game }) => {
  const hero = await game.play({
    resources: { mithril: 70, pine: 100, meteor: 100, crystal: 100, adamantium: 4 },
  })
  await buildOutpost(game, hero.id, { size: 19, gold: 0 })
  await hero.goto('/straznica/komnata-zbrojen')
  const size = hero.section('Rozmiar')
  await size.getByLabel('O ile poziomów', { exact: true }).fill('2')
  // 125 × 2 × (2 × 19 + 2 + 3) złota, 20 mithrilu i 19 + 20 bali sosny.
  await expect(size).toContainText('10 750')
  await hero.act('Rozbuduj', 'Nie stać cię na to. Potrzebujesz: 10 750 sztuk złota')
  await updateOutpost(game, hero.id, { gold: 11_000 })
  await hero.act('Rozbuduj', 'Powiększyłeś swą strażnicę do rozmiaru 21 (+2).')
  expect(await outpostOf(game, hero.id)).toMatchObject({ size: 21, gold: 250 })
  expect(await hero.resources()).toMatchObject({ mithril: 50, pine: 61 })

  const lairs = hero.section('Legowiska Bestii')
  await lairs.getByLabel('Ile legowisk', { exact: true }).fill('1')
  await hero.act('Kup legowiska', 'Zwiększyłeś ilość legowisk do 1 (+1).')
  expect(await outpostOf(game, hero.id)).toMatchObject({ lairs: 1, gold: 150 })
  expect(await hero.resources()).toMatchObject({ meteor: 99, crystal: 95 })
  const barracks = hero.section('Kwatery Weteranów')
  await barracks.getByLabel('Ile kwater', { exact: true }).fill('5')
  await hero.act('Kup kwatery', 'Nie stać cię na to.')
  await hero.give('adamantium', 1)
  await barracks.getByLabel('Ile kwater', { exact: true }).fill('5')
  await hero.act('Kup kwatery', 'Zwiększyłeś ilość kwater do 1 (+1).')
  await barracks.getByLabel('Ile kwater', { exact: true }).fill('1')
  await hero.act('Kup kwatery', 'Posiadasz maksymalną ilość Kwater Weteranów i Legowisk Bestii.')
})

test('zaciąg do strażnicy', async ({ game }) => {
  const hero = await game.play()
  await buildOutpost(game, hero.id, { size: 1, gold: 20 })
  await hero.goto('/straznica/komnata-zbrojen')
  const field = (unit: string) => hero.page.getByLabel(`Ile ${unit}`, { exact: true })
  await field('piechurów').fill('10')
  await hero.act('Kup wojska', 'Brakuje złota w skarbcu strażnicy lub miejsca na takie wojska.')
  await updateOutpost(game, hero.id, { gold: 700 })
  await field('łuczników').fill('15')
  await field('barykad').fill('4')
  await field('katapult').fill('30')
  // Miejsca starcza na 20 żołnierzy, a złota na 4 barykady i 1 katapultę.
  await hero.act('Kup wojska', 'wydając 675 złota na: 10 piechurów, 10 łuczników, 4 barykad, 1 katapult.')
  expect(await outpostOf(game, hero.id)).toMatchObject({
    warriors: 10,
    archers: 10,
    barricades: 4,
    catapults: 1,
    gold: 25,
  })
  await expect(field('piechurów')).toHaveValue('')
})

test('wywiad: filtry i przejście do ataku', async ({ game }) => {
  const clan = await foundClan(game)
  const { leader: hero } = clan
  const friend = await clan.enlist()
  const enemy = await foundClan(game)
  const tired = await game.createPlayer()
  // Rozmiary wyliczone z numeru gracza nie zderzą się ze strażnicami z innych testów.
  const size = 10_000 + 10 * hero.id
  await buildOutpost(game, hero.id, { size: size + 1 })
  await buildOutpost(game, friend.id, { size: size + 2 })
  await buildOutpost(game, enemy.leader.id, { size: size + 3 })
  await buildOutpost(game, tired.id, { size: size + 4, attacks: 3 })
  await hero.goto('/straznica/wywiad')
  const rows = hero.page.getByRole('table', { name: 'Strażnice' }).getByRole('row')
  const search = () => hero.page.getByRole('button', { name: 'Szukaj' }).click()
  await hero.page.getByLabel('Rozmiar od', { exact: true }).fill(String(size))
  await hero.page.getByLabel('Rozmiar do', { exact: true }).fill(String(size + 9))
  await search()
  await expect(rows).toHaveCount(4)
  await expect(rows.filter({ hasText: friend.name }).getByRole('link', { name: 'Atakuj' })).toHaveCount(0)
  await expect(rows.filter({ hasText: tired.name }).getByRole('link', { name: 'Atakuj' })).toHaveCount(0)
  await hero.page.getByLabel('Pomiń strażnice członków mojego klanu').check()
  await search()
  await expect(rows).toHaveCount(3)
  await hero.page.getByLabel('Ogranicz wyniki do takich').check()
  await search()
  await expect(rows).toHaveCount(2)
  await hero.page.getByLabel('Pomiń strażnice członków mojego klanu').uncheck()
  await hero.page.getByLabel('Nazwa klanu').fill(enemy.name.slice(2).toLowerCase())
  await search()
  await expect(rows).toHaveCount(2)
  await expect(rows.nth(1)).toContainText(enemy.name)
  await hero.pickPlayer('Właściciel', tired)
  await search()
  await expect(hero.page.getByText('Brak pasujących strażnic')).toBeVisible()
  await hero.page.getByLabel('Nazwa klanu').fill('')
  await hero.page.getByLabel('Ogranicz wyniki do takich').uncheck()
  await search()
  await expect(rows.nth(1)).toContainText(tired.name)

  await hero.pickPlayer('Właściciel', enemy.leader)
  await search()
  await rows.nth(1).getByRole('link', { name: 'Atakuj' }).click()
  await expect(hero.page).toHaveURL(`/straznica/sztab?cel=${enemy.leader.id}`)
  await expect(hero.page.getByLabel('Właściciel strażnicy')).toHaveValue(String(enemy.leader.id))
})

test('atak na strażnicę: zwycięstwo', async ({ game }) => {
  const hero = await game.play({ leadership: 1 })
  const enemy = await game.createPlayer({ leadership: 1 })
  await buildOutpost(game, hero.id, { warriors: 100, gold: 0, size: 10 })
  await buildOutpost(game, enemy.id, { archers: 10, gold: 1000, size: 10 })
  await hero.goto('/straznica/sztab')
  await hero.pickPlayer('Właściciel strażnicy', enemy)
  // Równa dyspozycja obu stron, straty 1% (+1,5) i 10% (+5 za przegraną).
  await hero.roll(0, 0, 1, 10)
  await hero.act('Atakuj', 'Zaatakowałeś strażnicę gracza')
  await expect(hero.flash).toContainText('Wygrane starcia: 1.')
  const report = hero.section('Raport z bitwy')
  await expect(report).toContainText('300 ataku kontra 30 obrony. Wynik potyczki: Wygrałeś!')
  await expect(report).toContainText('Zdobyte złoto: 220.')
  expect(await outpostOf(game, hero.id)).toMatchObject({
    warriors: 97,
    gold: 220,
    turns: 2,
    fatigue: 10,
    morale: 0.5,
  })
  expect(await outpostOf(game, enemy.id)).toMatchObject({ archers: 8, gold: 900, attacks: 1, morale: -0.3 })
  expect((await hero.row()).leadership).toBeGreaterThan(1)
  const journal = await journalOf(game, enemy.id, 'fight')
  expect(journal).toContain('Twoja strażnica została zaatakowana przez wojska gracza')
  expect(journal).toContain('Stracone złoto: 100.')
})

test('atak na strażnicę: porażka, zmęczenie i limit ataków', async ({ game }) => {
  const hero = await game.play()
  const enemy = await game.createPlayer()
  await buildOutpost(game, hero.id, { warriors: 10, gold: 500, size: 10, fatigue: 85 })
  await buildOutpost(game, enemy.id, { archers: 200, barricades: 100, gold: 0, size: 10, attacks: 0 })
  await hero.goto('/straznica/sztab')
  await hero.pickPlayer('Właściciel strażnicy', enemy)
  await hero.page.getByLabel('Ilość ataków').selectOption('3')
  await hero.act('Atakuj', 'Wygrane starcia: 0.')
  const report = hero.section('Raport z bitwy')
  await expect(report).toContainText('Przegrałeś!')
  await expect(report).toContainText('Twoja armia jest zbyt zmęczona, aby mogła atakować dalej!')
  await expect(report).toContainText('Stracone złoto')
  expect(await outpostOf(game, hero.id)).toMatchObject({ fatigue: 105, turns: 1 })
  expect(await outpostOf(game, enemy.id)).toMatchObject({ attacks: 2 })
  await hero.act('Atakuj', 'Twoja armia jest zbyt zmęczona, by atakować!')

  await updateOutpost(game, hero.id, { fatigue: 0, turns: 5 })
  await hero.act('Atakuj', 'Wygrane starcia: 0.')
  await expect(report).toContainText('Musisz poczekać do kolejnego resetu.')
  expect(await outpostOf(game, enemy.id)).toMatchObject({ attacks: 3 })
  await hero.act('Atakuj', 'Jedna strażnica może być zaatakowana tylko 3 razy na reset!')
})

test('kogo nie można zaatakować', async ({ game }) => {
  const clan = await foundClan(game)
  const { leader: hero } = clan
  const friend = await clan.enlist()
  const homeless = await game.createPlayer()
  const small = await game.createPlayer()
  await buildOutpost(game, hero.id, { size: 11, turns: 0.5 })
  await buildOutpost(game, friend.id, { size: 11 })
  await buildOutpost(game, small.id, { size: 5 })
  await hero.goto('/straznica/sztab')
  await hero.act('Atakuj', 'To pole nie może być puste')
  await hero.pickPlayer('Właściciel strażnicy', friend)
  await hero.act('Atakuj', 'Nie masz wystarczającej ilości Punktów Akcji.')
  await updateOutpost(game, hero.id, { turns: 3 })
  await hero.act('Atakuj', 'Nie możesz atakować strażnicy sojusznika!')
  await hero.pickPlayer('Właściciel strażnicy', homeless)
  await hero.act('Atakuj', 'Ten gracz nie posiada strażnicy.')
  await hero.pickPlayer('Właściciel strażnicy', small)
  await hero.act('Atakuj', 'jest zdecydowanie mniejsza od twojej!')
  await hero.page.getByLabel('Właściciel strażnicy').fill(String(hero.id))
  await hero.act('Atakuj', 'Nie możesz zaatakować własnej strażnicy.')
  await hero.page.getByLabel('Właściciel strażnicy').fill('999999')
  await hero.act('Atakuj', 'Nie ma takiego gracza!')
})

test('bestie i weterani giną w bitwie', async ({ game }) => {
  const hero = await game.play()
  const enemy = await game.createPlayer()
  await buildOutpost(game, hero.id, { size: 20, warriors: 10, lairs: 1, barracks: 1 })
  await buildOutpost(game, enemy.id, { size: 20, archers: 10, lairs: 1, barracks: 1 })
  const { cores, outpostBeasts, outpostVeterans } = game.schema
  const beast = { attack: 5, defence: 5, morale: 3, name: 'Wilk Burek' }
  const mine = await giveCore(game, hero, { status: 'outpost' })
  const theirs = await giveCore(game, enemy, { status: 'outpost' })
  await game.db.insert(outpostBeasts).values([
    { playerId: hero.id, coreId: mine.id, ...beast },
    { playerId: enemy.id, coreId: theirs.id, ...beast, name: 'Wilk Azor' },
  ])
  await game.db.insert(outpostVeterans).values([
    { playerId: hero.id, name: 'Stary Zbyszko' },
    { playerId: enemy.id, name: 'Bohun' },
  ])
  await hero.goto('/straznica/sztab')
  await hero.pickPlayer('Właściciel strażnicy', enemy)
  // Ginie bestia atakującego i weteran obrońcy.
  await hero.roll(0, 0, 3, 3, 1, 2, 1000, 1)
  await hero.act('Atakuj', 'Zaatakowałeś strażnicę')
  const report = hero.section('Raport z bitwy')
  await expect(report).toContainText('bestie: Wilk Burek')
  await expect(report).toContainText('weterani: Bohun')
  expect(await game.db.select().from(cores).where(eq(cores.id, mine.id))).toHaveLength(0)
  expect(await game.db.select().from(cores).where(eq(cores.id, theirs.id))).toHaveLength(1)
  expect(
    await game.db.select().from(outpostVeterans).where(eq(outpostVeterans.playerId, enemy.id)),
  ).toHaveLength(0)
  expect(
    await game.db.select().from(outpostVeterans).where(eq(outpostVeterans.playerId, hero.id)),
  ).toHaveLength(1)
})

test('legowiska: chowańce w służbie strażnicy', async ({ game }) => {
  const hero = await game.play()
  await buildOutpost(game, hero.id, { size: 20, gold: 799 })
  await giveCore(game, hero, { name: 'Burek', attack: 40, defence: 20, speed: 30 })
  await giveCore(game, hero, { name: 'Azor', status: 'market', price: 100 })
  await hero.goto('/straznica/legowiska')
  await expect(hero.page.getByText('Nie posiadasz żadnych Bestii w strażnicy.')).toBeVisible()
  const glade = hero.page.getByRole('table', { name: 'Chowańce na polanie' })
  const add = (name: string, message: string) =>
    hero.act('Dodaj', message, { within: glade.getByRole('row').filter({ hasText: name }) })
  await expect(glade.getByRole('row').filter({ hasText: 'Burek' })).toContainText(/13\s*8\s*24\s*800/)
  await add('Burek', 'Nie masz legowisk na kolejne bestie!')
  await updateOutpost(game, hero.id, { lairs: 2 })
  await add('Azor', 'Ten chowaniec jest wystawiony na sprzedaż.')
  await add('Burek', 'Nie masz dość pieniędzy!')
  await updateOutpost(game, hero.id, { gold: 1000 })
  await add('Burek', 'Dodałeś bestię: Burek (Wilk) o sile 13 i obronie 8.')
  await expect(glade.getByRole('row')).toHaveCount(2)
  expect(await outpostOf(game, hero.id)).toMatchObject({ gold: 200 })
  const beasts = hero.page.getByRole('table', { name: 'Bestie w strażnicy' })
  await hero.goto('/straznica/kwatera-glowna')
  await expect(hero.section('Informacje o strażnicy')).toContainText('łączna siła: 13, obrona: 8')

  await hero.goto('/straznica/legowiska')
  await hero.act('Wyrzuć', 'wraca ze strażnicy na polanę.', { within: beasts, confirm: true })
  expect((await coresOf(game, hero)).map((core) => core.status)).toEqual(['idle', 'market'])
  await expect(glade.getByRole('row')).toHaveCount(3)
})

test('kwatery: werbunek i ekwipunek weteranów', async ({ game }) => {
  const hero = await game.play()
  await buildOutpost(game, hero.id, { size: 20, gold: 999, barracks: 0 })
  const gear = { durability: 10, maxDurability: 10 }
  await hero.giveItem({ ...gear, name: 'Miecz stalowy', type: 'weapon', power: 21 }, { amount: 2 })
  await hero.giveItem({ ...gear, name: 'Krótki łuk', type: 'bow', power: 0, speedBonus: 9 })
  await hero.giveItem({ ...gear, name: 'Kolczuga', type: 'armor', power: 30 })
  await hero.giveItem({ ...gear, name: 'Obrączka', type: 'ring', power: 4 })
  await hero.goto('/straznica/kwatery')
  const recruit = hero.section('Nowy weteran')
  const pick = async (label: string, option: RegExp | string, form = recruit) => {
    const select = form.getByLabel(label, { exact: true })
    const value = await select.locator('option').filter({ hasText: option }).getAttribute('value')
    await select.selectOption(value)
  }
  await hero.act('Zwerbuj', 'Nie masz dość pieniędzy!')
  await updateOutpost(game, hero.id, { gold: 2500 })
  await hero.act('Zwerbuj', 'Nie posiadasz wolnych Kwater Weteranów.')
  await updateOutpost(game, hero.id, { barracks: 1 })
  await recruit.getByLabel('Imię').fill('')
  await hero.act('Zwerbuj', 'Imię weterana: to pole nie może być puste')
  await recruit.getByLabel('Imię').fill('Zagłoba')
  await pick('Broń', 'Miecz stalowy')
  await pick('Łuk', 'Krótki łuk')
  await pick('Pierwszy pierścień', 'Obrączka')
  await pick('Drugi pierścień', 'Obrączka')
  await hero.act('Zwerbuj', 'Nie masz takiego przedmiotu.')
  expect(
    await game.db.$count(game.schema.outpostVeterans, eq(game.schema.outpostVeterans.playerId, hero.id)),
  ).toBe(0)
  await pick('Drugi pierścień', 'Brak')
  await hero.act('Zwerbuj', 'Dodałeś do strażnicy weterana za 1000 sztuk złota.')
  const row = hero.page.getByRole('table', { name: 'Lista weteranów' }).getByRole('row').nth(1)
  // Połowa siły miecza (11), połowa szybkości łuku (5) i pierścień (2), który liczy się podwójnie.
  await expect(row).toContainText(/Zagłoba\s*18\s*2/)
  await expect(row).toContainText('broń: Miecz stalowy (+11)')
  const { items } = game.schema
  const backpack = await game.db.select().from(items).where(eq(items.ownerId, hero.id))
  expect(backpack.map((item) => `${item.name} ${item.amount}`).sort()).toEqual([
    'Kolczuga 1',
    'Miecz stalowy 1',
  ])

  await row.getByRole('button', { name: 'Edytuj' }).click()
  const edit = hero.section('Ekwipunek: Zagłoba')
  await edit.getByRole('button', { name: 'Anuluj' }).click()
  await row.getByRole('button', { name: 'Edytuj' }).click()
  await edit.getByLabel('Imię').fill('Onufry')
  await pick('Zbroja', 'Kolczuga', edit)
  await pick('Łuk', 'Usuń', edit)
  await hero.act('Zapisz zmiany', 'Zmodyfikowałeś ekwipunek weterana.')
  await expect(row).toContainText(/Onufry\s*13\s*17/)
  await expect(row).not.toContainText('Krótki łuk')
  // Zdjęty łuk przepadł.
  expect(await game.db.$count(items, eq(items.ownerId, hero.id))).toBe(1)

  await row.getByRole('button', { name: 'Edytuj' }).click()
  await expect(hero.section('Ekwipunek: Onufry')).toBeVisible()
  await game.db.delete(game.schema.outpostVeterans).where(eq(game.schema.outpostVeterans.playerId, hero.id))
  await hero.act('Zapisz zmiany', 'To nie twój weteran.')
})
