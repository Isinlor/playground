import { eq } from 'drizzle-orm'
import {
  ARROWS,
  BOW,
  clawed,
  HERO,
  learnSpell,
  missed,
  punch,
  SWORD,
  strike,
  summoned,
  worn,
} from '../support/combat.ts'
import { expect, test } from '../support/fixtures.ts'

const WEASEL = 'Szablozębna Łasica'

test('arena w mieście prowadzi do rywali i potworów, a w porcie tylko do rywali', async ({ game }) => {
  const hero = await game.play({ location: 'altara' })
  await hero.goto('/arena')
  await expect(hero.page.getByText('alejką pod górę')).toBeVisible()
  await hero.page.getByRole('link', { name: 'Chcę trenować z potworami.' }).click()
  await expect(hero.page.getByRole('link', { name: 'Walka', exact: true }).first()).toBeVisible()
  const weasel = hero.page.getByRole('row', { name: new RegExp(WEASEL) })
  await expect(weasel).toContainText('1,2')
  await hero.page.getByRole('link', { name: 'Wróć na arenę' }).click()
  await hero.page.getByRole('link', { name: /Chcę walczyć z osobami/ }).click()
  await expect(hero.page).toHaveURL('/arena/rywale')

  await hero.set({ location: 'town3' })
  await hero.goto('/arena')
  await expect(hero.page.getByText('bambusowych kijków')).toBeVisible()
  await expect(hero.page.getByRole('link', { name: /z potworami/ })).toHaveCount(0)
  await hero.goto('/arena/potwory')
  await expect(hero.page.getByRole('alert')).toContainText('Nie możesz tego zrobić w tym miejscu.')
  await hero.set({ location: 'forest' })
  await hero.goto('/arena')
  await expect(hero.page.getByRole('alert')).toContainText('Nie znajdujesz się w mieście.')
})

test('szybka walka: zwycięstwo daje złoto i doświadczenie', async ({ game }) => {
  const hero = await game.play(HERO)
  await hero.goto('/arena/potwory/1')
  await expect(hero.page.getByRole('heading', { name: WEASEL })).toBeVisible()
  await expect(hero.page.getByText('stadne zwierzęta')).toBeVisible()
  await hero.roll(...summoned(20, 2), ...punch(30))
  await hero.act('Walcz', `Walczyłeś z: 1 × ${WEASEL} i zwyciężyłeś!`)
  const report = hero.section('Przebieg walki')
  await expect(report).toContainText(`${hero.name} atakuje ${WEASEL} i zadaje 15 obrażeń! (zostało 0)`)
  await expect(report).toContainText(`${hero.name} otrzymuje 3 PD oraz 24 sztuk złota.`)
  expect(await hero.row()).toMatchObject({ gold: 24, exp: 3, energy: 48.8, hp: 50 })
})

test('kilka walk z rzędu z gromadą potworów przerywa dopiero porażka', async ({ game }) => {
  const hero = await game.play(HERO)
  await hero.goto('/arena/potwory/1')
  const form = hero.section('Szybka walka')
  await form.getByLabel('Ile potworów naraz').fill('2')
  await form.getByLabel('Ile razy').fill('3')
  const win = [...summoned(20, 2), ...punch(30), ...punch(30)]
  await hero.roll(...win, ...win, ...win)
  await hero.act('Walcz', `Walczyłeś z: 2 × ${WEASEL} i zwyciężyłeś!`)
  await expect(hero.section('Przebieg walki')).toContainText('Stoczone walki: 3.')
  expect(await hero.row()).toMatchObject({ gold: 144, energy: 42.8 })

  // Osłabiony gracz pada w pierwszej walce, więc za kolejne nie płaci.
  await hero.set({ hp: 1, strength: 1, agility: 1, speed: 1, endurance: 1, energy: 50 })
  await hero.roll(...summoned(20, 2), 1, 1, 1)
  await hero.act('Walcz', 'i niestety przegrałeś.')
  await expect(hero.section('Przebieg walki')).toContainText('Oślepiająca gwiazda bólu')
  // Na arenie śmierć nie odbiera cech.
  expect(await hero.row()).toMatchObject({ hp: 0, energy: 47.6, strength: 1, agility: 1, speed: 1 })
  await hero.act('Walcz', 'Nie możesz walczyć, ponieważ jesteś martwy!')
})

test('broń zużywa się, a umiejętność walki rośnie', async ({ game }) => {
  const hero = await game.play(HERO)
  await hero.giveItem({ ...SWORD, durability: 2 }, { place: 'equipped' })
  await hero.giveItem({ name: 'pierścień siły', type: 'ring', power: 5 }, { place: 'equipped' })
  await hero.goto('/arena/potwory/1')
  // Ostatni rzut to los pierścienia: 1 = pęka.
  await hero.roll(...summoned(20, 2), ...strike(), 500)
  await hero.act('Walcz', 'zwyciężyłeś')
  await expect(hero.section('Przebieg walki')).toContainText('Twoja broń traci 1 wytrzymałości.')
  expect((await worn(game, hero, 'weapon'))[0]).toMatchObject({ durability: 1 })
  expect((await hero.row()).attack).toBeCloseTo(0.012, 3)

  await hero.roll(...summoned(20, 2), ...strike(), 1)
  await hero.act('Walcz', 'zwyciężyłeś')
  const report = hero.section('Przebieg walki')
  await expect(report).toContainText('Twoja broń ulega zniszczeniu!')
  await expect(report).toContainText('Twój pierścień siły ulega zniszczeniu!')
  expect(await worn(game, hero, 'weapon')).toHaveLength(0)
  expect(await worn(game, hero, 'ring')).toHaveLength(0)
})

test('łuk zużywa strzały, a czar punkty magii', async ({ game }) => {
  const archer = await game.play(HERO)
  await archer.giveItem(BOW, { place: 'equipped' })
  await archer.giveItem({ ...ARROWS, durability: 1 }, { place: 'equipped' })
  await archer.goto('/arena/potwory/1')
  await archer.roll(...summoned(20, 2), 1000, 500, 1, 1, 1)
  await archer.act('Walcz', 'zwyciężyłeś')
  const report = archer.section('Przebieg walki')
  await expect(report).toContainText('Tracisz 1 strzał z kołczanu. Twój kołczan jest pusty!')
  await expect(report).toContainText('w umiejętności strzelanie')
  expect(await worn(game, archer, 'arrows')).toHaveLength(0)
  expect((await worn(game, archer, 'bow'))[0]).toMatchObject({ durability: 39 })

  const mage = await game.play({ ...HERO, class: 'mage', intelligence: 100, mana: 5 })
  await learnSpell(game, mage, 16, true)
  await mage.goto('/arena/potwory/1')
  await mage.roll(...summoned(20, 2), 1000, 100, 1, 1, 1)
  await mage.act('Walcz', 'zwyciężyłeś')
  await expect(mage.section('Przebieg walki')).toContainText('w umiejętności rzucanie czarów')
  expect(await mage.row()).toMatchObject({ mana: 4, gold: 24 })
})

test('błogosławieństwo pomaga tylko w jednej walce', async ({ game }) => {
  const hero = await game.play({ ...HERO, speed: 60, blessing: 'hp', blessingValue: 30, hp: 1 })
  await hero.goto('/arena/potwory/1')
  // Gracz pudłuje, łasica zadaje jedno obrażenie, które bez błogosławieństwa by zabiło, i dostaje cios.
  await hero.roll(...summoned(20, 2), ...punch(30, 100), ...clawed(), ...punch(30))
  await hero.act('Walcz', 'zwyciężyłeś')
  await expect(hero.section('Przebieg walki')).toContainText(`${WEASEL} atakuje ${hero.name}`)
  expect(await hero.row()).toMatchObject({ hp: 1, blessing: null, blessingValue: 0 })
})

test('unik uczy, a walka bez rozstrzygnięcia nie daje nagrody', async ({ game }) => {
  const hero = await game.play({ ...HERO, speed: 50 })
  await hero.goto('/arena/potwory/1')
  // Potwór ma pięć punktów sił, a każdy unik i cios zabiera jeden. Wyczerpany już się nie rusza.
  const tiring = [...punch(30, 100), ...missed]
  const exhausted = Array.from({ length: 21 }, () => [30, 1, 100]).flat()
  await hero.roll(...summoned(20, 2), ...tiring, ...tiring, ...punch(30, 100), ...exhausted)
  await hero.act('Walcz', 'jednak walka pozostała nierozstrzygnięta.')
  expect(await hero.row()).toMatchObject({ gold: 0, exp: 0, dodge: 0.02 })
})

test('odmowy na arenie: energia, liczba potworów i cudze potwory', async ({ game }) => {
  const hero = await game.play({ ...HERO, energy: 3 })
  await hero.goto('/arena/potwory/1')
  const quick = hero.section('Szybka walka')
  await quick.getByLabel('Ile razy').fill('3')
  await hero.act('Walcz', 'Nie masz wystarczająco dużo energii.')
  await quick.getByLabel('Ile razy').fill('101')
  await hero.act('Walcz', 'Najwyżej 100 walk naraz')
  await quick.getByLabel('Ile razy').fill('1')
  await quick.getByLabel('Ile potworów naraz').fill('21')
  await hero.act('Walcz', 'Nie możesz walczyć z tak dużą ilością potworów!')
  const turn = hero.section('Turowa walka')
  await turn.getByLabel('Ile potworów naraz').fill('3')
  await hero.act('Wejdź na arenę', 'Nie masz wystarczająco dużo energii.')
  expect(await hero.row()).toMatchObject({ energy: 3, gold: 0 })

  // Potwora przeniesiono, zanim gracz kliknął; a na stronie obcego miasta w ogóle go nie ma.
  await hero.goto('/arena/potwory/1')
  await expect(quick).toBeVisible()
  await hero.set({ location: 'ardulith' })
  await hero.act('Walcz', 'Tu nie ma potwora.')
  await hero.goto('/arena/potwory/1')
  await expect(hero.page.getByRole('alert')).toContainText('Tu nie ma potwora.')
})

test('bestiariusz jest dostępny także bez logowania', async ({ game }) => {
  const page = await game.guest()
  await page.goto('/bestiariusz')
  await expect(page.getByText('Oto lista bestii, na które można trafić w Królestwie.')).toBeVisible()
  const table = page.getByRole('table', { name: 'Bestie' })
  // Potwory ze zdarzeń nie żyją na wolności, a każdy gatunek jest na liście raz.
  await expect(table.getByRole('link', { name: 'Trupi Nekromanta' })).toHaveCount(0)
  await expect(table.getByRole('link', { name: WEASEL })).toHaveCount(1)
  await table.getByRole('link', { name: WEASEL }).click()
  await expect(page.getByRole('heading', { name: WEASEL })).toBeVisible()
  await expect(page.getByText('Punkty życia')).toBeVisible()
  await page.getByRole('link', { name: 'Wróć do spisu bestii' }).click()
  await expect(table).toBeVisible()
  await page.goto('/bestiariusz/129')
  await expect(page.getByRole('alert')).toContainText('Nie ma takiej bestii.')
})

test('obrazek potwora pojawia się, gdy go ma', async ({ game }) => {
  const { monsters } = game.schema
  const [beast] = await game.db
    .insert(monsters)
    .values({
      name: 'Malowany stwór',
      level: 900,
      hp: 1,
      agility: 1,
      strength: 1,
      speed: 1,
      endurance: 1,
      expMin: 1,
      expMax: 1,
      goldMin: 1,
      goldMax: 1,
      avatar: 'stwor.jpg',
      location: 'forest',
      description: '',
    })
    .returning()
  const page = await game.guest()
  await page.goto(`/bestiariusz/${beast!.id}`)
  await expect(page.getByRole('img', { name: 'Malowany stwór' })).toHaveAttribute(
    'src',
    /beasts\/stwor\.jpg$/,
  )
  await game.db.delete(monsters).where(eq(monsters.id, beast!.id))
})
