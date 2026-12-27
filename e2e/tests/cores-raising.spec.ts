import { coreRow, coresOf, giveCore, updateCore } from '../support/cores.ts'
import { expect, type Session, test } from '../support/fixtures.ts'

const NOTHING = 10_000
/** Rzuty: atak, obrona, szybkość i życie dokładnie takie jak u gatunku, wiek 1, samiec. */
const AVERAGE_CORE = [1000, 1000, 1000, 1000, 1, 1]

test.describe('przywoływanie', () => {
  test('udana i nieudana próba', async ({ game }) => {
    const hero = await game.play({
      corePass: true,
      energy: 5,
      exp: 0,
      resources: { adamantium: 80, crystal: 40, meteor: 15 },
    })
    await hero.goto('/chowance/szukaj')
    await expect(hero.page.getByText('Możesz spróbować przywołać chowańca 5 razy.')).toBeVisible()
    await hero.roll(1, ...AVERAGE_CORE, NOTHING)
    await hero.page.getByLabel('Ile razy', { exact: true }).fill('2')
    await hero.act('Przywołuj', 'Przywołałeś: Łasica × 1')
    await expect(hero.flash).toContainText('Zużyłeś 2 energii.')
    await expect(hero.flash).toContainText('Zdobyłeś 2 punkty doświadczenia')
    expect(await hero.row()).toMatchObject({ energy: 3, exp: 2 })
    expect(await hero.resources()).toMatchObject({ adamantium: 50, crystal: 25, meteor: 10 })
    expect(await coresOf(game, hero)).toMatchObject([
      { speciesId: 1, attack: 10, defence: 10, speed: 120, hp: 20, maxHp: 20, age: 1, gender: 'male' },
    ])
    await hero.roll(NOTHING)
    await hero.page.getByLabel('Ile razy', { exact: true }).fill('1')
    await hero.act('Przywołuj', 'Nie udało Ci się przywołać żadnego chowańca.')
    expect((await hero.resources()).adamantium).toBe(50)
  })

  test('kończy się, gdy zabraknie minerałów na ofiarę', async ({ game }) => {
    const hero = await game.play({
      corePass: true,
      energy: 5,
      resources: { adamantium: 50, crystal: 25, meteor: 10 },
    })
    await hero.goto('/chowance/szukaj')
    // Ostatni z przedziałów szans należy do Czarnego smoka.
    await hero.roll(837, ...AVERAGE_CORE)
    await hero.page.getByLabel('Ile razy', { exact: true }).fill('5')
    await hero.act('Przywołuj', 'Przywołałeś: Czarny smok × 1')
    expect((await hero.row()).energy).toBe(4)
    expect(await hero.resources()).toMatchObject({ adamantium: 0, crystal: 0, meteor: 0 })
    await hero.page.getByLabel('Ile razy', { exact: true }).fill('1')
    await hero.act('Przywołuj', 'Przygotuj więcej minerałów.')
    await hero.page.getByLabel('Ile razy', { exact: true }).fill('6')
    await hero.act('Przywołuj', 'Nie masz wystarczającej ilości energii do przywołania chowańca.')
  })
})

test.describe('trening', () => {
  test('przyrost cechy, hodowli i doświadczenia', async ({ game }) => {
    const hero = await game.play({
      corePass: true,
      energy: 7,
      exp: 0,
      breeding: 20,
      resources: { adamantium: 2, crystal: 2 },
    })
    const wolf = await giveCore(game, hero)
    await hero.goto('/chowance/trening')
    await hero.page.getByLabel('Wybierz chowańca do treningu').selectOption(String(wolf.id))
    await expect(hero.page.getByText('Maksymalnie możesz trenować chowańca 1 razy.')).toBeVisible()
    await hero.page.getByRole('button', { name: /Ile razy: wszystko/ }).click()
    await hero.roll(50, ...Array.from({ length: 9 }, () => 100))
    await hero.act('Trenuj', 'Wytrenowałeś 7,53 siły ataku.')
    await expect(hero.flash).toContainText('Zdobyłeś 0,055 umiejętności hodowla i 12 punktów doświadczenia.')
    expect(await hero.row()).toMatchObject({ energy: 2, breeding: 20.055, exp: 12 })
    expect(await hero.resources()).toMatchObject({ adamantium: 1, crystal: 1 })
    expect((await coreRow(game, wolf.id))!.attack).toBe(117.53)

    await hero.page.getByLabel('Ile razy', { exact: true }).fill('1')
    await hero.act('Trenuj', 'Nie masz wystarczająco energii.')
    await hero.set({ energy: 100 })
    await hero.page.getByLabel('Ile razy', { exact: true }).fill('2')
    await hero.act('Trenuj', 'Nie stać Cię na taki trening.')
    expect((await hero.row()).energy).toBe(100)
  })

  test('błogosławieństwo hodowli działa raz', async ({ game }) => {
    const hero = await game.play({
      corePass: true,
      energy: 10,
      breeding: 0,
      blessing: 'breeding',
      blessingValue: 100,
      resources: { adamantium: 2, crystal: 2 },
    })
    const wolf = await giveCore(game, hero)
    await hero.goto('/chowance/trening')
    await hero.page.getByLabel('Wybierz chowańca do treningu').selectOption(String(wolf.id))
    await hero.page.getByLabel('Cecha').selectOption('Szybkość')
    await hero.page.getByLabel('Ile razy', { exact: true }).fill('1')
    // Z błogosławieństwem szansa wynosi 90%, bez niego udałoby się dopiero z umiejętnością.
    await hero.roll(90, ...Array.from({ length: 9 }, () => 100))
    await hero.act('Trenuj', 'Wytrenowałeś 5,1 szybkości.')
    expect(await hero.row()).toMatchObject({ blessing: null, blessingValue: 0 })
    await hero.page.getByLabel('Cecha').selectOption('Obrona')
    await hero.page.getByLabel('Ile razy', { exact: true }).fill('1')
    await hero.roll(...Array.from({ length: 10 }, () => 1))
    await hero.act('Trenuj', 'Wytrenowałeś 0 obrony.')
  })

  test('tylko żywe i odpoczywające chowańce', async ({ game }) => {
    const hero = await game.play({
      corePass: true,
      energy: 50,
      resources: { adamantium: 9, crystal: 9, mithril: 9 },
    })
    const wolf = await giveCore(game, hero)
    await giveCore(game, hero, { status: 'arena' })
    await giveCore(game, hero, { hp: 0 })
    await hero.goto('/chowance/trening')
    const choice = hero.page.getByLabel('Wybierz chowańca do treningu')
    await expect(choice.getByRole('option')).toHaveCount(2)
    await choice.selectOption(String(wolf.id))
    await hero.page.getByLabel('Ile razy', { exact: true }).fill('1')
    await updateCore(game, wolf.id, { hp: 0 })
    await hero.act('Trenuj', 'Nie możesz trenować martwego chowańca.')
    await expect(hero.page.getByText('Nie masz żadnego odpoczywającego chowańca')).toBeVisible()

    await updateCore(game, wolf.id, { hp: 9 })
    await hero.page.reload()
    await choice.selectOption(String(wolf.id))
    await hero.page.getByLabel('Ile razy', { exact: true }).fill('1')
    await updateCore(game, wolf.id, { status: 'arena' })
    await hero.act('Trenuj', 'Nie możesz trenować chowańców wystawionych na sprzedaż')
  })
})

test.describe('rozmnażanie', () => {
  const choosePair = async (hero: Session, maleId: number, femaleId: number) => {
    await hero.page.getByLabel('Skrzyżuj chowańca').selectOption(String(maleId))
    await hero.page.getByLabel('z chowańcem').selectOption(String(femaleId))
  }

  test('udane i nieudane krzyżowanie', async ({ game }) => {
    const hero = await game.play({
      corePass: true,
      energy: 12,
      exp: 0,
      breeding: 50,
      resources: { mithril: 14, adamantium: 6, crystal: 6 },
    })
    const male = await giveCore(game, hero)
    const female = await giveCore(game, hero, { gender: 'female' })
    await hero.goto('/chowance/rozrod')
    await choosePair(hero, male.id, female.id)
    // Suma cech rodziców to 760: 7 mithrilu, po 3 adamantytu i kryształu, 5 energii.
    const cost = hero.page.getByText('Będzie Cię to kosztować')
    await expect(cost.getByAltText('mithril')).toBeVisible()
    // Szansa: 1000 * 50 / 760 - 25 = 40,8%.
    await hero.roll(40, 110, 100, 150, 100, 120, 100, 180, 75, 2)
    await hero.act('Skrzyżuj', 'Udało Ci się skrzyżować chowańce.', { confirm: true })
    await expect(hero.flash).toContainText('Zdobyłeś 0,15 umiejętności hodowla i 250 punktów doświadczenia.')
    expect(await hero.resources()).toMatchObject({ mithril: 7, adamantium: 3, crystal: 3 })
    expect((await hero.row()).energy).toBe(7)
    const [, , child] = await coresOf(game, hero)
    expect(child).toMatchObject({ speciesId: 8, attack: 110, maxHp: 135, hp: 135, age: 0, gender: 'female' })
    expect((await coreRow(game, male.id))!.rest).toBe(1)
    await expect(hero.page.getByText('Nie masz żadnego samca nadającego się do rozrodu.')).toBeVisible()
    await expect(hero.page.getByText('Nie masz żadnej samicy nadającej się do rozrodu.')).toBeVisible()

    await updateCore(game, male.id, { rest: 0 })
    await updateCore(game, female.id, { rest: 0 })
    await hero.page.reload()
    await choosePair(hero, male.id, female.id)
    await hero.roll(41)
    await hero.act('Skrzyżuj', 'Nie udało Ci się skrzyżować chowańców. Zdobyłeś 0,05 umiejętności hodowla.', {
      confirm: true,
    })
    expect(await coresOf(game, hero)).toHaveLength(3)
    expect((await coreRow(game, female.id))!.rest).toBe(1)
  })

  test('brak minerałów lub energii', async ({ game }) => {
    const hero = await game.play({ corePass: true, energy: 1, breeding: 50 })
    const male = await giveCore(game, hero)
    const female = await giveCore(game, hero, { gender: 'female' })
    await hero.goto('/chowance/rozrod')
    await choosePair(hero, male.id, female.id)
    await expect(hero.page.getByText('Nie stać Cię na to. Wróć, gdy zdobędziesz minerały.')).toBeVisible()
    await expect(hero.page.getByText('Nie masz wystarczająco energii.')).toBeVisible()
    await hero.act('Skrzyżuj', 'Nie masz wystarczająco energii.', { confirm: true })
    await hero.set({ energy: 10 })
    await hero.act('Skrzyżuj', 'Nie stać Cię na to.', { confirm: true })
    expect((await coreRow(game, male.id))!.rest).toBe(0)
  })

  test('kto się nie nadaje do rozrodu', async ({ game }) => {
    const hero = await game.play({ corePass: true, energy: 50, resources: { mithril: 99 } })
    const male = await giveCore(game, hero)
    const female = await giveCore(game, hero, { gender: 'female' })
    const falcon = await giveCore(game, hero, { speciesId: 2, gender: 'female' })
    await giveCore(game, hero, { separatePen: true })
    await giveCore(game, hero, { age: 1 })
    await hero.goto('/chowance/rozrod')
    await expect(hero.page.getByLabel('Skrzyżuj chowańca').getByRole('option')).toHaveCount(2)
    await choosePair(hero, male.id, falcon.id)
    await expect(hero.page.getByText('Laboratorium genetyczne drugie drzwi na prawo')).toBeVisible()
    await hero.act('Skrzyżuj', 'Laboratorium genetyczne', { confirm: true })

    const cases = [
      [{ status: 'arena' }, 'Nie możesz skrzyżować chowańców'],
      [{ hp: 0 }, 'Zwłoki mi tu przynosisz?'],
      [{ gender: 'male' }, 'Natura tego tak nie zaprojektowała.'],
      [{ age: 1 }, 'Czy ten chowaniec aby nie jest za młody?'],
      [{ rest: 1 }, 'Spokojnie, ogierze'],
    ] as const
    for (const [change, message] of cases) {
      await updateCore(game, female.id, { status: 'idle', hp: 180, gender: 'female', age: 2, rest: 0 })
      await hero.page.reload()
      await choosePair(hero, male.id, female.id)
      await expect(hero.page.getByText('Będzie Cię to kosztować')).toBeVisible()
      await updateCore(game, female.id, change)
      await hero.act('Skrzyżuj', message, { confirm: true })
    }
  })
})
