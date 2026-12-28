import { eq } from 'drizzle-orm'
import { expect, test, uniqueName } from '../support/fixtures.ts'
import { actionsOf, RANK } from '../support/staff.ts'

test('nowy przedmiot trafia do właściwego sklepu', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator], gold: 1_000_000 })
  const { itemCatalog } = game.schema
  const [sword, wand] = [uniqueName('Miecz'), uniqueName('Kostur')]
  await admin.goto('/panel/sklepy')
  const form = admin.section('Dodaj przedmiot')
  await admin.act('Dodaj przedmiot', /.+/)
  await expect(form).toContainText('Wybierz rodzaj przedmiotu')
  const fill = async (fields: Record<string, string>) => {
    for (const [label, text] of Object.entries(fields)) await form.getByLabel(label).fill(text)
  }
  await form.getByLabel('Rodzaj').selectOption('Broń')
  await fill({
    Nazwa: sword,
    Cena: '1500',
    Siła: '12',
    'Minimalny poziom': '3',
    'Ograniczenie zręczności (%)': '-5',
    'Premia do szybkości': '2',
    Wytrzymałość: '80',
    'Koszt naprawy': '9',
  })
  await form.getByLabel('Broń dwuręczna').check()
  await admin.act('Dodaj przedmiot', `Dodałeś ${sword} jako: broń, z siłą 12, za 1500 sztuk złota.`)
  const find = async (name: string) =>
    (await game.db.select().from(itemCatalog).where(eq(itemCatalog.name, name)))[0]
  expect(await find(sword)).toMatchObject({
    shop: 'weapons',
    agilityPenalty: -5,
    speedBonus: 2,
    durability: 80,
    maxDurability: 80,
    twoHanded: true,
  })

  await form.getByLabel('Rodzaj').selectOption('Broń')
  await fill({ Nazwa: sword, Cena: '1', Siła: '1' })
  await admin.act('Dodaj przedmiot', 'W tym sklepie jest już przedmiot o takiej nazwie.')
  await form.getByLabel('Rodzaj').selectOption({ label: 'Różdżka' })
  await expect(form.getByLabel('Wytrzymałość')).toHaveCount(0)
  await fill({ Nazwa: wand, Cena: '500', Siła: '4' })
  await admin.act('Dodaj przedmiot', `Dodałeś ${wand}`)
  expect(await find(wand)).toMatchObject({ shop: 'tower', twoHanded: false, speedBonus: 0 })
  expect(await actionsOf(game, admin)).toHaveLength(2)
})

test('nowe plany i czary', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.viceroy] })
  const { craftPlans, spells } = game.schema
  const [helmet, bow, spell] = [uniqueName('Hełm'), uniqueName('Łuk'), uniqueName('Czar')]
  await admin.goto('/panel/sklepy')
  const plans = admin.section('Dodaj plan u kowala lub w tartaku')
  const addPlan = async (name: string, type: string, material: string, message: string) => {
    await plans.getByLabel('Nazwa').fill(name)
    await plans.getByLabel('Rodzaj').selectOption({ label: type })
    await plans.getByLabel('Cena planu').fill('300')
    await plans.getByLabel('Poziom').fill('2')
    await plans.getByLabel(material).fill('15')
    await admin.act('Dodaj plan', message)
  }
  await addPlan(helmet, 'Hełm', 'Liczba sztabek', `Dodałeś plan u kowala: ${helmet}, za 300 sztuk złota.`)
  await addPlan(bow, 'Łuk', 'Liczba kłód', `Dodałeś plan w tartaku: ${bow}`)
  await addPlan(bow, 'Łuk', 'Liczba kłód', 'Jest już plan o takiej nazwie.')
  const plan = async (name: string) =>
    (await game.db.select().from(craftPlans).where(eq(craftPlans.name, name)))[0]
  expect(await plan(helmet)).toMatchObject({ type: 'helmet', twoHanded: false, level: 2 })
  expect(await plan(bow)).toMatchObject({ type: 'bow', twoHanded: true })

  const magic = admin.section('Dodaj czar')
  const addSpell = async (message: string) => {
    await magic.getByLabel('Nazwa').fill(spell)
    await magic.getByLabel('Rodzaj').selectOption('Obronny')
    await magic.getByLabel('Siła').fill('1,15')
    await magic.getByLabel('Cena').fill('700')
    await magic.getByLabel('Poziom').fill('4')
    await admin.act('Dodaj czar', message)
  }
  await addSpell(`Dodałeś czar ${spell} jako czar obronny z siłą 1.15 kosztujący 700`)
  await addSpell('Jest już czar o takiej nazwie.')
  const [row] = await game.db.select().from(spells).where(eq(spells.name, spell))
  expect(row).toMatchObject({ kind: 'defence', power: 1.15, level: 4 })
})

test('dodawanie i edycja potwora', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator], gender: 'female' })
  const { monsters } = game.schema
  const name = uniqueName('Bestia')
  await admin.goto('/panel/potwory')
  const creation = admin.section('Dodaj potwora')
  const traits: Record<string, string> = {
    Nazwa: name,
    Poziom: '4',
    'Punkty życia': '50',
    Zręczność: '10,5',
    Siła: '11',
    Szybkość: '12',
    Wytrzymałość: '13',
    'Minimum złota': '20',
    'Maksimum złota': '10',
    'Minimum doświadczenia': '1',
    'Maksimum doświadczenia': '5',
    Opis: 'Groźna, ale niezdarna.',
  }
  for (const [label, text] of Object.entries(traits)) await creation.getByLabel(label).fill(text)
  await creation.getByLabel('Okolica').selectOption('Nigdzie (tylko w zdarzeniach)')
  await admin.act('Dodaj potwora', /.+/)
  await expect(creation).toContainText('Maksimum złota jest mniejsze od minimum')
  await creation.getByLabel('Maksimum złota').fill('30')
  await admin.act('Dodaj potwora', `Dodałaś potwora: ${name}.`)
  await expect(creation.getByLabel('Nazwa')).toHaveValue('')
  const row = async () => (await game.db.select().from(monsters).where(eq(monsters.name, name)))[0]
  expect(await row()).toMatchObject({ agility: 10.5, goldMin: 20, goldMax: 30, location: null })

  const editing = admin.section('Edytuj potwora')
  await editing.getByLabel('Potwór').selectOption(`${name} (poziom 4)`)
  await expect(editing.getByLabel('Zręczność')).toHaveValue('10,5')
  await editing.getByLabel('Poziom').fill('0')
  await admin.act('Zapisz zmiany', /.+/)
  await expect(editing).toContainText('Najmniej 1')
  await editing.getByLabel('Poziom').fill('6')
  await editing.getByLabel('Okolica').selectOption('Meredith')
  await admin.act('Zapisz zmiany', `Zmieniłaś statystyki potworowi: ${name}.`)
  expect(await row()).toMatchObject({ level: 6, location: 'altara', description: 'Groźna, ale niezdarna.' })
  await game.db.delete(monsters).where(eq(monsters.name, name))
})

test('słowa zabronione cenzurują rozmowy od razu', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator] })
  const speaker = await game.play()
  const word = uniqueName('brzydal').toLowerCase()
  await admin.goto('/panel/slowa-zabronione')
  await admin.page.getByLabel('Nowe słowo').fill(word.toUpperCase())
  await admin.act('Dodaj', `Dodałeś nowe słowo do listy słów zabronionych: ${word}.`)
  await admin.page.getByLabel('Nowe słowo').fill(word)
  await admin.act('Dodaj', 'To słowo jest już na liście.')
  await speaker.goto('/tawerna')
  await speaker.page.getByLabel('Wiadomość', { exact: true }).fill(`Ty ${word} ${speaker.id}!`)
  await speaker.page.getByRole('button', { name: 'Wyślij' }).click()
  const message = speaker.page
    .getByRole('log')
    .getByRole('listitem')
    .filter({ hasText: `${speaker.id}!` })
  await expect(message).toBeVisible()
  await expect(message).not.toContainText(word)
  await admin.act(`Usuń słowo ${word}`, `Skasowałeś słowo z listy słów zabronionych: ${word}.`)
  await expect(admin.page.getByRole('listitem').filter({ hasText: word })).toHaveCount(0)
})
