import { eq } from 'drizzle-orm'
import { expect, test, uniqueName } from '../support/fixtures.ts'
import { actionsOf, logOf, RANK } from '../support/staff.ts'

const NAME_REASON = 'Niezgodność z obowiązującymi zasadami nazewnictwa postaci.'

test('mistrz gry poprawia imię, profil i wizerunek', async ({ game }) => {
  const master = await game.play({ roles: [RANK.gameMaster] })
  const rude = await game.createPlayer({ avatar: '/uploads/awatary/brak.png' })
  const { players, profileSections, nameChanges } = game.schema
  await game.db.insert(profileSections).values([
    { playerId: rude.id, title: 'O mnie', content: 'Kup miecz!', position: 1 },
    { playerId: rude.id, title: 'Historia', content: 'Dawno temu', position: 2 },
  ])
  const row = async () => (await game.db.select().from(players).where(eq(players.id, rude.id)))[0]!
  await master.goto('/panel/postac')
  await master.pickPlayer('Gracz', rude)

  const name = uniqueName('Nowy')
  const naming = master.section('Imię')
  await expect(naming.getByLabel('Powód ingerencji')).toHaveValue(new RegExp(NAME_REASON))
  await naming.getByLabel('Powód ingerencji').fill('')
  await naming.getByLabel('Nowe imię').fill(name)
  await master.act('Zmień imię', /.+/)
  await expect(naming).toContainText('Podaj przyczynę ingerencji!')
  await naming.getByLabel('Powód ingerencji').fill('Obraźliwe [b]imię[/b]')
  await master.act('Zmień imię', `Zmieniłeś imię gracza o ID ${rude.id} na ${name}.`)
  expect((await row()).name).toBe(name)
  const [change] = await game.db.select().from(nameChanges).where(eq(nameChanges.playerId, rude.id))
  expect(change).toMatchObject({ oldName: rude.name, newName: name, changedById: master.id })
  await master.act('Zmień imię', 'Postać już nosi to imię.')

  const profile = master.section('Profil')
  await profile.getByLabel('Zakładka').selectOption('Historia')
  await expect(profile.getByRole('textbox', { name: 'Treść' })).toHaveValue('Dawno temu')
  await profile.getByLabel('Zakładka').selectOption('O mnie')
  await profile.getByRole('textbox', { name: 'Treść' }).fill('[usunięto]')
  await profile.getByRole('button', { name: 'Powód 2' }).click()
  await master.act('Zmień profil', 'Zmieniłeś profil gracza')
  const sections = await game.db
    .select()
    .from(profileSections)
    .where(eq(profileSections.playerId, rude.id))
    .orderBy(profileSections.position)
  expect(sections.map((section) => section.content)).toEqual(['[usunięto]', 'Dawno temu'])
  expect((await logOf(game, rude.id))[0]!.body).toContain('Umieszczenie w profilu słów wulgarnych')

  await master.act('Przywróć domyślny wizerunek', 'Zmieniłeś wizerunek gracza', { confirm: true })
  expect((await row()).avatar).toBe('default/human_m.png')
  await expect(master.section('Wizerunek')).toContainText('Ten gracz nie ma własnego wizerunku.')
  expect(await logOf(game, rude.id)).toHaveLength(3)
  expect((await actionsOf(game, master)).map((entry) => entry.playerId)).toEqual([rude.id, rude.id, rude.id])
})

test('mistrz gry nie rusza postaci władców', async ({ game }) => {
  const master = await game.play({ roles: [RANK.gameMaster] })
  const viceroy = await game.createPlayer({ roles: [RANK.viceroy] })
  await master.goto(`/panel/postac?gracz=${viceroy.id}`)
  await expect(master.section('Profil')).toContainText('Ten gracz nie ma jeszcze profilu.')
  await master.section('Imię').getByLabel('Nowe imię').fill(uniqueName('Kpina'))
  await master.act('Zmień imię', 'Ta osoba stoi wyżej od Ciebie.')
  await master.goto('/panel/postac?gracz=999999999')
  await expect(master.page.getByRole('alert')).toContainText('Nie ma takiego gracza.')
})
