import { expect, test } from '../support/fixtures.ts'

const FRESH = { race: null, class: null, gender: null, homeland: null, maxEnergy: 0 } as const

test('kreator prowadzi od płci do miejsca zamieszkania', async ({ game }) => {
  const hero = await game.play(FRESH)
  await hero.goto('/miasto')
  await expect(hero.page).toHaveURL('/kreator-postaci')
  await hero.act('Kobieta', 'Teraz wybierz rasę')
  await hero.page.getByRole('button', { name: 'Jaszczuroczłek' }).click()
  await hero.act('Wybierz tę rasę', 'Teraz wybierz klasę')
  await hero.page.getByRole('button', { name: 'Łotrzyk' }).click()
  await hero.act('Wybierz tę klasę', 'Twoja klasa: Łotrzyk')
  await hero.act('Rzemieślnik', 'fałszywą klasę swojej postaci: Rzemieślnik')
  await hero.page.getByRole('button', { name: 'Tartus' }).click()
  await hero.act('Wybierz to wyznanie', 'Od tej chwili wierzysz w Tartusa')
  await hero.page.getByRole('button', { name: 'Agarakar' }).click()
  await hero.act('Zamieszkaj tutaj', 'Twoja postać jest już gotowa')
  await expect(hero.page).toHaveURL('/miasto')
  await expect(hero.page.getByRole('heading', { name: 'Agarakar' })).toBeVisible()
  expect(await hero.row()).toMatchObject({
    gender: 'female',
    race: 'lizardman',
    class: 'rogue',
    deity: 'tartus',
    homeland: 'ardulith',
    location: 'ardulith',
    maxEnergy: 7,
    avatar: 'default/lizardman_f.png',
  })
})

test('rzemieślnik ateista dostaje więcej energii', async ({ game }) => {
  const hero = await game.play({ ...FRESH, gender: 'male', race: 'dwarf' })
  await hero.goto('/kreator-postaci')
  await hero.page.getByRole('button', { name: 'Rzemieślnik' }).click()
  await hero.act('Wybierz tę klasę', 'Twoja klasa: Rzemieślnik')
  await hero.page.getByRole('button', { name: 'Pozostań ateistą' }).click()
  await hero.page.getByRole('button', { name: 'Meredith' }).click()
  await hero.act('Zamieszkaj tutaj', 'Zamieszkałeś w mieście Meredith')
  expect(await hero.row()).toMatchObject({ maxEnergy: 10, deity: null, location: 'altara' })
})

test('zmiana wyznania kosztuje coraz więcej Punktów Wiary', async ({ game }) => {
  const hero = await game.play({ deity: 'anea', deityChanges: 2, faith: 150 })
  await hero.goto('/wyznanie')
  await hero.act('Porzuć wyznanie', 'kosztuje 200 Punktów Wiary, a masz ich 150', { confirm: true })
  await hero.set({ faith: 250 })
  await hero.act('Porzuć wyznanie', 'Porzuciłeś wiarę w Aneę', { confirm: true })
  await hero.page.getByRole('button', { name: 'Veldorn' }).click()
  await hero.act('Wybierz to wyznanie', 'Od tej chwili wierzysz w Veldorna')
  expect(await hero.row()).toMatchObject({ faith: 50, deity: 'veldorn', deityChanges: 3 })
})

test('tylko łotrzyk zmienia przebranie', async ({ game }) => {
  const rogue = await game.play({ class: 'rogue' })
  await rogue.goto('/przebranie')
  await rogue.act('Mag', 'fałszywą klasę swojej postaci: Mag')
  await expect(rogue.page.getByText('Inni mieszkańcy widzą w Tobie: Mag.')).toBeVisible()
  const warrior = await game.play()
  await warrior.goto('/przebranie')
  await expect(warrior.page.getByText('Tylko łotrzyk może ukrywać swoją profesję.')).toBeVisible()
})
