import { HERO as FIGHTER, move, punch, summoned } from '../support/combat.ts'
import { astralOf, encounterOf, leaveFight } from '../support/exploration.ts'
import { expect, test } from '../support/fixtures.ts'

const HERO = { ...FIGHTER, strength: 200, resources: { mithril: 0 } } as const

test('kanały: złoto, mithril, odpoczynek i puste korytarze', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'altara', energy: 5 })
  await hero.goto('/kanaly')
  await expect(hero.page.getByText('Schodzisz w dół drabinką do miejskich kanałów.')).toBeVisible()
  await hero.roll(1, 0)
  await hero.act('Tak, zwiedzaj kanały', 'Nic nie znajdujesz.')
  const story = hero.section('W kanałach')
  await expect(story).toContainText('rozglądając się wkoło')
  await hero.roll(9, 77, 0)
  await hero.act('Zwiedzaj dalej', 'Zdobywasz 77 sztuk złota.')
  await expect(story).toContainText('Znajduje się w nim 77 sztuk złota.')
  await hero.roll(10, 3, 0)
  await hero.act('Zwiedzaj dalej', 'Zdobywasz 3 mithrilu.')
  await expect(story).toContainText('Zdobyłeś 3 sztuk mithrilu.')
  await hero.roll(6, 0)
  await hero.act('Zwiedzaj dalej', 'Zdobywasz 1 punkt energii.')
  expect(await hero.row()).toMatchObject({ gold: 77, energy: 4.8 })
  expect(await hero.resources()).toMatchObject({ mithril: 3 })
})

test('kanały: skrzynia z mapą, pułapka i astralny papier', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'altara', class: 'mage' })
  await hero.goto('/kanaly')
  await hero.roll(8, 50)
  await hero.act('Tak, zwiedzaj kanały', 'Zdobywasz 1 kawałek mapy skarbów.')
  const story = hero.section('W kanałach')
  await expect(story).toContainText('rozwalasz ją przy użyciu zaklęcia.')
  await hero.roll(11, 1, 0)
  await hero.act('Zwiedzaj dalej', 'Nic nie znajdujesz.')
  await expect(story).toContainText('Wędrowałeś jakiś czas po korytarzach')
  await hero.roll(7, 5, 1, 14, 4, 0)
  await hero.act('Zwiedzaj dalej', 'Zdobywasz fragment astralnego planu.')
  // Gdy papier nic nie znaczy, zostaje jeszcze skrzynia.
  await hero.roll(7, 1, 50)
  await hero.act('Zwiedzaj dalej', 'Zdobywasz 1 kawałek mapy skarbów.')
  expect(await hero.row()).toMatchObject({ mapPieces: 2 })
  expect(await astralOf(game, hero)).toEqual([{ kind: 'P', tier: 4, piece: 14, amount: 1 }])
})

test('kanały i szyb odmawiają zmęczonym i martwym', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'altara', energy: 0.2 })
  await hero.goto('/kanaly')
  await hero.act('Tak, zwiedzaj kanały', 'Nie masz wystarczająco energii, aby zwiedzać kanały.')
  await hero.set({ hp: 0, energy: 5 })
  await hero.act('Tak, zwiedzaj kanały', 'Nie możesz zwiedzać kanałów, ponieważ jesteś martwy!')

  await hero.set({ hp: 5, energy: 0.2, location: 'ardulith' })
  await hero.goto('/opuszczony-szyb')
  await expect(hero.page.getByText('grube, stalowe wrota')).toBeVisible()
  await hero.act('Tak, wejdź do szybu', 'Nie masz wystarczająco energii, aby zwiedzać szyb.')
  await hero.set({ hp: 0, energy: 5 })
  await hero.act('Tak, wejdź do szybu', 'Nie możesz zwiedzać szybu, ponieważ jesteś martwy!')
})

test('szyb: zioła, drewno, mithril, złoto, posążek i papiery', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'ardulith', energy: 5 })
  await hero.goto('/opuszczony-szyb')
  await hero.roll(54, 0)
  await hero.act('Tak, wejdź do szybu', 'Nic nie znajdujesz.')
  const steps: [number[], string][] = [
    [[55, 1, 0], 'Nic nie znajdujesz.'],
    [[71, 2, 10, 0], 'Zdobywasz 10 Nutari.'],
    [[82, 5, 2, 0], 'Zdobywasz 5 sztuk drewna cisowego.'],
    [[83, 4, 0], 'Zdobywasz 4 mithrilu.'],
    [[90, 0], 'Zdobywasz 1 punkt energii.'],
    [[91, 100, 0], 'Zdobywasz 100 sztuk złota.'],
    [[96, 4, 0], 'Nic nie znajdujesz.'],
    [[97, 5, 3, 0, 1, 0], 'Zdobywasz fragment astralnej formuły.'],
  ]
  for (const [rolls, message] of steps) {
    await hero.roll(...rolls)
    await hero.act('Zwiedzaj dalej', message)
    await expect(hero.section('W szybie')).toBeVisible()
  }
  expect(await hero.row()).toMatchObject({ gold: 100, energy: 3.3 })
  expect(await hero.resources()).toMatchObject({ nutari: 10, yew: 5, mithril: 4 })
  expect(await astralOf(game, hero)).toEqual([{ kind: 'Y', tier: 1, piece: 0, amount: 1 }])
})

test('szyb: szybka walka męczy zależnie od poziomu potwora, a turowa zawsze tak samo', async ({ game }) => {
  const hero = await game.play({ ...HERO, location: 'ardulith', energy: 5 })
  await hero.goto('/opuszczony-szyb')
  await hero.roll(56, 4, 0)
  await hero.act('Tak, wejdź do szybu', 'Napotkałeś: Goblin. Czy chcesz spróbować walki?')
  await expect(hero.section('Spotkanie')).toContainText(
    'Walka turowa będzie kosztowała 1, a szybka 1,4 energii.',
  )
  await hero.roll(...summoned(21, 5), ...punch(100))
  await hero.act('Tak (szybka walka)', 'zwyciężyłeś')
  await expect(hero.section('Przebieg walki')).toContainText('Goblin')
  expect(await hero.row()).toMatchObject({ energy: 3.3 })

  await hero.roll(70, 4, 0)
  await hero.act('Zwiedzaj dalej', 'Napotkałeś: Goblin.')
  await hero.roll(...summoned(21, 5))
  await hero.act('Tak (turowa walka)', 'Rozpoczyna się walka!')
  await hero.roll(...punch(100))
  await hero.act('Normalny atak', 'Zwycięstwo!')
  await leaveFight(hero, '/opuszczony-szyb')
  expect(await hero.row()).toMatchObject({ energy: 2 })

  // Poległy w szybie trafia pod drzwi uzdrowiciela w Agarakar.
  await hero.roll(56, 1, 0)
  await hero.act('Tak, wejdź do szybu', 'Napotkałeś: Goblin.')
  await hero.act('Tak (turowa walka)', 'Rozpoczyna się walka!')
  await hero.set({ hp: 0 })
  await move(hero, 'Normalny atak')
  await leaveFight(hero, '/uzdrowiciel')
  expect(await hero.row()).toMatchObject({ energy: 0.7, location: 'ardulith', hp: 0 })
  expect(await encounterOf(game, hero)).toBeUndefined()

  // Szybka walka z najsilniejszym potworem zabiera prawie pięćdziesiąt punktów energii.
  await hero.set({ hp: 50, energy: 5 })
  await hero.goto('/opuszczony-szyb')
  await hero.roll(56, 5, 6)
  await hero.act('Tak, wejdź do szybu', 'Napotkałeś: Dracolich.')
  await expect(hero.section('Spotkanie')).toContainText(
    'Walka turowa będzie kosztowała 1, a szybka 48 energii.',
  )
})
