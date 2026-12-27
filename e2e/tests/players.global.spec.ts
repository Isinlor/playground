import { eq } from 'drizzle-orm'
import { HERO } from '../support/combat.ts'
import { expect, test } from '../support/fixtures.ts'

const { bumpStatistic } = await import('@orodlin/server/core/statistics')
const { addReputation } = await import('@orodlin/server/modules/players/service')
const { addValars } = await import('@orodlin/server/modules/pages/service')

test('reset przyznaje osiągnięcia raz i zawiadamia o nich', async ({ game }) => {
  const { brokenEngagements, logEntries, playerAchievements } = game.schema
  const hero = await game.play({ gender: 'female', strength: 1600, willpower: 2599.9, level: 60 })
  await addReputation(game.db, hero.id, 20, 'pomoc')
  await addReputation(game.db, hero.id, 5, 'pomoc')
  await addValars(game.db, hero.id, 260)
  await bumpStatistic(game.db, hero.id, 'astralMonstersKilled', 15)
  await bumpStatistic(game.db, hero.id, 'astralComponentsCreated', 9)
  await game.db.insert(brokenEngagements).values({ playerId: hero.id, count: 1 })
  const bystander = await game.createPlayer()

  await game.reset('small')
  await game.reset('small')
  const keysOf = async (playerId: number) =>
    (await game.db.select().from(playerAchievements).where(eq(playerAchievements.playerId, playerId)))
      .map((row) => row.key)
      .sort()
  expect(await keysOf(hero.id)).toEqual([
    'astralmonsters_1',
    'engagements_canceled_1',
    'level_1',
    'reputation_1',
    'strength_1',
    'strength_2',
    'valars_1',
  ])
  expect(await keysOf(bystander.id)).toEqual([])
  const logs = await game.db.select().from(logEntries).where(eq(logEntries.playerId, hero.id))
  expect(logs.filter((entry) => entry.body.startsWith('Zdobyłaś osiągnięcie'))).toHaveLength(7)

  await hero.goto('/dziennik')
  await expect(hero.page.getByText('Zdobyłaś osiągnięcie Bajceps.')).toBeVisible()
  await hero.page.getByRole('link', { name: 'swoich osiągnięć' }).first().click()
  await expect(hero.page).toHaveURL(`/osiagniecia/gracz/${hero.id}`)
})

test('statystyki pokazują, jak zdarzenie w okolicy zmienia siłę czarów', async ({ game }) => {
  const { worldEvents } = game.schema
  const hero = await game.play({ magic: 12, class: 'mage' })
  const skill = (label: string) =>
    hero.page.getByLabel('Umiejętności', { exact: true }).locator(`dt:text-is("${label}") + dd`)
  await hero.goto('/statystyki')
  await expect(skill('Rzucanie czarów')).toHaveText('12')
  await expect(skill('Przesilenie magiczne')).toHaveCount(0)
  for (const [name, label, power] of [
    ['antimagic_field', 'Pole antymagiczne', '6'],
    ['magic_breakthrough', 'Przesilenie magiczne', '24'],
  ] as const) {
    const event = { name, good: true, mainResets: 2, location: 'altara' } as const
    await game.db
      .insert(worldEvents)
      .values(event)
      .onConflictDoUpdate({ target: worldEvents.name, set: event })
    await hero.page.reload()
    await expect(skill(label)).toHaveText(power)
  }
  await game.db.delete(worldEvents)
})

test('atak prosto z profilu pokazuje przebieg walki', async ({ game }) => {
  await game.setSetting('truceUntil', null)
  const hero = await game.play({ ...HERO, age: 3, exp: 0, level: 75 })
  const victim = await game.play({ age: 3, hp: 5, maxHp: 5, class: 'artisan', level: 75 })
  await hero.goto(`/gracz/${victim.id}`)
  // Cios pięścią, który kończy walkę, a potem łup: doświadczenie, mapa i cecha, którą traci pokonany.
  await hero.roll(50, 1, 1, 1, 4, 5, 20, 0)
  await hero.act('Atak', `Zaatakowałeś ${victim.name} i zwyciężyłeś!`)
  await expect(hero.section('Przebieg walki')).toContainText(`${hero.name} atakuje ${victim.name}`)
  expect((await victim.row()).hp).toBe(0)
  await hero.act('Atak', 'jest teraz bez życia')
  await expect(hero.page.getByLabel('Dane mieszkańca').getByText(hero.name)).toBeVisible()
})
