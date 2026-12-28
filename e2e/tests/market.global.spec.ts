import { hooks } from '@orodlin/server/modules/market/hooks'
import { hooks as rogueHooks } from '@orodlin/server/modules/rogue/hooks'
import { eq } from 'drizzle-orm'
import { expect, type Game, test } from '../support/fixtures.ts'
import { browseOffers, MARKETS, offerRows } from '../support/market.ts'

const minerals = MARKETS.find(({ key }) => key === 'minerals')!
/** Poziom 1, złodziejstwo 40: (10 + 9 + 40) / 3 = 20% szansy na okradzenie początkującego. */
const THIEF = {
  class: 'rogue',
  level: 1,
  robbery: 40,
  energy: 50,
  speed: 3,
  agility: 3,
  intelligence: 3,
} as const

async function setEvent(game: Game, event: { name: 'eclipse' | 'high_crime'; mainResets: number }) {
  const { worldEvents } = game.schema
  const row = { ...event, good: event.name === 'eclipse', location: 'altara' } as const
  await game.db.insert(worldEvents).values(row).onConflictDoUpdate({ target: worldEvents.name, set: row })
}

test('zaćmienie pomaga złodziejom, a wzmożone patrole przeszkadzają w jednym mieście', async ({ game }) => {
  const rogue = await game.play(THIEF)
  const seller = await game.createPlayer()
  await minerals.offer(game, seller)
  const chance = async (label: string) => {
    await browseOffers(rogue, minerals.path, seller)
    await rogue.page.getByRole('button', { name: 'Ukradnij' }).click()
    await expect(rogue.page.getByRole('dialog')).toContainText(`Szansa: ${label}.`)
  }
  try {
    await setEvent(game, { name: 'eclipse', mainResets: 0 })
    await setEvent(game, { name: 'high_crime', mainResets: 0 })
    await chance('nikła szansa')
    await setEvent(game, { name: 'eclipse', mainResets: 1 })
    await chance('nie będzie łatwo')
    await setEvent(game, { name: 'high_crime', mainResets: 1 })
    await chance('nikła szansa')
    await rogue.set({ location: 'ardulith' })
    await chance('nie będzie łatwo')
  } finally {
    const { worldEvents } = game.schema
    await game.db.delete(worldEvents)
  }
})

test('reset wymazuje pamięć o kradzieżach i skraca pamięć o ucieczkach', async ({ game }) => {
  const rogue = await game.play(THIEF)
  const seller = await game.createPlayer()
  await minerals.offer(game, seller, { amount: 10 })
  await browseOffers(rogue, minerals.path, seller)
  await rogue.roll(1, 2)
  await rogue.act('Ukradnij', 'Kradniesz: Bryły węgla (1 sztuka)', { confirm: true })
  const { rogueEscapes, rogueOffences } = game.schema
  const offences = () => game.db.select().from(rogueOffences).where(eq(rogueOffences.rogueId, rogue.id))
  expect(await offences()).toHaveLength(1)
  await game.db.insert(rogueEscapes).values({ playerId: rogue.id, rememberedResets: 1, unservedResets: 3 })
  const memory = async () => {
    const [row] = await game.db.select().from(rogueEscapes).where(eq(rogueEscapes.playerId, rogue.id))
    return row?.rememberedResets
  }
  await game.reset('small')
  expect(await offences()).toEqual([])
  expect(await memory()).toBe(0)
  await game.reset('small')
  expect(await memory()).toBe(0)
  expect(await minerals.offers(game, seller)).toEqual([[9, 100]])

  await game.db.transaction((tx) => rogueHooks.resetPlayer!(tx, rogue.id, false))
  expect(await memory()).toBeUndefined()
})

test('restart postaci zostawia oferty, a wyczyszczenie konta je usuwa', async ({ game }) => {
  const hero = await game.play()
  const other = await game.createPlayer()
  for (const market of MARKETS) {
    await market.offer(game, hero, { amount: 3 })
    await market.offer(game, other)
  }
  const reset = (hard: boolean) => game.db.transaction((tx) => hooks.resetPlayer!(tx, hero.id, hard))
  await reset(false)
  await hero.goto(`${minerals.path}?sprzedawca=${hero.id}`)
  await expect(offerRows(hero)).toHaveCount(1)
  for (const market of MARKETS) expect(await market.offers(game, hero)).not.toEqual([])
  await reset(true)
  await hero.goto('/targowisko/moje-oferty')
  await expect(hero.page.getByText('Niczego teraz nie sprzedajesz.')).toBeVisible()
  for (const market of MARKETS) {
    expect(await market.offers(game, hero)).toEqual([])
    expect(await market.owned(game, hero)).toBe(0)
    expect(await market.offers(game, other)).not.toEqual([])
  }
})
