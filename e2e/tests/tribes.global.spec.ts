import { addAstral } from '@orodlin/server/core/inventory'
import { ASTRAL_COMPONENT_KINDS, ASTRAL_MACHINE } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { expect, type Game, test } from '../support/fixtures.ts'
import { type Clan, foundClan } from '../support/tribes.ts'

async function giveComponents(game: Game, clan: Clan) {
  for (const kind of ASTRAL_COMPONENT_KINDS) {
    for (const [tier, amount] of ASTRAL_MACHINE.components[kind].entries()) {
      await addAstral(game.db, { tribeId: clan.id }, { kind, tier, piece: 0 }, amount + 1)
    }
  }
}

test('wyrok karczemny skraca się co reset, a świątynia działa znów po głównym', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['tribechat', 'temple'] })
  const rowdy = await clan.join({ class: 'mage', intelligence: 30, willpower: 30 })
  const { tribeChatBans } = game.schema
  await game.db
    .insert(tribeChatBans)
    .values({ tribeId: clan.id, playerId: rowdy.id, resetsLeft: 2, reason: 'Hałas' })
  await game.reset('small')
  await rowdy.goto('/moj-klan/karczma')
  await expect(rowdy.page.getByRole('main').getByRole('alert')).toContainText('Pozostało resetów: 1')
  await rowdy.goto('/moj-klan/swiatynia')
  await rowdy.set({ mana: 0 })
  await rowdy.page.reload()
  await expect(rowdy.page.getByText('tylko raz dziennie!')).toBeVisible()

  await game.reset('main')
  await rowdy.goto('/moj-klan/karczma')
  await expect(rowdy.page.getByLabel('Wiadomość', { exact: true })).toBeVisible()
  await rowdy.set({ mana: 0 })
  await rowdy.goto('/moj-klan/swiatynia')
  await rowdy.act('Przywróć punkty many', 'Przywróciłeś połowę')
  expect((await rowdy.row()).mana).toBe(30)
})

test('astralna machina rośnie przy głównym resecie i kończy wyścig klanów', async ({ game }) => {
  const { tribeAstral, astralPieces, newsUpdates, hallOfFame } = game.schema
  const machine = async (clan: Clan) => {
    const [row] = await game.db.select().from(tribeAstral).where(eq(tribeAstral.tribeId, clan.id))
    return row!
  }
  const builders = await foundClan(game, { buildings: ['astralwarehouse'], leader: { energy: 60 } })
  const robbed = await foundClan(game, { buildings: ['astralwarehouse'] })
  await giveComponents(game, builders)
  await game.db.insert(tribeAstral).values([
    { tribeId: builders.id, machineUsed: ASTRAL_MACHINE.energy - 150, machineDirected: 100 },
    // Pełna energia, ale ktoś ukradł komponenty: machina czeka na nowe.
    { tribeId: robbed.id, machineUsed: ASTRAL_MACHINE.energy - 10, machineDirected: 10 },
  ])
  await game.reset('small')
  expect(await machine(builders)).toMatchObject({ machineDirected: 100 })
  await game.reset('main')
  expect(await machine(builders)).toMatchObject({
    machineUsed: ASTRAL_MACHINE.energy - 50,
    machineDirected: 0,
  })
  expect(await game.getSetting('astralTribeId')).toBeNull()

  await game.db.update(tribeAstral).set({ machineDirected: 50 }).where(eq(tribeAstral.tribeId, builders.id))
  await game.reset('main')
  expect(await game.getSetting('astralTribeId')).toBe(builders.id)
  const left = await game.db.select().from(astralPieces).where(eq(astralPieces.tribeId, builders.id))
  expect(left.every((piece) => piece.amount === 1)).toBe(true)
  const [news] = await game.db.select().from(newsUpdates).where(eq(newsUpdates.title, 'Astralna machina'))
  expect(news!.body).toContain(builders.name)
  const [fame] = await game.db.select().from(hallOfFame).where(eq(hallOfFame.name, builders.name))
  expect(fame).toMatchObject({ type: 'T' })

  await giveComponents(game, robbed)
  await robbed.leader.goto('/moj-klan/magazyn-astralny')
  await expect(robbed.leader.section('Budowa astralnej machiny')).toContainText('została ona już wybudowana')
  await game.setSetting('astralTribeId', null)
})
