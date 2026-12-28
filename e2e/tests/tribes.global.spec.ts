import { addAstral } from '@orodlin/server/core/inventory'
import { ASTRAL_COMPONENT_KINDS, ASTRAL_MACHINE, type AstralComponentKind } from '@orodlin/shared'
import { desc, eq } from 'drizzle-orm'
import { expect, type Game, test } from '../support/fixtures.ts'
import { type Clan, foundClan } from '../support/tribes.ts'

async function giveComponents(game: Game, clan: Clan) {
  for (const kind of ASTRAL_COMPONENT_KINDS) {
    for (const [tier, amount] of ASTRAL_MACHINE.components[kind].entries()) {
      await addAstral(game.db, { tribeId: clan.id }, { kind, tier, piece: 0 }, amount + 1)
    }
  }
}

test('świątynia klanowa działa znów dopiero po głównym resecie', async ({ game }) => {
  const clan = await foundClan(game, { buildings: ['temple'] })
  const mage = await clan.join({ class: 'mage', intelligence: 30, willpower: 30 })
  await game.reset('small')
  await mage.set({ mana: 0 })
  await mage.goto('/moj-klan/swiatynia')
  await expect(mage.page.getByText('tylko raz dziennie!')).toBeVisible()

  await game.reset('main')
  await mage.set({ mana: 0 })
  await mage.page.reload()
  await mage.act('Przywróć punkty many', 'Przywróciłeś połowę')
  expect((await mage.row()).mana).toBe(30)
})

test('astralna machina rośnie przy głównym resecie i kończy wyścig klanów', async ({ game }) => {
  const { tribeAstral, astralPieces, updates, famousTribes } = game.schema
  const machine = async (clan: Clan) => {
    const [row] = await game.db.select().from(tribeAstral).where(eq(tribeAstral.tribeId, clan.id))
    return row!
  }
  await game.setSetting('astralTribeId', null)
  // Od miejsca na liście budujących zależy, ile składników pochłonie machina, więc budują tylko dwa klany.
  await game.db.delete(tribeAstral)
  const builders = await foundClan(game, { buildings: ['astralwarehouse'], leader: { energy: 60 } })
  const poorer = await foundClan(game, { buildings: ['astralwarehouse'] })
  await giveComponents(game, builders)
  await game.db.insert(tribeAstral).values([
    {
      tribeId: builders.id,
      machineReady: true,
      machineUsed: ASTRAL_MACHINE.energy - 150,
      machineDirected: 100,
    },
    // Pełna energia, ale klan oddał komponenty: machina czeka na nowe.
    { tribeId: poorer.id, machineUsed: ASTRAL_MACHINE.energy - 10, machineDirected: 10 },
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
  // Z komponentów machina pochłania tylko magiczne składniki.
  const left = await game.db.select().from(astralPieces).where(eq(astralPieces.tribeId, builders.id))
  for (const { kind, tier, amount } of left) {
    const needed = ASTRAL_MACHINE.components[kind as AstralComponentKind][tier]!
    expect(amount).toBe(kind === 'C' ? 1 : needed + 1)
  }
  const [news] = await game.db
    .select()
    .from(updates)
    .where(eq(updates.title, 'Astralna machina'))
    .orderBy(desc(updates.id))
    .limit(1)
  expect(news!.body).toContain(builders.name)
  const [fame] = await game.db.select().from(famousTribes).where(eq(famousTribes.name, builders.name))
  expect(fame).toMatchObject({ members: 1 })

  await giveComponents(game, poorer)
  await poorer.leader.goto('/moj-klan/magazyn-astralny')
  await expect(poorer.leader.section('Budowa astralnej machiny')).toContainText('została ona już wybudowana')
  await game.setSetting('astralTribeId', null)
})
