import { eq } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

test('reset odlicza zakazy, gasi zaproszenia i zamyka kaplicę po ślubie', async ({ game }) => {
  const { chapelBans, chapelInvitations, marriages } = game.schema
  const [groom, bride] = [await game.createPlayer(), await game.createPlayer({ gender: 'female' })]
  await game.db.insert(chapelBans).values({ playerId: groom.id, resets: 2 }).onConflictDoNothing()
  await game.db.insert(chapelInvitations).values({ playerId: bride.id, resets: 1 }).onConflictDoNothing()
  const [couple] = await game.db
    .insert(marriages)
    .values({ proposerId: groom.id, partnerId: bride.id, confirmedAt: new Date() })
    .returning()
  await game.setSetting('currentMarriage', couple!.id)
  const bans = () => game.db.select().from(chapelBans).where(eq(chapelBans.playerId, groom.id))

  await game.reset('small')
  expect((await bans())[0]!.resets).toBe(1)
  expect(
    await game.db.select().from(chapelInvitations).where(eq(chapelInvitations.playerId, bride.id)),
  ).toHaveLength(0)
  // Dopóki ślub się nie odbył, kaplica czeka na parę.
  expect(await game.getSetting('currentMarriage')).toBe(couple!.id)

  await game.db.update(marriages).set({ marriedAt: new Date() }).where(eq(marriages.id, couple!.id))
  await game.reset('small')
  expect(await bans()).toHaveLength(0)
  expect(await game.getSetting('currentMarriage')).toBeNull()
})
