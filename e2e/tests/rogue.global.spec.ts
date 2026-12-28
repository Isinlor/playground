import { PLACES } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { giveCore } from '../support/cores.ts'
import { expect, test } from '../support/fixtures.ts'
import { buildOutpost } from '../support/outposts.ts'
import { escapesOf, offencesOf, ROGUE, visit } from '../support/rogue.ts'

test('reset uwalnia duszę ofiary zamachu, więc uzdrowiciel znów może pomóc', async ({ game }) => {
  const victim = await game.play({ level: 11, age: 10, gold: 100_000 })
  const rogue = await game.play(ROGUE)
  await visit(rogue, victim)
  await rogue.roll(1, 0, 5)
  await rogue.act('Zabij', 'Na skrytobójstwo zużyłeś energii: 6,5', { confirm: true })
  await victim.goto(PLACES.hospital.path)
  await victim.act('Wskrześ mnie', 'Dokonano na tobie udanego zamachu')

  await game.reset('small')
  expect(await offencesOf(game, rogue, victim)).toEqual([])
  expect((await victim.row()).hp).toBeGreaterThan(0)
  // Kolejna śmierć jest już zwyczajna.
  await victim.set({ hp: 0 })
  await victim.goto(PLACES.hospital.path)
  await victim.act('Wskrześ mnie', 'Zostałeś wskrzeszony')
  expect((await victim.row()).hp).toBeGreaterThan(0)
})

test('nowe życie postaci zaciera ślady jej przestępstw i przestępstw przeciwko niej', async ({ game }) => {
  const { resetCharacter } = await import('@orodlin/server/modules/account/service')
  const { outpostBeasts, rogueEscapes, rogueKnownBeasts, rogueOffences } = game.schema
  const [rogue, victim, accomplice] = [
    await game.createPlayer(ROGUE),
    await game.createPlayer(),
    await game.createPlayer(ROGUE),
  ]
  await buildOutpost(game, victim.id, { size: 20 })
  const core = await giveCore(game, victim, { status: 'outpost' })
  const [beast] = await game.db
    .insert(outpostBeasts)
    .values({ playerId: victim.id, coreId: core.id, name: 'Wilk', attack: 1, defence: 1, morale: 3 })
    .returning()
  await game.db.insert(rogueEscapes).values({ playerId: rogue.id, attempts: 2 })
  await game.db.insert(rogueKnownBeasts).values({ rogueId: rogue.id, beastId: beast!.id })
  await game.db.insert(rogueOffences).values([
    { rogueId: rogue.id, kind: 'player_theft', targetId: victim.id },
    { rogueId: accomplice.id, kind: 'player_theft', targetId: victim.id },
    // Klan o tym samym numerze co ofiara to zupełnie inny cel.
    { rogueId: accomplice.id, kind: 'tribe_theft', targetId: victim.id },
  ])
  const reset = (id: number) => game.db.transaction((tx) => resetCharacter(tx, id, { hard: false }))

  await reset(rogue.id)
  expect(await escapesOf(game, rogue)).toBeUndefined()
  expect(await offencesOf(game, rogue, victim)).toEqual([])
  expect(await game.db.$count(rogueKnownBeasts, eq(rogueKnownBeasts.rogueId, rogue.id))).toBe(0)
  expect(await offencesOf(game, accomplice, victim)).toHaveLength(2)

  await reset(victim.id)
  expect(await offencesOf(game, accomplice, victim)).toEqual([['tribe_theft', 1]])
})
