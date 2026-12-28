import { eq, gt, lte, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { players } from '../../core/schema.ts'
import { content, syncIdentity } from '../../core/seed.ts'
import { type CoreSpecies, coreSpecies, cores } from './schema.ts'

export const hooks: ModuleHooks = {
  async seed(tx) {
    await tx.insert(coreSpecies).values(await content<CoreSpecies>('core-species'))
    await syncIdentity(tx, 'core_species')
  },
  async every(tx) {
    await tx.update(cores).set({ fights: 0 }).where(gt(cores.fights, 0))
  },
  async daily(tx) {
    await tx.update(cores).set({ age: sql`${cores.age} + 1`, rest: sql`greatest(${cores.rest} - 1, 0)` })
    // Martwe chowańce ożywają, ale tracą miejsce na arenie i na rynku.
    await tx
      .update(cores)
      .set({
        hp: cores.maxHp,
        status: sql`case when ${cores.status} = 'outpost' then ${cores.status} else 'idle' end`,
        price: null,
      })
      .where(lte(cores.hp, 0))
  },
  async resetPlayer(tx, playerId) {
    await tx.delete(cores).where(eq(cores.ownerId, playerId))
    await tx.update(players).set({ corePass: false }).where(eq(players.id, playerId))
  },
  async newEra(tx) {
    await tx.delete(cores)
  },
}
