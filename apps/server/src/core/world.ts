import type { Location, WorldEvent } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import type { Executor, Tx } from '../db/client.ts'
import type { Actor } from './actor.ts'
import { encounters, jailSentences, worldEvents } from './schema.ts'

/** Siła działania zdarzeń świata (mnożnik używany przez poszczególne mechaniki). */
export const EVENT_STRENGTH: Record<WorldEvent, number> = {
  fire_in_forest: 0.8, // 80% drewna
  trees_on_ground: 1.5, // 150% drewna
  cave_in: 0.8, // 80% urobku
  rich_mine: 1.5, // 150% urobku
  magic_breakthrough: 2, // premia maga: siła × poziom
  antimagic_field: 2, // mnożnik szansy na nieudany czar
  eclipse: 2, // mnożnik szansy akcji łotrzyka
  high_crime: 0.5, // mnożnik szansy na kradzież
  // Dwa ostatnie w PHP tylko ogłaszano: walka ich nie odczytuje, więc nic nie zmieniają.
  blood_frenzy: 2,
  rusty_weapons: 2,
}

export interface ActiveEvent {
  /** Trwa faza główna / faza „echa”. */
  main: boolean
  after: boolean
  strength: number
  location: Location | null
  detail: string | null
}

export async function activeEvent(tx: Executor, name: WorldEvent): Promise<ActiveEvent | null> {
  const [row] = await tx.select().from(worldEvents).where(eq(worldEvents.name, name))
  if (!row || (row.mainResets <= 0 && row.afterResets <= 0)) return null
  return {
    main: row.mainResets > 0,
    after: row.afterResets > 0,
    strength: EVENT_STRENGTH[name],
    location: row.location,
    detail: row.detail,
  }
}

/** Osadza gracza w lochach. Kolejny wyrok dodaje się do trwającego. */
export async function imprison(
  tx: Tx,
  actor: Actor,
  sentence: { verdict: string; duration: number; bail: number; canEscape?: boolean },
): Promise<void> {
  const returnTo: Location =
    actor.row.location === 'mountains' || actor.row.location === 'ardulith' ? 'ardulith' : 'altara'
  const [current] = await tx.select().from(jailSentences).where(eq(jailSentences.playerId, actor.id))
  if (current) {
    await tx
      .update(jailSentences)
      .set({
        verdict: sentence.verdict,
        duration: current.duration + sentence.duration,
        baseDuration: current.baseDuration + sentence.duration,
        bail: current.bail + sentence.bail,
        canEscape: sentence.canEscape ?? current.canEscape,
      })
      .where(eq(jailSentences.playerId, actor.id))
  } else {
    await tx.insert(jailSentences).values({
      playerId: actor.id,
      verdict: sentence.verdict,
      duration: sentence.duration,
      baseDuration: sentence.duration,
      bail: sentence.bail,
      canEscape: sentence.canEscape ?? false,
      returnTo,
    })
  }
  await endEncounter(tx, actor.id)
  await actor.update({ location: 'jail' })
}

export async function releaseFromJail(tx: Tx, actor: Actor): Promise<void> {
  const [row] = await tx.delete(jailSentences).where(eq(jailSentences.playerId, actor.id)).returning()
  await actor.update({ location: row?.returnTo ?? 'altara' })
}

// --- przebiegi (walka turowa, wędrówka, zadanie) ---------------------------------
export type Encounter = typeof encounters.$inferSelect

export async function getEncounter(tx: Executor, playerId: number): Promise<Encounter | null> {
  const [row] = await tx.select().from(encounters).where(eq(encounters.playerId, playerId))
  return row ?? null
}
export async function saveEncounter(
  tx: Executor,
  playerId: number,
  encounter: { kind: string; path: string; state: unknown },
): Promise<void> {
  await tx
    .insert(encounters)
    .values({ playerId, ...encounter })
    .onConflictDoUpdate({ target: encounters.playerId, set: encounter })
}
export async function endEncounter(tx: Executor, playerId: number): Promise<void> {
  await tx.delete(encounters).where(eq(encounters.playerId, playerId))
}
