import { playerTag, plural } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { addLog } from '../../core/log.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { imprison } from '../../core/world.ts'
import type { Tx } from '../../db/client.ts'
import { rogueEscapes } from './schema.ts'

/**
 * Osadza przyłapanego łotrzyka w lochach i zwraca długość wyroku w resetach.
 * Niedawnemu uciekinierowi dolicza resety, których wtedy nie odsiedział.
 */
export async function jailRogue(
  tx: Tx,
  actor: Actor,
  sentence: { verdict: string; duration: number; bail: number },
): Promise<number> {
  const [record] = await tx.select().from(rogueEscapes).where(eq(rogueEscapes.playerId, actor.id))
  const penalty = record && record.rememberedResets > 0 ? record.unservedResets + 1 : 0
  const duration = sentence.duration + penalty
  await imprison(tx, actor, { ...sentence, duration, baseDuration: sentence.duration, canEscape: true })
  return duration
}

export interface Arrest {
  verdict: string
  /** Za co: „za szpiegostwo”, „za skrytobójstwo”. */
  charge: string
  /** Wyrok w resetach. */
  duration: number
  bail: number
  /** Komunikat dla schwytanego. */
  message: string
  victimId: number
  /** Wpis w dzienniku ofiary; dostaje odnośnik do łotrzyka. */
  notice: (rogue: string) => string
}
/** Nieudane przestępstwo: łotrzyk trafia do lochów, a ofiara dowiaduje się, kto to był (dawne `go2jail`). */
export async function arrestRogue(actor: Actor, arrest: Arrest): Promise<ActionResult> {
  const { verdict, charge, bail, message, victimId, notice } = arrest
  const duration = await jailRogue(actor.tx, actor, { verdict, duration: arrest.duration, bail })
  const term = `${duration} ${plural(duration, 'reset', 'resety', 'resetów')}`
  await actor.log(
    `Zostałeś wtrącony do więzienia na ${term} za ${charge}. Możesz wyjść z więzienia za kaucją: ${bail}.`,
    'jail',
  )
  await addLog(actor.tx, victimId, notice(playerTag(actor)), 'rogue')
  return done(message, { tone: 'danger', goto: '/lochy' })
}

/** Czego uczy wpadka w celi. */
const CELLMATE_LESSON = 0.001
/** Kto wpadnie, siedząc już w lochach, nie dostaje nowego wyroku, tylko łomot. */
export async function beatUpRogue(actor: Actor, victimId: number): Promise<ActionResult> {
  await actor.raise('robbery', CELLMATE_LESSON)
  await actor.update({ hp: 0 })
  await addLog(
    actor.tx,
    victimId,
    `Kiedy siedziałeś sobie spokojnie w celi, poczułeś nagle, że Twój współokator grzebie Ci przy sakiewce. To ${playerTag(actor)}!`,
    'rogue',
  )
  return done('Niestety, nie udało Ci się. Dostałeś za to porządny łomot.', { tone: 'danger' })
}
