import type { Actor } from '../../core/actor.ts'
import { rng } from '../../core/rng.ts'
import { content } from '../../core/seed.ts'

/** Przygniecenie drzewem albo skałą rani tylko w połowie przypadków. */
const MAX_ROLL = 30
const MAX_HURT = 15

/** Obrażenia z jednego wypadku; 0, gdy udało się uskoczyć. */
export function accidentDamage(): number {
  const roll = rng.int(1, MAX_ROLL)
  return roll > MAX_HURT ? 0 : roll
}

/** Zużywa błogosławieństwo zdrowia i zwraca, ile obrażeń przyjmie na siebie. */
export async function healthShield(actor: Actor): Promise<number> {
  if (actor.row.blessing !== 'hp') return 0
  const shield = actor.row.blessingValue
  await actor.update({ blessing: null, blessingValue: 0 })
  return shield
}

interface FatalAccident {
  place: 'forest' | 'mountains'
  text: string
}
export async function fatalAccident(place: FatalAccident['place']): Promise<string> {
  const stories = (await content<FatalAccident>('fatal-accidents')).filter((story) => story.place === place)
  return rng.pick(stories).text
}
