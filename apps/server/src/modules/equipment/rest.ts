import { phpRound } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { equippedItems, manaCapacity } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import type { Item, Player } from '../../core/schema.ts'

/** Jeden odpoczynek: tyle energii za pięć punktów magii na poziom postaci. */
export const REST_ENERGY = 0.1
const MANA_PER_LEVEL = 5

/** Ile many da się teraz odzyskać. Odpoczywającemu powiększa ją moc każdego pierścienia, nawet pierścienia siły. */
export function restProspects(player: Player, equipped: readonly Item[]) {
  const rings = equipped.filter((item) => item.type === 'ring').reduce((sum, ring) => sum + ring.power, 0)
  const max = manaCapacity(player, equipped, rings)
  return {
    max,
    missing: Math.max(0, phpRound(max - player.mana)),
    perRest: player.level * MANA_PER_LEVEL,
  }
}

/** Odpoczywa podaną liczbę razy. Odpoczynek ponad potrzebę też męczy. Zwraca odzyskaną manę. */
export async function rest(actor: Actor, times: number): Promise<{ gained: number; energy: number }> {
  const energy = times * REST_ENERGY
  if (actor.row.energy < energy) fail('Nie masz tyle energii!')
  actor.requireAlive('Nie możesz odzyskać punktów magii, ponieważ jesteś martwy.')
  const { max, missing, perRest } = restProspects(actor.row, await equippedItems(actor.tx, actor.id))
  const { mana } = actor.row
  const rested = missing ? phpRound(Math.min(mana + times * perRest, max)) : mana
  await actor.spendEnergy(energy)
  await actor.update({ mana: rested })
  return { gained: rested - mana, energy }
}
