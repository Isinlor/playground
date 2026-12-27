import { tribeHasBuilding, tribeOf } from '../../core/actor.ts'
import type { Player } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'

const GOLD_PER_HP = 3
const RESURRECTION_PER_LEVEL = 75

/** Cena wizyty u uzdrowiciela: leczenie albo wskrzeszenie. Klanowy felczer obniża ją o połowę. */
export async function healingCost(tx: Executor, player: Player): Promise<number> {
  if (player.hp <= 0) return RESURRECTION_PER_LEVEL * player.level
  const cost = Math.max((player.maxHp - player.hp) * GOLD_PER_HP, 0)
  const tribeId = await tribeOf(tx, player.id)
  return tribeId !== null && (await tribeHasBuilding(tx, tribeId, 'feldsher')) ? Math.ceil(cost / 2) : cost
}
