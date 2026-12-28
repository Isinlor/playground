import { formatNumber } from '@orodlin/shared'
import { type Actor, tribeHasBuilding, tribeOf } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import type { Player } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'

export const GOLD_PER_HP = 3
/** Klanowy felczer obniża cenę leczenia o połowę (wskrzeszenia nie dotyczy). */
const FELDSHER_DISCOUNT = 0.5
const RESURRECTION_PER_LEVEL = 75
/** Tyle doświadczenia zabiera powrót do żywych: 2% liczone od każdej rozpoczętej setki. */
const resurrectionLoss = (exp: number): number => Math.min(exp, 2 * Math.ceil(exp / 100))

/** Cena wyleczenia jednego punktu życia. */
export async function pricePerHp(tx: Executor, playerId: number): Promise<number> {
  const tribeId = await tribeOf(tx, playerId)
  const discounted = tribeId !== null && (await tribeHasBuilding(tx, tribeId, 'feldsher'))
  return GOLD_PER_HP * (discounted ? FELDSHER_DISCOUNT : 1)
}

/** Cena wizyty u uzdrowiciela: pełne leczenie albo wskrzeszenie. */
export async function healingCost(tx: Executor, player: Player): Promise<number> {
  if (player.hp <= 0) return RESURRECTION_PER_LEVEL * player.level
  return Math.ceil(Math.max(player.maxHp - player.hp, 0) * (await pricePerHp(tx, player.id)))
}

/**
 * Wskrzesza gracza za złoto. Bez działającej mikstury wskrzeszenia traci on 2% doświadczenia.
 * Zwraca komunikat.
 */
export async function resurrect(actor: Actor): Promise<string> {
  if (actor.alive) fail('Nie potrzebujesz wskrzeszenia!')
  const price = await healingCost(actor.tx, actor.row)
  await actor.pay(
    price,
    `Nie możesz zostać wskrzeszony. Potrzebujesz [b]${formatNumber(price)}[/b] sztuk złota.`,
  )
  const { exp, maxHp, resurrectionCharm } = actor.row
  const risen = actor.gendered('Zostałeś wskrzeszony', 'Zostałaś wskrzeszona')
  if (resurrectionCharm > 0) {
    await actor.update({ hp: maxHp, resurrectionCharm: 0 })
    return `${risen} bez utraty Punktów Doświadczenia.`
  }
  const lost = resurrectionLoss(exp)
  await actor.update({ hp: maxHp, exp: exp - lost })
  return `${risen}, ale ${actor.gendered('straciłeś', 'straciłaś')} [b]${formatNumber(lost)}[/b] Punktów Doświadczenia.`
}
