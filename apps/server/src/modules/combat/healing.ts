import { formatNumber } from '@orodlin/shared'
import { type Actor, tribeHasBuilding, tribeOf } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import type { Player } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { isAssassinated } from '../rogue/service.ts'

export const GOLD_PER_HP = 3
/** Klanowy felczer obniża cenę leczenia o połowę (wskrzeszenia nie dotyczy). */
const FELDSHER_DISCOUNT = 0.5
const RESURRECTION_PER_LEVEL = 75
/** Ułamek posiadanego doświadczenia, który zabiera powrót do żywych. */
const RESURRECTION_EXP_LOSS = 0.02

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
  if (await isAssassinated(actor.tx, actor.id)) {
    fail(
      'Dokonano na tobie udanego zamachu, więc niestety nie możesz zostać przywrócony do życia. ' +
        'Dusza złączy się z ciałem po najbliższym resecie.',
    )
  }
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
  const lost = Math.min(exp, Math.ceil(exp * RESURRECTION_EXP_LOSS))
  await actor.update({ hp: maxHp, exp: exp - lost })
  return `${risen}, ale ${actor.gendered('straciłeś', 'straciłaś')} [b]${formatNumber(lost)}[/b] Punktów Doświadczenia.`
}
