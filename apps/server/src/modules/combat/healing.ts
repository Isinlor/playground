import { escapeBBCode, formatNumber, POISON_KINDS, type PoisonKind } from '@orodlin/shared'
import { type Actor, tribeHasBuilding, tribeOf } from '../../core/actor.ts'
import { equippedItems, maxManaOf } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { ownPotion, removePotion } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import type { Player, Potion } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { isAssassinated } from '../rogue/service.ts'

export const GOLD_PER_HP = 3
/** Klanowy felczer obniża cenę leczenia o połowę (wskrzeszenia nie dotyczy). */
const FELDSHER_DISCOUNT = 0.5
const RESURRECTION_PER_LEVEL = 75
/** Ułamek posiadanego doświadczenia, który zabiera powrót do żywych. */
const RESURRECTION_EXP_LOSS = 0.02
/** Resety, przez które działa mikstura wskrzeszenia. */
const RESURRECTION_CHARM_RESETS = 3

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

// --- mikstury ----------------------------------------------------------------------------
/** Tania mikstura „(K)” działa w połowie przypadków, a raz na sto okazuje się trucizną. */
const isDubious = (potion: Potion) => potion.name.includes('(K)')
const ANTIDOTE_COLUMNS = {
  dynallca: 'antidoteDynallca',
  nutari: 'antidoteNutari',
  illani: 'antidoteIllani',
} as const satisfies Record<PoisonKind, keyof Player>
const HERB_LABELS: Record<PoisonKind, string> = { dynallca: 'Dynallca', nutari: 'Nutari', illani: 'Illani' }

/** Działanie mikstury; zwraca opis skutku. */
async function applyPotion(actor: Actor, potion: Potion): Promise<string> {
  const { hp, maxHp, mana } = actor.row
  const regained = actor.gendered('odzyskałeś', 'odzyskałaś')
  const gained = actor.gendered('zdobyłeś', 'zdobyłaś')
  if (potion.type === 'healing') {
    const next = Math.max(hp, Math.min(maxHp, hp + potion.power))
    await actor.update({ hp: next })
    return next === maxHp
      ? `${regained} wszystkie punkty życia`
      : `${regained} [b]${next - hp}[/b] punktów życia`
  }
  if (potion.type === 'mana') {
    const maxMana = maxManaOf(actor.row, await equippedItems(actor.tx, actor.id))
    const next = Math.min(maxMana, mana + potion.power)
    await actor.update({ mana: next })
    return next === maxMana
      ? `${regained} wszystkie punkty magii`
      : `${regained} [b]${next - mana}[/b] punktów magii`
  }
  const name = potion.name.toLowerCase()
  const kind = POISON_KINDS.find((herb) => name.includes(herb))
  if (kind) {
    await actor.update({ [ANTIDOTE_COLUMNS[kind]]: Math.max(1, potion.power) })
    return `${gained} czasową odporność na truciznę z ${HERB_LABELS[kind]}`
  }
  await actor.update({ resurrectionCharm: RESURRECTION_CHARM_RESETS })
  return `${gained} czasową możliwość wskrzeszenia bez utraty Punktów Doświadczenia`
}

async function checkPotion(actor: Actor, potion: Potion): Promise<void> {
  if (potion.type === 'poison') fail('Trucizną można zatruć broń, ale lepiej jej nie pić!')
  if (potion.type === 'healing') {
    if (!actor.alive) fail('Uzdrowiciel musi cię najpierw wskrzesić, mikstura nie wystarczy!')
    if (actor.row.hp >= actor.row.maxHp) fail('Nie musisz się leczyć!')
  }
  if (potion.type === 'mana') {
    const maxMana = maxManaOf(actor.row, await equippedItems(actor.tx, actor.id))
    if (actor.row.mana >= maxMana) fail('Nie musisz regenerować punktów magii!')
  }
}

/** Wypija jedną miksturę z plecaka (w ekwipunku lub w trakcie walki). Zwraca komunikat (BBCode). */
export async function drinkPotion(actor: Actor, potionId: number): Promise<string> {
  const potion = await ownPotion(actor.tx, actor.id, potionId)
  await checkPotion(actor, potion)
  await removePotion(actor.tx, potion)
  const drunk = `${actor.gendered('Wypiłeś', 'Wypiłaś')} [b]${escapeBBCode(potion.name)}[/b]`
  if (isDubious(potion)) {
    const roll = rng.int(0, 100)
    if (roll === 1) {
      await actor.update({ hp: 0 })
      return (
        'Po wypiciu mikstury świat wiruje ci przed oczami. Napój okazał się trucizną! Przez krótką chwilę ' +
        'próbujesz walczyć z ogarniającą cię ciemnością, lecz twój organizm nie wytrzymuje tej walki. ' +
        'Bez życia padasz na ziemię.'
      )
    }
    if (roll <= 50) return `${drunk} i… nic się nie stało. Okazało się, że mikstura nie zadziałała.`
  }
  return `${drunk} i ${await applyPotion(actor, potion)}.`
}
