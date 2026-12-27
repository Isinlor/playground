import { escapeBBCode, type ItemType } from '@orodlin/shared'
import { and, eq, isNull } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { equippedItems } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { addItem, itemSpec, ownItem, removeItem } from '../../core/inventory.ts'
import { permissionsOf } from '../../core/permissions.ts'
import { type Item, items } from '../../core/schema.ts'

export { addArrows, QUIVER } from './arrows.ts'

/** Tyle strzał mieści kołczan. */
export const QUIVER_SIZE = 35
const MAX_RINGS = 2
/** Artefakty z portalu, których może używać tylko bohater. */
const ARTEFACTS = ['miecz orodlinu', 'zbroja światła', 'różdżka potęgi', 'szata pierwszych']
/** Przedrostek „Magiczny” albo „Zatruty” nie robi z artefaktu zwykłej broni. */
const isArtefact = ({ name }: Item) => ARTEFACTS.some((artefact) => name.toLowerCase().endsWith(artefact))

/** Co trzeba odłożyć do plecaka, żeby założyć przedmiot danego rodzaju. */
const REPLACES: Record<Exclude<ItemType, 'ring'>, readonly ItemType[]> = {
  weapon: ['weapon', 'bow', 'staff', 'arrows'],
  bow: ['weapon', 'bow', 'staff'],
  staff: ['weapon', 'bow', 'staff', 'arrows'],
  arrows: ['arrows'],
  armor: ['armor', 'cape'],
  cape: ['armor', 'cape'],
  helmet: ['helmet'],
  legs: ['legs'],
  shield: ['shield'],
}

/** Odkłada założony przedmiot do plecaka. Strzały dosypuje do takiego samego pęku. */
export async function stowItem(actor: Actor, item: Item): Promise<void> {
  const spec = await removeItem(actor.tx, item, item.amount)
  if (item.type !== 'arrows') {
    await addItem(actor.tx, { ownerId: actor.id }, spec, { amount: item.amount })
    return
  }
  const [bundle] = await actor.tx
    .select()
    .from(items)
    .where(
      and(
        eq(items.ownerId, actor.id),
        eq(items.place, 'backpack'),
        eq(items.type, 'arrows'),
        eq(items.name, item.name),
        eq(items.power, item.power),
        eq(items.poison, item.poison),
        item.poisonKind ? eq(items.poisonKind, item.poisonKind) : isNull(items.poisonKind),
        eq(items.amount, 1),
      ),
    )
    .limit(1)
    .for('update')
  if (bundle) {
    const count = bundle.durability + item.durability
    await actor.tx
      .update(items)
      .set({ durability: count, maxDurability: count })
      .where(eq(items.id, bundle.id))
  } else {
    await addItem(actor.tx, { ownerId: actor.id }, { ...spec, maxDurability: item.durability })
  }
}

async function checkEquip(actor: Actor, item: Item, equipped: readonly Item[]): Promise<void> {
  const { class: characterClass, level } = actor.row
  if (level < item.minLevel) fail('Nie masz odpowiednio wysokiego poziomu!')
  if (characterClass === 'barbarian' && (item.magic || (item.type === 'ring' && item.power))) {
    fail('Nie możesz używać magicznych przedmiotów, ponieważ jesteś barbarzyńcą!')
  }
  if (characterClass !== 'mage' && (item.type === 'staff' || item.type === 'cape')) {
    fail('Tylko mag może używać tego typu przedmiotów!')
  }
  if (isArtefact(item) && !(await permissionsOf(actor.tx, actor.id)).has('heroStuff')) {
    fail('Nie możesz używać tego przedmiotu, ponieważ nie jesteś bohaterem!')
  }
  if (item.type === 'shield' && equipped.some(({ twoHanded }) => twoHanded)) {
    fail('Nie możesz założyć tarczy, ponieważ używasz broni dwuręcznej!')
  }
  if (item.twoHanded && equipped.some(({ type }) => type === 'shield')) {
    fail('Nie możesz używać broni dwuręcznej, ponieważ masz założoną tarczę!')
  }
  if (item.type === 'arrows' && !equipped.some(({ type }) => type === 'bow')) {
    fail('Nie możesz używać strzał, ponieważ nie masz założonego łuku!')
  }
}

/**
 * Zakłada przedmiot z plecaka, odkładając to, co zajmuje jego miejsce. Zwraca komunikat (BBCode).
 * Z większego pęku strzał do kołczanu trafia tylko tyle, ile się w nim mieści.
 */
export async function equipItem(actor: Actor, itemId: number): Promise<string> {
  const item = await ownItem(actor.tx, actor.id, itemId, 'backpack')
  const equipped = await equippedItems(actor.tx, actor.id)
  await checkEquip(actor, item, equipped)

  const spec = await removeItem(actor.tx, item)
  const taken = item.type === 'arrows' ? Math.min(item.durability, QUIVER_SIZE) : item.durability
  if (item.type === 'arrows' && item.durability > taken) {
    const left = item.durability - taken
    await addItem(actor.tx, { ownerId: actor.id }, { ...spec, durability: left, maxDurability: left })
  }
  const rings = equipped.filter(({ type }) => type === 'ring')
  const replaced =
    item.type === 'ring'
      ? rings.slice(0, Math.max(0, rings.length - MAX_RINGS + 1))
      : equipped.filter(({ type }) => REPLACES[item.type as Exclude<ItemType, 'ring'>].includes(type))
  for (const old of replaced) await stowItem(actor, old)
  await addItem(
    actor.tx,
    { ownerId: actor.id },
    { ...itemSpec(item), durability: taken, ...(item.type === 'arrows' && { maxDurability: taken }) },
    { place: 'equipped' },
  )
  return `${actor.gendered('Wziąłeś', 'Wzięłaś')} [b]${escapeBBCode(item.name)}[/b].`
}
