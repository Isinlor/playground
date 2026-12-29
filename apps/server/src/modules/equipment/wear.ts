import { escapeBBCode, type ItemType } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { equippedItems } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { addItem, detached, itemSpec, ownItem, removeItem } from '../../core/inventory.ts'
import { permissionsOf } from '../../core/permissions.ts'
import { type Item, items, playerSpells, spells } from '../../core/schema.ts'
import { addArrows, countArrows, QUIVER, spareArrows, takeQuiver } from './arrows.ts'

type Slot = 'hand' | 'offhand' | 'body' | 'head' | 'legs' | 'rings'
const SLOT: Record<ItemType, Slot> = {
  weapon: 'hand',
  bow: 'hand',
  staff: 'hand',
  arrows: 'offhand',
  shield: 'offhand',
  armor: 'body',
  cape: 'body',
  helmet: 'head',
  legs: 'legs',
  ring: 'rings',
}
const MAX_RINGS = 2

async function hasBattleSpell(actor: Actor): Promise<boolean> {
  const [row] = await actor.tx
    .select({ id: spells.id })
    .from(playerSpells)
    .innerJoin(spells, eq(spells.id, playerSpells.spellId))
    .where(
      and(eq(playerSpells.playerId, actor.id), eq(playerSpells.equipped, true), eq(spells.kind, 'battle')),
    )
    .limit(1)
  return row !== undefined
}

async function assertWearable(actor: Actor, item: Item, inFight: boolean): Promise<void> {
  const { row } = actor
  if (row.class === 'barbarian' && (item.magic || item.type === 'ring')) {
    fail('Barbarzyńcy nie mogą korzystać z magicznych przedmiotów.')
  }
  if (item.minLevel > row.level) fail('Masz za niski poziom doświadczenia, aby władać tym przedmiotem.')
  if (inFight) return
  const isWeapon = item.type === 'weapon' || item.type === 'bow'
  if (row.class === 'mage' && isWeapon && (await hasBattleSpell(actor))) {
    fail(
      'Nie możesz założyć broni (miecza lub łuku), gdy używasz czaru bojowego! ' +
        'Aby użyć broni, dezaktywuj czar w swojej [url=/ksiega-czarow]Księdze Czarów[/url].',
    )
  }
}

/** Co trzeba zdjąć, żeby założyć nowy przedmiot; z dwóch pierścieni ten starszy. */
function displacedBy(item: Item, worn: Item[]): Item | undefined {
  const sameSlot = worn.filter((other) => SLOT[other.type] === SLOT[item.type])
  return item.type === 'ring' && sameSlot.length < MAX_RINGS ? undefined : sameSlot[0]
}

/** Przenosi założony przedmiot z powrotem do plecaka. */
async function putAway(actor: Actor, item: Item): Promise<void> {
  const spec = await removeItem(actor.tx, item)
  if (item.type === 'arrows') await addArrows(actor.tx, actor.id, spec, item.durability)
  else await addItem(actor.tx, { ownerId: actor.id }, spec)
}

/**
 * Zakłada przedmiot z plecaka; to, co zajmowało jego miejsce, wraca do plecaka.
 * Zwraca gotowy komunikat.
 */
export async function equipItem(actor: Actor, itemId: number, inFight = false): Promise<string> {
  const { tx, id } = actor
  const item = await ownItem(tx, id, itemId)
  if (item.place !== 'backpack') fail('Ten przedmiot nie znajduje się w Twoim plecaku.')
  await assertWearable(actor, item, inFight)
  const worn = (await equippedItems(tx, id)).sort((a, b) => a.id - b.id)
  const old = displacedBy(item, worn)
  let spec = itemSpec(item)
  if (item.type === 'arrows') spec = { ...spec, durability: await takeQuiver(tx, id, spec) }
  else {
    await removeItem(tx, item)
    if (item.amount > 1) spec = detached(spec)
  }
  if (old) await putAway(actor, old)
  await addItem(tx, { ownerId: id }, spec, { place: 'equipped' })
  return `${actor.gendered('Założyłeś', 'Założyłaś')} przedmiot: [b]${escapeBBCode(item.name)}[/b].`
}

/** Tego miecza używa w walce tylko bohater ery, choć na co dzień nosi go każdy, kto go zdobędzie. */
const HERO_SWORD = 'Miecz Orodlinu'
/**
 * Zmiana broni albo kołczanu w walce. Jest surowsza niż na stronie ekwipunku: tarcza wyklucza broń dwuręczną, strzały
 * wymagają łuku i pustego kołczanu, a z mieczem w ręku wracają do plecaka.
 */
export async function rearm(actor: Actor, itemId: number): Promise<string> {
  const { tx, id } = actor
  const item = await ownItem(tx, id, itemId, 'backpack')
  const worn = await equippedItems(tx, id)
  const find = (type: ItemType) => worn.find((other) => other.type === type)
  if (item.name === HERO_SWORD && !(await permissionsOf(tx, id)).has('heroStuff')) {
    fail('Nie możesz używać tego przedmiotu, ponieważ nie jesteś bohaterem!')
  }
  if (item.twoHanded && find('shield')) {
    fail('Nie możesz używać broni dwuręcznej, ponieważ masz założoną tarczę!')
  }
  if (item.type === 'arrows') {
    if (!find('bow')) fail('Nie możesz używać strzał, ponieważ nie masz założonego łuku!')
    if (find('arrows')) fail('W trakcie walki napełnisz tylko pusty kołczan.')
  }
  const message = await equipItem(actor, itemId, true)
  const quiver = find('arrows')
  if (item.type === 'weapon' && quiver) await putAway(actor, quiver)
  return message
}

export async function takeOffItem(actor: Actor, itemId: number): Promise<void> {
  const item = await ownItem(actor.tx, actor.id, itemId)
  if (item.place !== 'equipped') {
    fail('Tego przedmiotu nie można zdjąć z jednego bardzo ważnego powodu - nie masz go założonego!')
  }
  await putAway(actor, item)
}

/** Uzupełnia założony kołczan identycznymi strzałami z plecaka. */
export async function fillQuiver(actor: Actor): Promise<void> {
  const { tx, id } = actor
  const quiver = (await equippedItems(tx, id)).find((item) => item.type === 'arrows')
  if (!quiver) return fail('Nie masz założonego kołczanu!')
  if (quiver.durability >= QUIVER) fail('Nie musisz uzupełniać kołczanu!')
  const spare = countArrows(await spareArrows(tx, id, quiver))
  if (!spare) fail('Nie masz takich strzał w plecaku!')
  const moved = Math.min(QUIVER - quiver.durability, spare)
  await tx
    .update(items)
    .set({ durability: quiver.durability + moved })
    .where(eq(items.id, quiver.id))
  await addArrows(tx, id, itemSpec(quiver), -moved)
}
