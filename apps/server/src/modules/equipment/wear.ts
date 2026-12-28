import { escapeBBCode, type ItemType } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { equippedItems } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { addItem, itemSpec, ownItem, removeItem } from '../../core/inventory.ts'
import { permissionsOf } from '../../core/permissions.ts'
import { type Item, items, playerSpells, spells } from '../../core/schema.ts'
import { addArrows, QUIVER, spareArrows } from './arrows.ts'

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

/** Artefakty z portalu, których może używać tylko bohater ery. */
const HERO_ARTIFACTS: readonly string[] = [
  'Miecz Orodlinu',
  /** Dawna nazwa tego samego miecza. */
  'Miecz Vallheru',
  'Zbroja Światła',
  'Różdżka Potęgi',
  'Szata Pierwszych',
]
/** Przedrostek „Magiczny” albo „Zatruty” nie robi z artefaktu zwykłej broni. */
const isHeroArtifact = (name: string) =>
  HERO_ARTIFACTS.some((artifact) => name.toLowerCase().endsWith(artifact.toLowerCase()))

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

async function assertWearable(actor: Actor, item: Item, worn: Item[]): Promise<void> {
  const { row } = actor
  const { type } = item
  if (item.minLevel > row.level) fail('Masz za niski poziom doświadczenia, aby władać tym przedmiotem.')
  if (row.class === 'barbarian' && (item.magic || type === 'ring')) {
    fail('Barbarzyńcy nie mogą korzystać z magicznych przedmiotów.')
  }
  if ((type === 'staff' || type === 'cape') && row.class !== 'mage') {
    fail('Tylko mag może używać tego typu przedmiotów!')
  }
  if (isHeroArtifact(item.name) && !(await permissionsOf(actor.tx, actor.id)).has('heroStuff')) {
    fail('Nie możesz używać tego przedmiotu, ponieważ nie jesteś bohaterem!')
  }
  if ((type === 'weapon' || type === 'bow') && (await hasBattleSpell(actor))) {
    fail(
      'Nie możesz założyć broni (miecza lub łuku), gdy używasz czaru bojowego! ' +
        'Aby użyć broni, dezaktywuj czar w swojej [url=/ksiega-czarow]Księdze Czarów[/url].',
    )
  }
  if (type === 'shield' && worn.some((other) => SLOT[other.type] === 'hand' && other.twoHanded)) {
    fail('Nie możesz założyć tarczy, ponieważ używasz broni dwuręcznej!')
  }
  if (SLOT[type] === 'hand' && item.twoHanded && worn.some((other) => other.type === 'shield')) {
    fail('Nie możesz używać broni dwuręcznej, ponieważ masz założoną tarczę!')
  }
  if (type === 'arrows' && !worn.some((other) => other.type === 'bow')) {
    fail('Nie możesz używać strzał, ponieważ nie masz założonego łuku!')
  }
}

/** Co trzeba zdjąć, żeby założyć nowy przedmiot. */
function displacedBy(item: Item, worn: Item[]): Item[] {
  const sameSlot = worn.filter((other) => SLOT[other.type] === SLOT[item.type])
  if (item.type === 'ring') return sameSlot.length < MAX_RINGS ? [] : sameSlot.slice(0, 1)
  const uselessArrows =
    item.type === 'weapon' || item.type === 'staff' ? worn.filter((other) => other.type === 'arrows') : []
  return [...sameSlot, ...uselessArrows]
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
export async function equipItem(actor: Actor, itemId: number): Promise<string> {
  const item = await ownItem(actor.tx, actor.id, itemId)
  if (item.place !== 'backpack') fail('Ten przedmiot nie znajduje się w Twoim plecaku.')
  const worn = (await equippedItems(actor.tx, actor.id)).sort((a, b) => a.id - b.id)
  await assertWearable(actor, item, worn)
  const spec = await removeItem(actor.tx, item)
  for (const old of displacedBy(item, worn)) await putAway(actor, old)
  // Z większego pęku strzał do kołczanu trafia tylko tyle, ile się w nim mieści.
  const spare = item.type === 'arrows' ? Math.max(0, item.durability - QUIVER) : 0
  if (spare) await addArrows(actor.tx, actor.id, spec, spare)
  await addItem(
    actor.tx,
    { ownerId: actor.id },
    { ...spec, durability: item.durability - spare },
    { place: 'equipped' },
  )
  return `${actor.gendered('Założyłeś', 'Założyłaś')} przedmiot: [b]${escapeBBCode(item.name)}[/b].`
}

/** Zdejmuje przedmiot; razem z łukiem odkładany jest kołczan. */
export async function takeOffItem(actor: Actor, itemId: number): Promise<void> {
  const item = await ownItem(actor.tx, actor.id, itemId)
  if (item.place !== 'equipped') {
    fail('Tego przedmiotu nie można zdjąć z jednego bardzo ważnego powodu - nie masz go założonego!')
  }
  await putAway(actor, item)
  if (item.type !== 'bow') return
  const worn = await equippedItems(actor.tx, actor.id)
  for (const arrows of worn.filter((other) => other.type === 'arrows')) await putAway(actor, arrows)
}

/** Uzupełnia założony kołczan identycznymi strzałami z plecaka. */
export async function fillQuiver(actor: Actor): Promise<void> {
  const { tx, id } = actor
  const quiver = (await equippedItems(tx, id)).find((item) => item.type === 'arrows')
  if (!quiver) return fail('Nie masz założonego kołczanu!')
  if (quiver.durability >= QUIVER) fail('Nie musisz uzupełniać kołczanu!')
  const spare = (await spareArrows(tx, id, quiver)).reduce((sum, row) => sum + row.amount * row.durability, 0)
  if (!spare) fail('Nie masz takich strzał w plecaku!')
  const moved = Math.min(QUIVER - quiver.durability, spare)
  await tx
    .update(items)
    .set({ durability: quiver.durability + moved })
    .where(eq(items.id, quiver.id))
  await addArrows(tx, id, itemSpec(quiver), -moved)
}
