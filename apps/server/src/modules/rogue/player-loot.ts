import {
  astralLabel,
  escapeBBCode,
  formatNumber,
  isAstralPlanKind,
  RESOURCE_GENITIVE,
  RESOURCE_GROUPS,
  type Resource,
} from '@orodlin/shared'
import { and, asc, eq, inArray, isNull } from 'drizzle-orm'
import { type Actor, lockPlayer } from '../../core/actor.ts'
import { addAstral, addItem, addPotion, removeItem, removePotion, takeAstral } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { astralPieces, items, potions } from '../../core/schema.ts'
import { addArrows, QUIVER } from '../equipment/service.ts'
import type { Scene } from './scene.ts'
import { type Grip, haulOf, type Loot, stolenItem, theftExp } from './theft.ts'

/** Co łotrzyk wynosi z sakiewki i ze skrytki innego gracza. */

/** Kilkaset sztuk naraz wynosi się trudniej niż garść monet z sakiewki. */
const HEAVY_GRIP: Grip = { worst: 30, best: 10 }
/** Szansa (w procentach), że złodziej trafi na gotowy komponent, a nie na kawałek planu. */
const WHOLE_COMPONENT_CHANCE = 11
const POTION_LESSON = 0.5

const pieceLesson = (level: number): number => (2 * level) / 25
const stockLesson = (level: number): number => (4 * level) / 25

const AWAY = 'Jak gdyby nigdy nic, oddaliłeś się w bezpieczne miejsce, uśmiechając się pod nosem.'
const INTACT_BOX =
  'Kiedy przeglądałeś swoją skrytkę, zauważyłeś rozwalony zamek. Ktoś się włamał, ale na szczęście nic w niej nie miałeś. Tym razem się udało...'
const EMPTY_VAULT =
  'Szczęśliwie pokonałeś wszelkie przeszkody i niezauważony zbliżasz się do skarbca. Kiedy wchodzisz do środka i rozglądasz się wokół, masz ochotę zawyć ze złości. Nic tutaj nie ma! Tyle nerwów na marne. Zdenerwowany opuszczasz skarbiec.'
const EMPTY_ARMOURY =
  'Szczęśliwie pokonałeś wszelkie przeszkody i niezauważony zbliżasz się do skarbca. Kiedy wchodzisz do środka, chwytasz leżący najbliżej Ciebie przedmiot. Uradowany opuszczasz miejsce. Niestety w świetle dziennym przedmiot rozpadł się na drobne kawałki. Co za niefart, tyle zachodu i nic z tego nie masz.'
const EMPTY_BOX =
  'Kiedy włamałeś się do skarbca, zauważył Cię strażnik! Szybko pochwyciłeś leżącą z brzegu skrzynkę i uciekłeś. Kiedy oddaliłeś się w bezpieczne miejsce, rozprułeś pojemnik i popukałeś się po głowie. Pech mnie prześladuje – pomyślałeś, spoglądając na pustą skrzynkę!'

/** Włamanie, po którym zostaje tylko rozwalony zamek. */
const nothingThere = (message: string): Loot => ({ message, notice: INTACT_BOX, exp: 0, robbery: 0 })

async function takeGold(actor: Actor, victimId: number, from: 'gold' | 'bank', grip?: Grip): Promise<number> {
  const victim = await lockPlayer(actor.tx, victimId)
  const stock = victim.row[from]
  if (stock <= 0) return 0
  const amount = haulOf(stock, actor.row.robbery, grip)
  await victim.update({ [from]: stock - amount })
  await actor.update({ [from]: actor.row[from] + amount })
  return amount
}

export async function lootPurse(actor: Actor, { victim }: Scene): Promise<Loot> {
  const { level } = actor.row
  const amount = await takeGold(actor, victim.id, 'gold')
  const robbery = pieceLesson(level)
  if (!amount) {
    return {
      message:
        'Ostrożnie podkradłeś się do jednego z mieszkańców i zacząłeś majstrować przy jego sakiewce. Już po kilku chwilach spokojnie szedłeś w swoją stronę, dopiero parę minut później poczułeś, że z sakwą jest coś nie tak. Zatrzymałeś się i zajrzałeś do środka. Ogarnęła Cię złość, gdyż okazało się, że była pusta.',
      notice:
        'Wędrowałeś sobie spokojnie, kiedy pewne niejasne przeczucie powiedziało Ci, że coś jest nie w porządku. Przyglądając się uważnie sobie, zauważasz, iż brakuje Ci sakiewki. Ktoś Cię okradł! Zastanawiasz się, na co mu była pusta sakiewka.',
      exp: level,
      robbery,
    }
  }
  return {
    message: `Ostrożnie manipulując przy sakiewce ofiary, zdołałeś nieco ją odchudzić. Nieprzyuważony przez nikogo spokojnie oddalasz się. Dopiero po pewnym czasie dokładnie przeliczasz swój zarobek: to [b]${formatNumber(amount)}[/b] sztuk złota. ${AWAY}`,
    notice: `Wędrowałeś sobie spokojnie, kiedy pewne niejasne przeczucie powiedziało Ci, że coś jest nie w porządku. Przyglądając się uważnie sobie, zauważasz, iż brakuje Ci sakiewki wraz z [b]${formatNumber(amount)}[/b] sztukami złota. Ktoś Cię okradł!`,
    exp: victim.level * 10,
    robbery,
  }
}

/** Łup zabrany ze skrzyń pełnych jednego towaru; `amount` równe zero oznacza pustą skrzynkę. */
function boxLoot(actor: Actor, victimLevel: number, amount: number, goods: string): Loot {
  const { level } = actor.row
  const robbery = stockLesson(level)
  if (!amount) return { message: EMPTY_BOX, notice: INTACT_BOX, exp: level, robbery }
  const haul = `[b]${formatNumber(amount)}[/b] ${goods}`
  return {
    message: `Ostrożnie zakradłeś się do skarbca, otworzyłeś zamek i zabrałeś stamtąd ${haul}. ${AWAY}`,
    notice: `Kiedy przeglądałeś zawartość swojego skarbca, zauważyłeś, że czegoś brakuje. Ktoś prawdopodobnie Cię okradł! Zniknęło ${haul}.`,
    exp: theftExp(victimLevel),
    robbery,
  }
}

type Burglar = (actor: Actor, scene: Scene) => Promise<Loot>

/** Włamywacz otwiera po omacku najwyżej `tries` skrzyń i bierze z pierwszej niepustej. */
const resourceBurglar =
  (candidates: readonly Resource[], tries: number): Burglar =>
  async (actor, { victim }) => {
    const owner = await lockPlayer(actor.tx, victim.id)
    const stock = await owner.resources()
    let found = rng.pick(candidates)
    for (let box = 1; box < tries && !stock[found]; box++) found = rng.pick(candidates)
    const amount = stock[found] ? haulOf(stock[found], actor.row.robbery, HEAVY_GRIP) : 0
    await owner.take(found, amount)
    await actor.give(found, amount)
    return boxLoot(actor, victim.level, amount, RESOURCE_GENITIVE[found])
  }

async function lootBank(actor: Actor, { victim }: Scene): Promise<Loot> {
  const amount = await takeGold(actor, victim.id, 'bank', HEAVY_GRIP)
  return boxLoot(actor, victim.level, amount, 'sztuk złota')
}

async function lootAstral(actor: Actor, { victim }: Scene): Promise<Loot> {
  const { tx, row } = actor
  const pieces = await tx
    .select()
    .from(astralPieces)
    .where(eq(astralPieces.ownerId, victim.id))
    .orderBy(asc(astralPieces.id))
    .for('update')
  if (!pieces.length) return nothingThere(EMPTY_VAULT)
  const whole = pieces.filter(({ kind }) => !isAstralPlanKind(kind))
  const lucky = rng.int(1, 100) <= WHOLE_COMPONENT_CHANCE && whole.length > 0
  const { kind, tier, piece } = rng.pick(lucky ? whole : pieces)
  await takeAstral(tx, { ownerId: victim.id }, { kind, tier, piece })
  await addAstral(tx, { ownerId: actor.id }, { kind, tier, piece })
  const loot = `${isAstralPlanKind(kind) ? 'kawałek mapy lub planu' : 'kompletny komponent'}: [b]${astralLabel(kind, tier, piece)}[/b]`
  return {
    message: `Ostrożnie, mijając wszystkie zastawione pułapki, wchodzisz do astralnego skarbca. Twoim oczom ukazuje się długo oczekiwany widok: wokół leżą różne astralne komponenty. Nie mając za bardzo czasu przyjrzeć się im dokładnie, chwytasz szybko jeden z nich i opuszczasz skarbiec. To Twój szczęśliwy dzień! Ukradłeś ${loot}.`,
    notice: `Kiedy przeglądałeś swoje astralne komponenty, zauważyłeś, że jednego brakuje. Ktoś prawdopodobnie Cię okradł! Ze skarbca zniknął ${loot}.`,
    exp: theftExp(row.level),
    robbery: pieceLesson(row.level),
  }
}

async function lootEquipment(actor: Actor, { victim }: Scene): Promise<Loot> {
  const { tx, row } = actor
  const stacks = await tx
    .select()
    .from(items)
    .where(and(eq(items.ownerId, victim.id), inArray(items.place, ['backpack', 'house'])))
    .orderBy(asc(items.id))
    .for('update')
  if (!stacks.length) return nothingThere(EMPTY_ARMOURY)
  const spec = stolenItem(await removeItem(tx, rng.pick(stacks)))
  if (spec.type === 'arrows') await addArrows(tx, actor.id, spec, spec.durability ?? QUIVER)
  else await addItem(tx, { ownerId: actor.id }, spec)
  const name = `[b]${escapeBBCode(spec.name)}[/b]`
  return {
    message: `Ostrożnie pokonujesz wszystkie zabezpieczenia i znajdujesz się w zbrojowni. Nie mając za wiele czasu, bierzesz pierwszą rzecz z brzegu. Ukradłeś: ${name}. Opuszczasz skarbiec z myślą, by jak najszybciej spieniężyć towar!`,
    notice: `Kiedy przeglądałeś swój ekwipunek, zauważyłeś, że czegoś brakuje. Ktoś prawdopodobnie Cię okradł! ${name} – to przedmiot, którego nie ma.`,
    exp: theftExp(row.level),
    robbery: pieceLesson(row.level),
  }
}

async function lootPotions(actor: Actor, { victim }: Scene): Promise<Loot> {
  const { tx, row } = actor
  const shelf = await tx
    .select()
    .from(potions)
    .where(and(eq(potions.ownerId, victim.id), isNull(potions.marketPrice)))
    .orderBy(asc(potions.id))
    .for('update')
  if (!shelf.length) return nothingThere(EMPTY_VAULT)
  const spec = await removePotion(tx, rng.pick(shelf))
  await addPotion(tx, { ownerId: actor.id }, spec)
  const name = `[b]${escapeBBCode(spec.name)}[/b]`
  return {
    message: `Ostrożnie wyciągasz rękę i chwytasz szybko maleńką buteleczkę. To Twój szczęśliwy dzień! Ukradłeś: ${name}.`,
    notice: `Kiedy przeglądałeś swoje mikstury, zauważyłeś, że jednej z nich brakuje. Ktoś prawdopodobnie Cię okradł! Z ekwipunku zniknęła ${name}.`,
    exp: theftExp(row.level),
    robbery: POTION_LESSON,
  }
}

const BARS = RESOURCE_GROUPS.metals.filter((metal) => metal !== 'mithril')
/** Co można wynieść z cudzej skrytki. */
export const BURGLARS = {
  astral: lootAstral,
  equipment: lootEquipment,
  bank: lootBank,
  mithril: resourceBurglar(['mithril'], 1),
  bars: resourceBurglar(BARS, 2),
  ores: resourceBurglar(RESOURCE_GROUPS.ores, 3),
  herbs: resourceBurglar(RESOURCE_GROUPS.herbs, 2),
  seeds: resourceBurglar(RESOURCE_GROUPS.seeds, 2),
  woods: resourceBurglar(RESOURCE_GROUPS.woods, 2),
  potions: lootPotions,
} as const satisfies Record<string, Burglar>
export type BurglaryGoods = keyof typeof BURGLARS
export const BURGLARY_GOODS = Object.keys(BURGLARS) as [BurglaryGoods, ...BurglaryGoods[]]
