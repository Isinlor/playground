import { LOCATION_LABELS, plural } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { effectiveStats, equippedItems } from '../../core/bonuses.ts'
import { addItem } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import type { Item, Player } from '../../core/schema.ts'
import type { Tone } from '../../core/trpc.ts'
import { type CrimeWeather, crimeWeather, jailRogue } from '../rogue/service.ts'
import { addArrows, QUIVER } from './arrows.ts'
import { type CatalogItem, fromCatalog } from './shops.ts'

const CHANCE = { min: 5, max: 95 }
const FAILED_ROBBERY_GAIN = 0.05
/** Skradziony przedmiot jest u pasera prawie nic niewart. */
const STOLEN_VALUE = 1
const MAX_SENTENCE = 10
const BAIL_PER_LEVEL = 1000
/** Cechy, od których zależy powodzenie kradzieży. */
const THIEF_STATS = ['intelligence', 'speed', 'agility'] as const

export const theftEnergy = (itemLevel: number): number => 1 + itemLevel * 0.5

/** Szansa (w procentach) na niezauważone wyniesienie przedmiotu ze sklepu. */
export function theftChance(
  player: Player,
  equipped: readonly Item[],
  itemLevel: number,
  weather: CrimeWeather,
): number {
  const stats = effectiveStats(player, equipped)
  for (const stat of THIEF_STATS) if (player.blessing === stat) stats[stat] += player.blessingValue
  const talent = 10 + 3 * (stats.intelligence * stats.speed * stats.agility) ** (1 / 4) + player.robbery
  const chance = Math.round((talent / (player.level + itemLevel)) * weather.patrols)
  return Math.round(Math.max(CHANCE.min, Math.min(chance, CHANCE.max)) * weather.eclipse)
}

/** Próba kradzieży ze sklepu: łup albo lochy. Energia przepada w obu przypadkach. */
export async function stealFromShop(
  actor: Actor,
  item: CatalogItem,
): Promise<{ message: string; tone: Tone; caught: boolean }> {
  const { tx, id } = actor
  const { level, location } = actor.row
  const energy = theftEnergy(item.minLevel)
  const chance = theftChance(
    actor.row,
    await equippedItems(tx, id),
    item.minLevel,
    await crimeWeather(tx, location),
  )
  await actor.spendEnergy(energy, 'Jesteś zbyt zmęczony, by spróbować obrobić sklep. Odpocznij!')
  if (THIEF_STATS.some((stat) => actor.row.blessing === stat)) {
    await actor.update({ blessing: null, blessingValue: 0 })
  }

  if (rng.int(1, 100) > chance) {
    const bail = BAIL_PER_LEVEL * level
    const duration = await jailRogue(tx, actor, {
      verdict: `Próba kradzieży przedmiotu ze sklepu w ${location === 'altara' ? LOCATION_LABELS.altara : LOCATION_LABELS.ardulith}`,
      duration: Math.min(Math.ceil(level / 10), MAX_SENTENCE),
      bail,
    })
    await actor.raise('robbery', FAILED_ROBBERY_GAIN)
    await actor.log(
      `Zostałeś wtrącony do lochów na ${duration} ${plural(duration, 'reset', 'resety', 'resetów')} za próbę ` +
        `kradzieży ze sklepu. Możesz wyjść za kaucją: ${bail} sztuk złota.`,
      'jail',
    )
    return {
      message:
        'Kiedy próbowałeś zabrać upatrzony przedmiot, sprzedawca zauważył Twoje manewry. Szybko złapał Cię za ' +
        'nadgarstek i wezwał straże. Obrót spraw tak Cię zaskoczył, iż zapomniałeś nawet zareagować w jakiś ' +
        'sposób. I tak oto znalazłeś się w lochach!',
      tone: 'danger',
      caught: true,
    }
  }

  const loot = fromCatalog(item, STOLEN_VALUE)
  if (item.type === 'arrows') await addArrows(tx, id, loot, QUIVER)
  else await addItem(tx, { ownerId: id }, loot)
  const robbery = (2 * level) / 25
  const exp = level * 20
  await actor.raise('robbery', robbery)
  const levels = await actor.gainExp(exp)
  return {
    message:
      `Udało Ci się dyskretnie zabrać interesujący Cię przedmiot ze sklepu. Wyniosłeś stamtąd [b]${item.name}[/b]. ` +
      'Niezauważony przez nikogo, odszedłeś sobie spokojnie w swoją stronę. Kolejna udana robota! ' +
      `Zużyłeś ${energy} energii, otrzymałeś ${exp} punktów doświadczenia i ${robbery} do umiejętności złodziejstwo. ${levels}`.trim(),
    tone: 'success',
    caught: false,
  }
}
