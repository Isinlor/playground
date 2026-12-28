import { formatDecimal, plural } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { equippedItems, manaCapacity } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { ENERGY_CAP } from '../../core/resets.ts'
import { rng } from '../../core/rng.ts'
import { requireHome } from './home.ts'
import type { House } from './schema.ts'

/** Powyżej tej wartości domu wypoczynek nie daje już więcej energii. */
const MAX_COMFORT = 100
const ENERGY_DIVISOR = 25
const round = (value: number) => Math.round(value * 100) / 100

/** Energia z odpoczynku: losowa część komfortu, a do tego punkt za każdy pokój. */
export function restEnergy(house: Pick<House, 'value' | 'rooms'>, maxEnergy: number): number {
  const comfort = Math.min(MAX_COMFORT, house.value)
  const quality = rng.int(Math.floor(comfort / 2), comfort)
  return Math.max(1, round((quality * maxEnergy) / ENERGY_DIVISOR + house.rooms))
}

/** Sypialnia, w której postać może odpocząć albo pójść spać. */
export async function requireBedroom(actor: Actor): Promise<House> {
  const house = await requireHome(actor)
  if (!house.bedroom) fail('Nie możesz odpoczywać, ponieważ nie masz sypialni!')
  return house
}

/**
 * Odpoczynek w sypialni, raz na dzień. Nikt nie wstaje z niego z nadmiarem: energia, życie i mana ponad
 * pełnię przepadają. Pierścienie nie powiększają tu many.
 */
export async function restAtHome(actor: Actor): Promise<string> {
  const house = await requireBedroom(actor)
  actor.requireAlive('Nie możesz odpoczywać, ponieważ jesteś martwy!')
  const { hp, maxHp, mana, energy, maxEnergy, restedAtHome, race } = actor.row
  if (!race || !actor.row.class) {
    fail('Nie możesz odpoczywać, ponieważ nie masz wybranej rasy lub klasy!')
  }
  if (restedAtHome) fail('Możesz odpoczywać tylko raz na dzień!')
  const maxMana = manaCapacity(actor.row, await equippedItems(actor.tx, actor.id))
  const rested = {
    energy: Math.min(round(energy + restEnergy(house, maxEnergy)), maxEnergy * ENERGY_CAP),
    hp: Math.min(hp + Math.ceil((maxHp / 100) * house.value), maxHp),
    mana: Math.round(Math.min(mana + Math.ceil((maxMana / 100) * house.value), maxMana)),
  }
  await actor.update({ ...rested, restedAtHome: true })
  const life = Math.max(0, rested.hp - hp)
  const magic = Math.max(0, rested.mana - mana)
  return (
    `Odpoczywałeś jakiś czas i odzyskałeś ${formatDecimal(Math.max(0, round(rested.energy - energy)))} energii, ` +
    `${life} ${plural(life, 'punkt', 'punkty', 'punktów')} życia oraz ` +
    `${magic} ${plural(magic, 'punkt', 'punkty', 'punktów')} magii.`
  )
}
