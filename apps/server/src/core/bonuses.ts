import { type Blessing, type CRAFT_SKILLS, STAT_GENITIVE, STATS, type Stat } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import type { Executor } from '../db/client.ts'
import type { Actor } from './actor.ts'
import { type Item, items, type Player } from './schema.ts'

export const equippedItems = (tx: Executor, playerId: number): Promise<Item[]> =>
  tx
    .select()
    .from(items)
    .where(and(eq(items.ownerId, playerId), eq(items.place, 'equipped')))

/** Cecha, którą wzmacnia pierścień; wynika z jego nazwy („pierścień ucznia siły woli”). */
export const ringStat = (name: string): Stat | null =>
  STATS.find((stat) => name.endsWith(` ${STAT_GENITIVE[stat]}`)) ?? null

const round3 = (value: number) => Math.round(value * 1000) / 1000

/**
 * Cechy z uwzględnieniem założonego ekwipunku (dawne `statbonus`). Pancerz, tarcza
 * i nagolenniki zmniejszają zręczność procentowo, a ujemna kara jest premią liczbową.
 * Broń i łuk dodają szybkość, pierścienie - cechę ze swojej nazwy.
 */
export function effectiveStats(
  player: Pick<Player, Stat>,
  equipped: readonly Pick<Item, 'type' | 'name' | 'power' | 'agilityPenalty' | 'speedBonus'>[],
): Record<Stat, number> {
  const stats = Object.fromEntries(STATS.map((stat) => [stat, player[stat]])) as Record<Stat, number>
  for (const type of ['armor', 'shield', 'legs'] as const) {
    const item = equipped.find((e) => e.type === type)
    if (!item) continue
    stats.agility = round3(
      item.agilityPenalty < 0
        ? stats.agility - item.agilityPenalty
        : stats.agility * (1 - item.agilityPenalty / 100),
    )
  }
  for (const item of equipped) {
    if (item.type === 'weapon' || item.type === 'bow') stats.speed = round3(stats.speed + item.speedBonus)
    const stat = item.type === 'ring' ? ringStat(item.name) : null
    if (stat) stats[stat] = round3(stats[stat] + item.power)
  }
  return stats
}

/** Pełna mana: (inteligencja + siła woli + pierścienie) × premia szaty. Pełną premię ma tylko mag. */
export function maxManaOf(player: Pick<Player, Stat | 'class'>, equipped: readonly Item[]): number {
  if (player.class !== 'mage') return Math.round(player.intelligence + player.willpower)
  const stats = effectiveStats(player, equipped)
  const cape = equipped.find((item) => item.type === 'cape')
  return Math.round((stats.intelligence + stats.willpower) * (1 + (cape?.power ?? 0) / 100))
}

/** Premia rzemieślnika do umiejętności: 10% poziomu, a gnoma 30%; najwyżej podwojona umiejętność. */
export function artisanBonus(player: Pick<Player, 'class' | 'race' | 'level'>, skill: number): number {
  if (player.class !== 'artisan') return 0
  return Math.min(player.level / 10 + (player.race === 'gnome' ? player.level / 5 : 0), skill * 2)
}

/** Jednorazowe błogosławieństwo świątyni: zwraca premię (najwyżej drugie tyle) i zużywa je. */
export async function useBlessing(actor: Actor, blessing: Blessing, value: number): Promise<number> {
  if (actor.row.blessing !== blessing) return 0
  const bonus = Math.min(value, actor.row.blessingValue)
  await actor.update({ blessing: null, blessingValue: 0 })
  return bonus
}

/** Umiejętność rzemieślnicza użyta w akcji (dawne `abilitybonus`): zużywa błogosławieństwo. */
export async function useSkill(actor: Actor, skill: (typeof CRAFT_SKILLS)[number]): Promise<number> {
  const base = actor.row[skill]
  const blessed = base + (await useBlessing(actor, skill, base))
  return blessed + artisanBonus(actor.row, blessed)
}
