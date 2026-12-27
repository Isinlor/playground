import type { Location } from '@orodlin/shared'
import { eq, inArray } from 'drizzle-orm'
import { must } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import { type Monster, monsters, type Player } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import type { MonsterSpec } from './engine.ts'

/** Pirat jest zawsze godnym przeciwnikiem: jego siła rośnie razem z graczem. */
export const PIRATE_ID = 131

/** Wzorzec potwora do walki z danym graczem. */
export function monsterSpec(monster: Monster, player: Pick<Player, 'level'>): MonsterSpec {
  const { id, name, level, hp, strength, agility, speed, endurance, expMin, expMax, goldMin, goldMax } =
    monster
  if (id !== PIRATE_ID) {
    return { id, name, level, hp, strength, agility, speed, endurance, expMin, expMax, goldMin, goldMax }
  }
  const limit = (10 + player.level) * 15
  const roll = () => rng.int(Math.floor(limit / 2), limit)
  const toughness = roll()
  return {
    id,
    name,
    level: player.level,
    hp: Math.floor(toughness * 1.5),
    strength: roll(),
    agility: roll(),
    speed: roll(),
    endurance: toughness,
    expMin: 5 * player.level,
    expMax: 5 * player.level,
    goldMin,
    goldMax,
  }
}

/** Potwór z tabeli `monsters`, gotowy do walki z graczem. */
export async function findMonster(
  tx: Executor,
  id: number,
  player: Pick<Player, 'level'>,
): Promise<MonsterSpec> {
  const [monster] = await tx.select().from(monsters).where(eq(monsters.id, id))
  return monsterSpec(must(monster, 'Tu nie ma potwora.'), player)
}

export type MonsterFilter =
  /** Jeden z wymienionych potworów. */
  | { ids: readonly number[] }
  /** Potwór z okolicy o poziomie z przedziału; gdy takiego nie ma, najbliższy mu poziomem. */
  | { location: Location; minLevel: number; maxLevel: number }

export interface PickOptions {
  /** Ile potworów wylosować (domyślnie jednego). */
  count?: number
  /** Losuj każdego osobno, zamiast całego stada tego samego gatunku. */
  mixed?: boolean
}

/** Losuje przeciwników: `await quickFight(actor, await pickMonsters(tx, actor.row, { … }))`. */
export async function pickMonsters(
  tx: Executor,
  player: Pick<Player, 'level'>,
  filter: MonsterFilter,
  { count = 1, mixed = false }: PickOptions = {},
): Promise<MonsterSpec[]> {
  const known = await tx
    .select()
    .from(monsters)
    .where('ids' in filter ? inArray(monsters.id, [...filter.ids]) : eq(monsters.location, filter.location))
    .orderBy(monsters.level, monsters.id)
  const candidates = 'ids' in filter ? known : closestTo(known, filter.minLevel, filter.maxLevel)
  if (!candidates.length) throw new Error('pickMonsters: żaden potwór nie pasuje do warunków')
  if (mixed) return Array.from({ length: count }, () => monsterSpec(rng.pick(candidates), player))
  const spec = monsterSpec(rng.pick(candidates), player)
  return Array.from({ length: count }, () => spec)
}

function closestTo(known: Monster[], minLevel: number, maxLevel: number): Monster[] {
  const distance = ({ level }: Monster) => Math.max(minLevel - level, level - maxLevel, 0)
  const best = Math.min(...known.map(distance))
  return known.filter((monster) => distance(monster) === best)
}
