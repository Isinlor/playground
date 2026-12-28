import { type Blessing, type Location, STATS, type Stat } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { equippedItems, ringStat } from '../../core/bonuses.ts'
import { type Item, items, type Player, playerSpells, spells } from '../../core/schema.ts'
import { activeEvent } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import { type CombatBlessing, GEAR_SLOTS, type GearSlot, type Recruit, type SpellPower } from './engine.ts'

/** Nawet najpowolniejszy walczy, jakby miał tyle szybkości. */
const MIN_SPEED = 3
const COMBAT_BLESSINGS: readonly Blessing[] = [...STATS, 'hp', 'attack', 'shooting', 'dodge', 'magic']

/** Każde błogosławieństwo wyczerpuje się w walce; rzemieślnicze daje w niej zręczność. */
function blessingOf({ blessing: kind, blessingValue: value }: Player): CombatBlessing | null {
  if (!kind) return null
  return { kind: COMBAT_BLESSINGS.includes(kind) ? (kind as CombatBlessing['kind']) : 'agility', value }
}

async function activeSpells(tx: Executor, player: Player): Promise<Recruit['spells']> {
  const active: Recruit['spells'] = { battle: null, defence: null }
  if (player.class !== 'mage') return active
  const rows = await tx
    .select({ kind: spells.kind, name: spells.name, level: spells.level, power: spells.power })
    .from(playerSpells)
    .innerJoin(spells, eq(spells.id, playerSpells.spellId))
    .where(and(eq(playerSpells.playerId, player.id), eq(playerSpells.equipped, true)))
  for (const { kind, ...spell } of rows) if (kind !== 'utility') active[kind] = spell
  return active
}

/** Wpływ magicznych zdarzeń świata; na walkę bronią żadne z nich nie działa. */
async function magicalWorld(
  tx: Executor,
  player: Player,
): Promise<Pick<Recruit, 'magicSurge' | 'misfireFactor'>> {
  if (player.class !== 'mage') return { magicSurge: 0, misfireFactor: 1 }
  const breakthrough = await activeEvent(tx, 'magic_breakthrough')
  return {
    magicSurge: breakthrough?.main ? breakthrough.strength * player.level : 0,
    misfireFactor: await fieldStrength(tx, player.location),
  }
}
async function fieldStrength(tx: Executor, location: Location): Promise<number> {
  const field = await activeEvent(tx, 'antimagic_field')
  return field?.location === location ? field.strength : 1
}

/** Gracz stający do walki: cechy, ekwipunek, czary, błogosławieństwo i wpływ świata. */
export async function recruit(tx: Executor, player: Player): Promise<Recruit> {
  const equipped = await equippedItems(tx, player.id)
  const gear: Recruit['gear'] = {}
  for (const slot of GEAR_SLOTS) gear[slot] = equipped.find(({ type }) => type === slot)
  const rings = equipped
    .filter(({ type }) => type === 'ring')
    .map(({ id, name, power, minLevel }) => ({ id, name, power, minLevel, stat: ringStat(name) }))
  const stats = Object.fromEntries(STATS.map((stat) => [stat, player[stat]])) as Record<Stat, number>
  stats.speed = Math.max(MIN_SPEED, stats.speed)
  for (const { stat, power } of rings) if (stat) stats[stat] += power
  return {
    id: player.id,
    name: player.name,
    level: player.level,
    class: player.class ?? 'artisan',
    hp: player.hp,
    mana: player.mana,
    stats,
    rings,
    skills: {
      attack: player.attack,
      shooting: player.shooting,
      magic: player.magic,
      dodge: player.dodge,
    },
    antidotes: {
      dynallca: player.antidoteDynallca,
      nutari: player.antidoteNutari,
      illani: player.antidoteIllani,
    },
    gear,
    spells: await activeSpells(tx, player),
    blessing: blessingOf(player),
    ...(await magicalWorld(tx, player)),
  }
}

/** Czary bojowe z księgi gracza, których można użyć w walce turowej. */
export const knownBattleSpells = (tx: Executor, playerId: number): Promise<(SpellPower & { id: number })[]> =>
  tx
    .select({ id: spells.id, name: spells.name, level: spells.level, power: spells.power })
    .from(playerSpells)
    .innerJoin(spells, eq(spells.id, playerSpells.spellId))
    .where(and(eq(playerSpells.playerId, playerId), eq(spells.kind, 'battle')))
    .orderBy(spells.level)

/** Życie nigdy nie spada poniżej zera, a mana jest całkowita. */
export const saveVitals = (actor: Actor, { hp, mana }: Pick<Recruit, 'hp' | 'mana'>): Promise<void> =>
  actor.update({ hp: Math.max(0, hp), mana: Math.max(0, Math.round(mana)) })

export type WearReport = Partial<Record<GearSlot, { points: number; gone: boolean }>>
/** Zapisuje zużycie ekwipunku; to, co się zniszczyło albo skończyło, przepada. */
export async function saveWear(
  actor: Actor,
  { gear, wear }: Pick<Recruit, 'gear'> & { wear: Partial<Record<GearSlot, number>> },
): Promise<WearReport> {
  const report: WearReport = {}
  for (const slot of GEAR_SLOTS) {
    const item = gear[slot]
    const points = wear[slot]
    if (!item || !points) continue
    // Broń maga tępi się od czarów także poniżej zera i wtedy zostaje do naprawy; znika tylko równo na zerze.
    const gone = item.durability === 0
    report[slot] = { points, gone }
    if (gone) await actor.tx.delete(items).where(eq(items.id, item.id))
    else await actor.tx.update(items).set({ durability: item.durability }).where(eq(items.id, item.id))
  }
  return report
}

/** Broń traci truciznę, a z nią przedrostek „Zatruty”, „Zatruta” lub „Zatrute”. */
export async function wipePoison(actor: Actor, weapon: Pick<Item, 'id' | 'name'>): Promise<void> {
  await actor.tx
    .update(items)
    .set({ poison: 0, poisonKind: null, name: weapon.name.replace(/^zatrut[yae] /i, '') })
    .where(eq(items.id, weapon.id))
}
