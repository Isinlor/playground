import { type Blessing, type CRAFT_SKILLS, type Location, STATS, type Stat } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { equippedItems, ringStat } from '../../core/bonuses.ts'
import { rng } from '../../core/rng.ts'
import { type Item, items, type Player, playerSpells, spells } from '../../core/schema.ts'
import { activeEvent } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import {
  type CombatSkill,
  combatValues,
  type Fighter,
  type FighterDraft,
  fullActionPoints,
  GEAR_SLOTS,
  type GearSlot,
  type SpellPower,
  type Stance,
  staffDice,
} from './engine.ts'

/** Błogosławieństwa, które działają w walce i w niej się wyczerpują. */
export type CombatBlessing = Exclude<Blessing, (typeof CRAFT_SKILLS)[number]>
const COMBAT_BLESSINGS: readonly Blessing[] = [...STATS, 'hp', 'attack', 'shooting', 'dodge', 'magic']
export interface ActiveBlessing {
  kind: CombatBlessing
  value: number
}

/**
 * Zdejmuje z gracza błogosławieństwo bojowe na czas walki. Dodatkowe życie dostaje od razu;
 * po walce trzeba je odebrać (`hpWithoutBlessing`).
 */
export async function takeBlessing(actor: Actor): Promise<ActiveBlessing | null> {
  const { blessing: kind, blessingValue: value, hp } = actor.row
  if (!kind || !COMBAT_BLESSINGS.includes(kind)) return null
  await actor.update({ blessing: null, blessingValue: 0, ...(kind === 'hp' && { hp: hp + value }) })
  return { kind: kind as CombatBlessing, value }
}
export const hpWithoutBlessing = (hp: number, blessing: ActiveBlessing | null): number =>
  hp > 0 && blessing?.kind === 'hp' ? Math.max(1, hp - blessing.value) : hp

/** To, co w walce turowej trzeba pamiętać między akcjami gracza. */
export interface FighterState {
  blessing: ActiveBlessing | null
  staffRolls: Fighter['staffRolls']
  /** Zużyte punkty akcji. */
  exhaustion: number
  stance: Stance
}

const isUsable = (item: Item) => item.type === 'staff' || item.durability > 0

async function activeSpells(tx: Executor, player: Player): Promise<Fighter['spells']> {
  const active: Fighter['spells'] = { battle: null, defence: null }
  if (player.class !== 'mage') return active
  const rows = await tx
    .select({ kind: spells.kind, name: spells.name, level: spells.level, power: spells.power })
    .from(playerSpells)
    .innerJoin(spells, eq(spells.id, playerSpells.spellId))
    .where(and(eq(playerSpells.playerId, player.id), eq(playerSpells.equipped, true)))
  for (const { kind, ...spell } of rows) if (kind !== 'utility') active[kind] = spell
  return active
}

/** Wpływ zdarzeń świata na walczącego. */
async function worldEffects(tx: Executor, player: Player) {
  const isSoldier = player.class === 'warrior' || player.class === 'barbarian'
  const frenzy = isSoldier ? await activeEvent(tx, 'blood_frenzy') : null
  const breakthrough = player.class === 'mage' ? await activeEvent(tx, 'magic_breakthrough') : null
  const strengthened = [frenzy, breakthrough].find((event) => event?.main)
  return {
    skillBonus: (strengthened?.strength ?? 0) * player.level,
    misfireFactor: await localStrength(tx, 'antimagic_field', player.location),
    weaponWearFactor: await localStrength(tx, 'rusty_weapons', player.location),
  }
}
async function localStrength(
  tx: Executor,
  name: 'antimagic_field' | 'rusty_weapons',
  location: Location,
): Promise<number> {
  const event = await activeEvent(tx, name)
  return event?.location === location ? event.strength : 1
}

/** Zdjęcie gracza stającego do walki: cechy, ekwipunek, czary i wpływ świata. */
export async function loadFighter(
  tx: Executor,
  player: Player,
  state: Partial<FighterState> = {},
): Promise<Fighter> {
  const equipped = await equippedItems(tx, player.id)
  const gear: Fighter['gear'] = {}
  for (const slot of GEAR_SLOTS) {
    const item = equipped.find(({ type }) => type === slot)
    if (item && isUsable(item)) gear[slot] = item
  }
  const stats = Object.fromEntries(STATS.map((stat) => [stat, player[stat]])) as Record<Stat, number>
  for (const ring of equipped.filter(({ type }) => type === 'ring')) {
    const stat = ringStat(ring.name)
    if (stat) stats[stat] += ring.power
  }
  const skills = {
    attack: player.attack,
    shooting: player.shooting,
    magic: player.magic,
    dodge: player.dodge,
  }
  const { blessing } = state
  if (blessing && blessing.kind in stats) stats[blessing.kind as Stat] += blessing.value
  if (blessing && blessing.kind in skills) skills[blessing.kind as keyof typeof skills] += blessing.value

  const rollStaff = () => (gear.staff ? rng.int(1, staffDice(gear.staff)) : 1)
  const draft: FighterDraft = {
    kind: 'player',
    id: player.id,
    name: player.name,
    level: player.level,
    class: player.class ?? 'artisan',
    hp: player.hp,
    mana: player.mana,
    stats,
    skills,
    antidotes: {
      dynallca: player.antidoteDynallca,
      nutari: player.antidoteNutari,
      illani: player.antidoteIllani,
    },
    gear,
    spells: await activeSpells(tx, player),
    staffRolls: state.staffRolls ?? { attack: rollStaff(), defence: rollStaff() },
    stance: state.stance ?? 'normal',
    casting: null,
    ...(await worldEffects(tx, player)),
    gains: { attack: 0, shooting: 0, magic: 0 },
    dodges: 0,
    wear: {},
    poisonSpentOn: null,
  }
  return {
    ...draft,
    actionPoints: fullActionPoints(draft) - (state.exhaustion ?? 0),
    values: combatValues(draft),
  }
}

/** Czar bojowy z księgi gracza, którego można użyć w walce turowej. */
export async function knownBattleSpells(
  tx: Executor,
  playerId: number,
): Promise<(SpellPower & { id: number })[]> {
  return tx
    .select({ id: spells.id, name: spells.name, level: spells.level, power: spells.power })
    .from(playerSpells)
    .innerJoin(spells, eq(spells.id, playerSpells.spellId))
    .where(and(eq(playerSpells.playerId, playerId), eq(spells.kind, 'battle')))
    .orderBy(spells.level)
}

/** Nazwa bez przedrostka „Zatruty”, „Zatruta” lub „Zatrute”. */
const withoutPoison = (name: string): string => name.replace(/^zatrut[yae] /i, '')

export interface Wear {
  points: number
  /** Część została zniszczona (albo skończyły się strzały). */
  gone: boolean
}
export type WearReport = Partial<Record<GearSlot, Wear>>

/** Zapisuje stan walczącego po ciosach: życie, manę oraz zużyty i zniszczony ekwipunek. */
export async function saveFighter(actor: Actor, fighter: Fighter): Promise<WearReport> {
  const { tx } = actor
  await actor.update({ hp: Math.max(0, Math.round(fighter.hp)), mana: Math.max(0, fighter.mana) })
  const report: WearReport = {}
  for (const slot of GEAR_SLOTS) {
    const worn = fighter.wear[slot]
    if (!worn) continue
    report[slot] = { points: worn.points, gone: worn.left === 0 }
    if (worn.left === 0) await tx.delete(items).where(eq(items.id, worn.itemId))
    else await tx.update(items).set({ durability: worn.left }).where(eq(items.id, worn.itemId))
  }
  if (fighter.poisonSpentOn !== null) {
    const [weapon] = await tx.select().from(items).where(eq(items.id, fighter.poisonSpentOn))
    if (weapon) {
      await tx
        .update(items)
        .set({ poison: 0, poisonKind: null, name: withoutPoison(weapon.name) })
        .where(eq(items.id, weapon.id))
    }
  }
  return report
}

export type SkillGains = Record<CombatSkill | 'dodge', number>
export const noGains = (): SkillGains => ({ attack: 0, shooting: 0, magic: 0, dodge: 0 })
