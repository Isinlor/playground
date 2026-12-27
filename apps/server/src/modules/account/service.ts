import { CRAFT_SKILLS, ROGUE_SKILLS, STATS } from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import { giveResource, lockPlayer } from '../../core/actor.ts'
import { playerTopic, publish } from '../../core/bus.ts'
import { fail } from '../../core/errors.ts'
import {
  encounters,
  items,
  jailSentences,
  type Player,
  playerResources,
  playerSpells,
  players,
  potions,
} from '../../core/schema.ts'
import { removeImage } from '../../core/uploads.ts'
import type { Tx } from '../../db/client.ts'
import { bans } from '../auth/schema.ts'
import { assertNameFree } from '../auth/service.ts'
import { widowSpouse } from '../chapel/service.ts'
import { releaseTribe } from '../tribes/service.ts'
import { nameChanges } from './schema.ts'

const valuesFor = <K extends string>(keys: readonly K[], value: number) =>
  Object.fromEntries(keys.map((key) => [key, value])) as Record<K, number>

/** Postać po restarcie: jak świeżo założona, ale jeszcze bez rasy, klasy i energii. */
const RESTARTED = {
  race: null,
  class: null,
  gender: null,
  deity: null,
  homeland: null,
  location: 'altara',
  level: 1,
  exp: 0,
  ap: 10,
  hp: 15,
  maxHp: 15,
  mana: 6,
  energy: 0,
  maxEnergy: 0,
  faith: 0,
  mapPieces: 0,
  ...valuesFor(STATS, 3),
  ...valuesFor(['attack', 'shooting', 'magic', 'dodge', ...ROGUE_SKILLS], 0.001),
  ...valuesFor(['leadership', ...CRAFT_SKILLS], 0.01),
  wins: 0,
  losses: 0,
  lastKilledId: null,
  lastKilledName: null,
  lastKilledById: null,
  lastKilledByName: null,
  blessing: null,
  blessingValue: 0,
  antidoteDynallca: 0,
  antidoteNutari: 0,
  antidoteIllani: 0,
  resurrectionCharm: 0,
  immune: false,
  corePass: false,
} as const satisfies Partial<Player>

const FRESH_GOLD = 10_000
const FRESH_RESOURCES = { mithril: 50, pine: 50 } as const

/** Zabiera cały majątek i zostawia tyle, ile dostaje nowy mieszkaniec. */
async function clearPossessions(tx: Tx, playerId: number): Promise<void> {
  await tx.delete(items).where(eq(items.ownerId, playerId))
  await tx.delete(potions).where(eq(potions.ownerId, playerId))
  await tx.delete(playerResources).where(eq(playerResources.playerId, playerId))
  for (const [resource, amount] of Object.entries(FRESH_RESOURCES)) {
    await giveResource(tx, playerId, resource as keyof typeof FRESH_RESOURCES, amount)
  }
  await tx.update(players).set({ gold: FRESH_GOLD, bank: 0 }).where(eq(players.id, playerId))
}

/**
 * Restart postaci. Zostają: ID, imię, hasło, e-mail, profil, reputacja, ranga, klan,
 * wiek, ekwipunek, złoto i surowce. `hard` (tylko władze) usuwa także majątek.
 */
export async function resetCharacter(tx: Tx, playerId: number, { hard }: { hard: boolean }): Promise<void> {
  await lockPlayer(tx, playerId)
  await tx.update(players).set(RESTARTED).where(eq(players.id, playerId))
  await tx
    .update(items)
    .set({ place: 'backpack' })
    .where(and(eq(items.ownerId, playerId), eq(items.place, 'equipped')))
  await tx.delete(playerSpells).where(eq(playerSpells.playerId, playerId))
  await tx.delete(jailSentences).where(eq(jailSentences.playerId, playerId))
  await tx.delete(encounters).where(eq(encounters.playerId, playerId))
  // Import w chwili użycia: `hooks.ts` wczytuje wszystkie moduły, także ten.
  const { moduleHooks } = await import('../hooks.ts')
  for (const hooks of moduleHooks) await hooks.resetPlayer?.(tx, playerId, hard)
  if (hard) await clearPossessions(tx, playerId)
  await publish(tx, playerTopic(playerId), 'me')
}

/** Usuwa konto bezpowrotnie. To, co gracz napisał publicznie, zostaje po „Martwej duszy”. */
export async function deleteCharacter(tx: Tx, playerId: number): Promise<void> {
  const { row } = await lockPlayer(tx, playerId)
  await resetCharacter(tx, playerId, { hard: true })
  await releaseTribe(tx, playerId)
  await widowSpouse(tx, row)
  await tx.update(players).set({ referrerId: null }).where(eq(players.referrerId, playerId))
  await tx.delete(bans).where(and(eq(bans.kind, 'id'), eq(bans.value, String(playerId))))
  await tx.delete(players).where(eq(players.id, playerId))
  await publish(tx, playerTopic(playerId), 'me')
  await removeImage(row.avatar)
}

/** Zmienia imię i odnotowuje to w historii. `byId` to przedstawiciel władz, null = sam gracz. */
export async function renamePlayer(
  tx: Tx,
  playerId: number,
  name: string,
  { byId = null, reason = '' }: { byId?: number | null; reason?: string } = {},
): Promise<void> {
  const player = await lockPlayer(tx, playerId)
  if (name === player.name) fail('Postać już nosi to imię.')
  await assertNameFree(tx, name, playerId)
  await tx
    .insert(nameChanges)
    .values({ playerId, oldName: player.name, newName: name, changedById: byId, reason })
  await player.update({ name })
}

/** Awatar nadawany z rasą i płcią; wraca, gdy gracz usunie własny. */
export const defaultAvatar = ({ race, gender }: Pick<Player, 'race' | 'gender'>): string | null =>
  race && gender ? `default/${race}_${gender === 'female' ? 'f' : 'm'}.png` : null

export async function setAvatar(tx: Tx, playerId: number, avatar: string | null): Promise<string | null> {
  const player = await lockPlayer(tx, playerId)
  const replaced = player.row.avatar
  await player.update({ avatar })
  return replaced
}
