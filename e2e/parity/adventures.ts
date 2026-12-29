import { and, eq, isNull } from 'drizzle-orm'
import { type LegacyPlayer, legacyRows, legacyRun } from './legacy.ts'
import { type ModernPlayer, modernDb, type Outcome, schema } from './modern.ts'
import type { Pair } from './scenario.ts'
import type { State } from './state.ts'

/** Skarb i przebiegi przygód, które scenariusze ustawiają jednakowo w obu grach. */

const { setSetting, getSetting } = await import('@orodlin/server/core/settings')
const { saveEncounter, getEncounter } = await import('@orodlin/server/core/world')
const { findMonster } = await import('@orodlin/server/modules/combat/service')
const { PLACES } = await import('@orodlin/shared')

/** Pula kawałków mapy skarbów i to, czy ktoś zdobył już w tej erze skarb zza Portalu. */
export async function setTreasure({ maps = 100, taken = false } = {}): Promise<void> {
  await legacyRun(
    [
      `UPDATE settings SET value='${maps}' WHERE setting='maps'`,
      `UPDATE settings SET value='${taken ? 'sword' : ''}' WHERE setting='item'`,
      `UPDATE settings SET value='${taken ? 1 : ''}' WHERE setting='player'`,
    ].join(';'),
  )
  await setSetting(modernDb, 'maps', maps)
  await setSetting(modernDb, 'portalPrize', taken ? 'sword' : null)
  await setSetting(modernDb, 'heroId', taken ? 1 : null)
}
export async function treasure() {
  const rows = await legacyRows<{ setting: string; value: string }>(
    "SELECT setting, value FROM settings WHERE setting IN ('maps', 'item', 'player')",
  )
  const legacy = Object.fromEntries(rows.map(({ setting, value }) => [setting, value]))
  const describe = (maps: number, prize: string | null, hero: boolean): Record<string, number> => ({
    'pula map': maps,
    [`skarb: ${prize || 'czeka'}`]: 1,
    'jest bohater': Number(hero),
  })
  return {
    legacy: describe(Number(legacy.maps), legacy.item ?? null, Number(legacy.player) > 0),
    modern: describe(
      await getSetting(modernDb, 'maps'),
      await getSetting(modernDb, 'portalPrize'),
      (await getSetting(modernDb, 'heroId')) !== null,
    ),
  }
}

/** Nowa gra pokazuje graczowi skarbiec, jakby właśnie pokonał Strażnika; PHP nie sprawdza zwycięstwa. */
export const seeTreasure = ({ id }: ModernPlayer): Promise<void> =>
  saveEncounter(modernDb, id, { kind: 'treasure', path: PLACES.portal.path, state: {} })
const HERO_ROLE = 19
/** Zapomina, że gracz kiedykolwiek był bohaterem. */
export async function forgetHeroes({ legacy, modern }: Pair): Promise<void> {
  await legacyRun(
    `DELETE FROM rbacUsersGroups WHERE userId=${legacy.id}; DELETE FROM halloffame WHERE newid=${legacy.id};
     DELETE FROM updates WHERE starter='Herold'`,
  )
  await modernDb.delete(schema.playerRoles).where(eq(schema.playerRoles.playerId, modern.id))
  await modernDb.delete(schema.famousHeroes).where(eq(schema.famousHeroes.playerId, modern.id))
  await modernDb.delete(schema.updates).where(isNull(schema.updates.authorId))
}
/** Sława bohatera i los skarbu. */
export async function heroes({ legacy, modern }: Pair) {
  const [row] = await legacyRows<Record<string, number>>(
    `SELECT (SELECT count(*) FROM rbacUsersGroups WHERE userId=${legacy.id} AND groupId=${HERO_ROLE}) AS ranga,
       (SELECT count(*) FROM halloffame WHERE newid=${legacy.id}) AS 'galeria sław',
       (SELECT count(*) FROM updates WHERE starter='Herold') AS ogłoszenie`,
  )
  const world = await treasure()
  const { playerRoles, famousHeroes, updates } = schema
  return {
    legacy: { ...world.legacy, ...row },
    modern: {
      ...world.modern,
      ranga: await modernDb.$count(
        playerRoles,
        and(eq(playerRoles.playerId, modern.id), eq(playerRoles.roleId, HERO_ROLE)),
      ),
      'galeria sław': await modernDb.$count(famousHeroes, eq(famousHeroes.playerId, modern.id)),
      ogłoszenie: await modernDb.$count(updates, isNull(updates.authorId)),
    },
  }
}

export type Ground = 'forest' | 'mountains' | 'beach' | 'cave' | 'shaft'
/** Obu graczom staje na drodze ten sam potwór. */
export async function meet({ legacy, modern }: Pair, ground: Ground, monster: number, pack?: number) {
  await legacyRun(`UPDATE players SET fight=${monster} WHERE id=${legacy.id}`)
  const { level } = (await modern.take()).player
  const [{ packSize }] = (await modernDb
    .select({ packSize: schema.players.packSize })
    .from(schema.players)
    .where(eq(schema.players.id, modern.id))) as [{ packSize: number }]
  const count = pack ?? (ground === 'shaft' ? 1 : packSize)
  await saveEncounter(modernDb, modern.id, {
    kind: 'meeting',
    path: PLACES[ground === 'shaft' ? 'shaft' : 'expedition'].path,
    state: { ground, foe: await findMonster(modernDb, monster, { level: level! }), count },
  })
}

const PIRATE = 131
/** W PHP liczebność bandy siedzi w sesji, więc trzeba wędrować, aż trafi się właściwa. */
export async function meetPirates(pair: Pair, state: State, wanted: (count: number) => boolean) {
  const { legacy } = pair
  for (;;) {
    await legacyRun(`UPDATE players SET energy=1000, fight=0 WHERE id=${legacy.id}`)
    const page = await legacy.open('explore.php?action=cave', { amount: 100 })
    const count = Number(/Pirat \((\d)\)/.exec(page)?.[1] ?? 0)
    if (!wanted(count)) continue
    await legacy.put(state)
    return meet(pair, 'cave', PIRATE, count)
  }
}

/** Nowa gra stawia gracza przed strażnikiem Mostu Śmierci. */
export const meetBridgeKeeper = ({ id }: ModernPlayer): Promise<void> =>
  saveEncounter(modernDb, id, {
    kind: 'bridge',
    path: PLACES.expedition.path,
    state: { tale: 0, riddles: [], answered: 0 },
  })

// --- walka turowa ----------------------------------------------------------------------------------
const isFighting = async ({ id }: LegacyPlayer): Promise<boolean> => {
  const [row] = await legacyRows<{ fight: number }>(`SELECT fight FROM players WHERE id=${id}`)
  return row!.fight !== 0
}
/** Zamyka skończoną walkę turową; w PHP dzieje się to samo z siebie. */
export async function closeFight(player: ModernPlayer): Promise<Outcome | undefined> {
  const { data } = await player.ask('combat.fight.state')
  return (data as { result: unknown } | null)?.result ? player.act('combat.fight.leave') : undefined
}
/** Powtarza jeden ruch aż do końca walki. Zwraca jej ostatnią stronę. */
export async function fightOn(player: LegacyPlayer, path: string, action: string): Promise<string> {
  let page = ''
  while (await isFighting(player)) page = await player.open(path, { action, monster: 0 })
  return page
}
export async function fightOnModern(player: ModernPlayer, action: object): Promise<Outcome> {
  for (;;) {
    const end = await closeFight(player)
    if (end) return end
    const { ok, message } = await player.act('combat.fight.act', { action })
    if (!ok) throw new Error(message)
  }
}

interface MeetingState {
  foe: { id: number }
  count: number
}
interface FightState {
  foes: { spec: { id: number | null }; name: string; hp: number }[]
}
/** Numery, pod którymi PHP zapisuje przeciwników spoza tabeli potworów. */
const SPECIAL_FOES: Record<string, number> = { Bandyta: 99999, 'Strażnik Skarbu': 999 }
/**
 * Co zatrzymało graczy w drodze: potwór na niej, trwająca walka albo strażnik Mostu Śmierci. Liczebność
 * bandy, życie wrogów i strażnika widać w PHP tylko na stronie, więc bez niej nie ma ich z czym porównać.
 */
export async function interruptions({ legacy, modern }: Pair, page?: string) {
  const [row] = await legacyRows<{ fight: number }>(`SELECT fight FROM players WHERE id=${legacy.id}`)
  const encounter = await getEncounter(modernDb, modern.id)
  const old: Record<string, number> = {}
  const now: Record<string, number> = {}
  if (row!.fight) old[`potwór ${row!.fight}`] = 1
  if (encounter?.kind === 'meeting') now[`potwór ${(encounter.state as MeetingState).foe.id}`] = 1
  if (encounter?.kind === 'fight') {
    const [foe] = (encounter.state as FightState).foes
    now[`potwór ${foe!.spec.id ?? SPECIAL_FOES[foe!.name]}`] = 1
  }
  if (page === undefined) return { legacy: old, modern: now }

  const band = /Pirat \((\d)\)/.exec(page)
  if (band) old[`piratów ${band[1]}`] = 1
  const foes = [...page.matchAll(/<option value="\d" ?(?:selected)?>[^<]+ \d+ [^:<]+: (\d+)<\/option>/g)]
  if (foes.length) {
    old['wrogów w walce'] = foes.length
    old['życie wrogów'] = foes.reduce((sum, [, hp]) => sum + Number(hp), 0)
  }
  if (page.includes('step=first')) old['strażnik mostu'] = 1
  if (encounter?.kind === 'meeting') {
    const { foe, count } = encounter.state as MeetingState
    if (foe.id === PIRATE) now[`piratów ${count}`] = 1
  }
  if (encounter?.kind === 'fight') {
    const { foes } = encounter.state as FightState
    now['wrogów w walce'] = foes.length
    now['życie wrogów'] = foes.reduce((sum, { hp }) => sum + hp, 0)
  }
  if (encounter?.kind === 'bridge') now['strażnik mostu'] = 1
  return { legacy: old, modern: now }
}
