import { and, eq } from 'drizzle-orm'
import { legacyPhp } from './events.ts'
import { type LegacyPlayer, legacyRows, legacyRun } from './legacy.ts'
import { type ModernPlayer, modernDb, type Outcome, schema } from './modern.ts'
import type { Pair } from './scenario.ts'

/** Przygody w obu grach. PHP trzyma ich przebieg w sesji, a w bazie zapisuje tylko, które są już za graczem. */

const { getEncounter, saveEncounter } = await import('@orodlin/server/core/world')
const { QUESTS } = await import('@orodlin/server/modules/quests/registry')
const { PLACES } = await import('@orodlin/shared')

/** Przygody, które mogą spotkać gracza w PHP: nasz klucz → plik starej gry. */
export const LEGACY_QUESTS = {
  'sewer-corridor': 'miniquests/mquest_1',
  'sewer-boulder': 'miniquests/mquest_2',
  'sewer-lightning': 'miniquests/mquest_3',
  'sewer-casket': 'miniquests/mquest_4',
  'sewer-wanderer': 'miniquests/mquest_5',
  'sewer-shrine': 'miniquests/mquest_6',
  'sewer-study': 'miniquests/mquest_7',
  sniedziad: 'globalquests/sniedziad',
  'first-steps': 'tutorial/tutorial_obowiazkowy',
  tutorial: 'tutorial/tutorial',
} as const
export type QuestId = keyof typeof LEGACY_QUESTS
export const SEWER_QUESTS = (Object.keys(LEGACY_QUESTS) as QuestId[]).filter((id) => id.startsWith('sewer-'))

const awaited = new WeakMap<LegacyPlayer, QuestId[]>()
/** Na obu graczy czekają podane przygody, a liczba logowań jest taka, jak trzeba. */
export async function awaitQuests({ legacy, modern }: Pair, quests: QuestId[], logins = 50): Promise<void> {
  await legacy.login()
  awaited.set(legacy, quests)
  const { players, takenQuests } = schema
  await legacyRun(`UPDATE players SET logins=${logins} WHERE id=${legacy.id}`)
  await modernDb.update(players).set({ logins }).where(eq(players.id, modern.id))
  for (const quest of quests) {
    await legacyRun(
      `DELETE FROM taken_quests WHERE player_id=${legacy.id} AND quest='${LEGACY_QUESTS[quest]}'`,
    )
    await modernDb
      .delete(takenQuests)
      .where(and(eq(takenQuests.playerId, modern.id), eq(takenQuests.quest, quest)))
  }
}
/** Obaj gracze znów mają wszystkie przygody za sobą i żadna się nie toczy. */
export async function forgetQuests({ legacy, modern }: Pair): Promise<void> {
  await legacyRun(
    [
      `DELETE FROM taken_quests WHERE player_id=${legacy.id}`,
      ...Object.values(LEGACY_QUESTS).map(
        (quest) => `INSERT INTO taken_quests (player_id, quest) VALUES (${legacy.id}, '${quest}')`,
      ),
      `UPDATE players SET logins=50 WHERE id=${legacy.id}`,
    ].join(';'),
  )
  await legacy.login()
  await modernDb
    .insert(schema.takenQuests)
    .values(Object.keys(LEGACY_QUESTS).map((quest) => ({ playerId: modern.id, quest })))
    .onConflictDoNothing()
  await modernDb.update(schema.players).set({ logins: 50 }).where(eq(schema.players.id, modern.id))
}

const takenLegacy = async ({ id }: LegacyPlayer): Promise<string[]> =>
  (await legacyRows<{ quest: string }>(`SELECT quest FROM taken_quests WHERE player_id=${id}`)).map(
    ({ quest }) => quest,
  )
/** Która przygoda się toczy, a które z oczekiwanych są już zakończone; na koniec sprząta po scenariuszu. */
export async function questProgress(pair: Pair) {
  const { legacy, modern } = pair
  const encounter = await getEncounter(modernDb, modern.id)
  const taken = await modernDb
    .select({ quest: schema.takenQuests.quest })
    .from(schema.takenQuests)
    .where(eq(schema.takenQuests.playerId, modern.id))
  const describe = (current: string | undefined, finished: string[]) => ({
    ...(current && { [`trwa ${current}`]: 1 }),
    ...Object.fromEntries(
      awaited
        .get(legacy)!
        .filter((quest) => finished.includes(quest))
        .map((quest) => [`zakończone: ${quest}`, 1]),
    ),
  })
  const known = Object.entries(LEGACY_QUESTS)
  const finished = await takenLegacy(legacy)
  const running = await legacyPhp(
    `session_id('${legacy.session}'); session_start(); echo '[' . @$_SESSION['questDispatch']['name'] . ']';`,
  )
  const progress = {
    legacy: describe(
      known.find(([, file]) => running.includes(`[${file}]`))?.[0],
      known.filter(([, file]) => finished.includes(file)).map(([quest]) => quest),
    ),
    modern: describe(
      encounter?.kind === 'quest' ? (encounter.state as { quest: string }).quest : undefined,
      taken.map(({ quest }) => quest),
    ),
  }
  await forgetQuests(pair)
  return progress
}

/** Wciąga obu graczy w przygodę, jakby właśnie na nią natrafili. */
export async function meetQuest(pair: Pair, quest: QuestId): Promise<void> {
  const { legacy, modern } = pair
  await awaitQuests(pair, [quest])
  await legacyPhp(
    `session_id('${legacy.session}'); session_start();
     $_SESSION['questDispatch'] = array('name' => '${LEGACY_QUESTS[quest]}'); session_write_close();`,
  )
  await saveEncounter(modernDb, modern.id, {
    kind: 'quest',
    path: PLACES.quest.path,
    state: { quest, node: QUESTS[quest]!.start, attempt: 1, changes: {} },
  })
}

const SCREEN = 'quest.php?action=quest'
/** Czyta przygodę do końca, a na rozdrożach wybiera kolejne z `options`. */
export async function readLegacyQuest(player: LegacyPlayer, options: number[], pages = 100): Promise<string> {
  const choices = [...options]
  const finished = (await takenLegacy(player)).length
  let page = ''
  for (let read = 0; read < pages; read++) {
    if ((await takenLegacy(player)).length > finished) break
    page = await player.open(page.includes('type="radio"') ? `${SCREEN}&option=${choices.shift()}` : SCREEN)
  }
  return page
}
export async function readModernQuest(player: ModernPlayer, options: number[], pages = 100): Promise<void> {
  const choices = [...options]
  for (let read = 1; read < pages; read++) {
    const { data } = await player.ask('quests.current')
    const { scene } = data as { scene: { node: string; type: string } }
    if (scene.type === 'end') break
    const move = scene.type === 'choice' ? { type: 'choose', option: choices.shift() } : { type: 'next' }
    const { ok, message } = await player.act('quests.move', { node: scene.node, move })
    if (!ok) throw new Error(message)
  }
}
export const leaveQuest = (player: ModernPlayer): Promise<Outcome> => player.act('quests.leave')
