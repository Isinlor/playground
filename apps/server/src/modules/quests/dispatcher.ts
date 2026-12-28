import { isTown, PLACES } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { rng } from '../../core/rng.ts'
import type { Player } from '../../core/schema.ts'
import { getEncounter } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import { env } from '../../env.ts'
import { QUEST_PLACE_KEYS, QUEST_PLACES, type Quest, type QuestPlace, type QuestSettings } from './dsl.ts'
import { beginQuest } from './journey.ts'
import { QUESTS } from './registry.ts'
import { questSettings, takenQuests } from './schema.ts'

/** Dawny QuestDispatcher: które zadania czekają na gracza i gdzie. */

const calendarDay = new Intl.DateTimeFormat('en-CA', {
  month: '2-digit',
  day: '2-digit',
  timeZone: env.TZ_GAME,
})

/** Obowiązujące ustawienia wszystkich zadań: domyślne, chyba że władze je zmieniły. */
export async function allSettings(tx: Executor): Promise<Map<string, QuestSettings>> {
  const changed = new Map((await tx.select().from(questSettings)).map((row) => [row.quest, row]))
  return new Map(
    Object.entries(QUESTS).map(([id, { defaults }]) => {
      const row = changed.get(id)
      return [id, row ? { ...row, place: row.place as QuestPlace } : defaults]
    }),
  )
}

export async function takenBy(tx: Executor, playerId: number): Promise<Set<string>> {
  const rows = await tx
    .select({ quest: takenQuests.quest })
    .from(takenQuests)
    .where(eq(takenQuests.playerId, playerId))
  return new Set(rows.map(({ quest }) => quest))
}

interface OpenQuest extends QuestSettings {
  id: string
  quest: Quest
  /** Spełnia dodatkowy warunek zadania, np. „tylko nowi gracze”. */
  suits: boolean
}
/** Włączone zadania, których gracz jeszcze nie ma za sobą, w kolejności pierwszeństwa. */
export async function openQuests(tx: Executor, player: Player): Promise<OpenQuest[]> {
  const [settings, taken] = [await allSettings(tx), await takenBy(tx, player.id)]
  const today = calendarDay.format(new Date())
  return Object.entries(QUESTS)
    .map(([id, quest]) => ({
      id,
      quest,
      ...settings.get(id)!,
      suits: quest.when?.(player, taken) ?? true,
    }))
    .filter(
      ({ id, quest, enabled, chance, day }) =>
        enabled && chance > 0 && (day ?? today) === today && (quest.repeatable || !taken.has(id)),
    )
}

/** Zadania, które mogą się same zacząć w którymś z podanych miejsc. */
async function lurking(tx: Executor, player: Player, places: readonly string[]): Promise<OpenQuest[]> {
  if (player.hp <= 0) return []
  const open = await openQuests(tx, player)
  return open.filter(({ quest, place, suits }) => !quest.teaser && suits && places.includes(place))
}

/** Miejsca, w których jest gracz oglądający stronę `path`. Kanały trzeba zwiedzać, nie tylko oglądać. */
function placesOf(player: Player, path: string): QuestPlace[] {
  return QUEST_PLACE_KEYS.filter((place) => {
    if (place === 'anywhere') return true
    if (place === 'sewers' || PLACES[place].path !== path) return false
    const { at } = QUEST_PLACES[place]
    return at === 'town' ? isTown(player.location) : (at ?? player.location) === player.location
  })
}

/** Zaproszenia do zadań na stronie `path` oraz odpowiedź, czy jakieś może się tu zacząć samo. */
export async function questTeasers(
  tx: Executor,
  player: Player,
  path: string,
): Promise<{ teasers: { id: string; teaser: string }[]; mayStart: boolean }> {
  if (player.hp <= 0) return { teasers: [], mayStart: false }
  const places = placesOf(player, path)
  const here = (await openQuests(tx, player)).filter(({ place, suits }) => suits && places.includes(place))
  return {
    teasers: here.flatMap(({ id, quest }) => (quest.teaser ? [{ id, teaser: quest.teaser }] : [])),
    mayStart: here.some(({ quest }) => !quest.teaser),
  }
}

/** Zadania z zaproszeniem; ze strony „Zadanie” można je zacząć zawsze. */
export async function voluntaryQuests(tx: Executor, player: Player) {
  const open = await openQuests(tx, player)
  return open.filter(({ quest }) => quest.teaser).map(({ id, quest }) => ({ id, title: quest.title }))
}

/**
 * Szczęście poszukiwacza w kanałach: zwykle żadne, a gdy liczba logowań dzieli się przez wylosowaną,
 * dowolny ułamek pełnej szansy.
 */
function sewerLuck(logins: number): number {
  const FULL = 500
  return logins % rng.int(5, 15) === 0 ? rng.int(1, FULL) / FULL : 0
}

async function meetOneOf(actor: Actor, quests: OpenQuest[], luck: number): Promise<string | null> {
  if (luck === 0) return null
  const met = quests.find(({ chance }) => rng.int(1, 100) <= chance * luck)
  return met ? beginQuest(actor, met.id) : null
}

/**
 * Może rozpocząć zadanie przypisane do miejsca, w którym gracz właśnie się rozgląda (`'sewers'`,
 * `'forest'`, `'mountains'`…). Zwraca ścieżkę dla `goto` albo null. Kto nie ma już czego spotkać,
 * nie zużywa żadnych rzutów `rng`.
 */
export async function startRandomQuest(actor: Actor, place: string): Promise<string | null> {
  if (await getEncounter(actor.tx, actor.id)) return null
  const quests = await lurking(actor.tx, actor.row, [place])
  if (!quests.length) return null
  return meetOneOf(actor, quests, place === 'sewers' ? sewerLuck(actor.row.logins) : 1)
}

/** Gracz wszedł na stronę `path`: może tu na niego czekać zadanie. */
export async function visitPage(actor: Actor, path: string): Promise<string | null> {
  if (await getEncounter(actor.tx, actor.id)) return null
  return meetOneOf(actor, await lurking(actor.tx, actor.row, placesOf(actor.row, path)), 1)
}
