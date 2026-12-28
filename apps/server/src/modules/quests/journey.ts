import { PLACES } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import type { ActionResult } from '../../core/trpc.ts'
import { endEncounter, getEncounter, imprison, saveEncounter } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import { findMonster, onFightEnd, startTurnFight } from '../combat/service.ts'
import type { Changes, FightNode, Quest } from './dsl.ts'
import { enter, isRight, RIDDLE_ATTEMPTS, type ScreenNode, screenOf } from './engine.ts'
import { QUESTS } from './registry.ts'
import { takenQuests } from './schema.ts'

/** Trwające zadanie gracza, zapisane jako przebieg (`encounters`). */

export const QUEST_KIND = 'quest'
const QUEST_PATH = PLACES.quest.path
const FIGHT_ENERGY = 1
const NO_QUEST = 'Nie jesteś w trakcie wykonywania żadnej przygody!'

interface QuestState {
  quest: string
  node: string
  /** Która to próba odpowiedzi na zagadkę. */
  attempt: number
  /** Co przyniosło wejście na obecny ekran. */
  changes: Changes
}
interface Journey {
  state: QuestState
  quest: Quest
  screen: ScreenNode
}

export async function getJourney(tx: Executor, playerId: number): Promise<Journey | null> {
  const encounter = await getEncounter(tx, playerId)
  if (encounter?.kind !== QUEST_KIND) return null
  const state = encounter.state as QuestState
  const quest = must(QUESTS[state.quest])
  return { state, quest, screen: screenOf(quest, state.node) }
}

const save = (actor: Actor, state: QuestState) =>
  saveEncounter(actor.tx, actor.id, { kind: QUEST_KIND, path: QUEST_PATH, state })

export async function beginQuest(actor: Actor, id: string): Promise<string> {
  await goTo(actor, id, must(QUESTS[id]).start)
  return QUEST_PATH
}

/** Przenosi gracza na ekran `key`. Zwraca opis awansu, jeśli przyniosło go zdobyte doświadczenie. */
async function goTo(actor: Actor, id: string, key: string): Promise<string> {
  const quest = must(QUESTS[id])
  const { node, changes } = enter(quest, key, actor.row)
  const promotion = await applyChanges(actor, changes)
  if (screenOf(quest, node).type === 'end') {
    await actor.tx.insert(takenQuests).values({ playerId: actor.id, quest: id }).onConflictDoNothing()
  }
  // Zapis na końcu: wyrok lochów zamyka wszystkie przebiegi, a gracz musi jeszcze doczytać zakończenie.
  await save(actor, { quest: id, node, attempt: 1, changes })
  return promotion
}

async function applyChanges(actor: Actor, changes: Changes): Promise<string> {
  const { hp = 0, mana = 0, energy = 0, gold = 0, exp = 0, resources = {}, location, jail } = changes
  const { row } = actor
  await actor.update({
    hp: row.hp + hp,
    mana: row.mana + mana,
    energy: Math.round((row.energy + energy) * 100) / 100,
    gold: row.gold + gold,
    ...(location && { location }),
  })
  for (const [resource, amount] of Object.entries(resources)) {
    await actor.give(resource as keyof typeof resources, amount)
  }
  if (jail) await imprison(actor.tx, actor, jail)
  return actor.gainExp(exp)
}

export type QuestMove =
  | { type: 'next' }
  | { type: 'choose'; option: number }
  | { type: 'answer'; answer: string }
  | { type: 'fight' }

/** Ruch gracza na ekranie `node`; nazwa ekranu chroni przed ruchem z nieaktualnej strony. */
export async function moveInQuest(actor: Actor, node: string, move: QuestMove): Promise<ActionResult> {
  const { state, screen } = must(await getJourney(actor.tx, actor.id), NO_QUEST)
  if (state.node !== node) fail('Ta opowieść potoczyła się już dalej.')
  const advance = async (key: string) => ({ message: await goTo(actor, state.quest, key) })

  if (move.type === 'next' && screen.type === 'text') return advance(screen.next)
  if (move.type === 'choose' && screen.type === 'choice') {
    return advance(must(screen.options[move.option], 'Nie masz takiego wyboru.').to)
  }
  if (move.type === 'answer' && screen.type === 'riddle') {
    if (isRight(screen.answer, move.answer)) return advance(screen.pass)
    if (state.attempt >= RIDDLE_ATTEMPTS) return advance(screen.fail)
    await save(actor, { ...state, attempt: state.attempt + 1, changes: {} })
    return { message: 'To zła odpowiedź.', tone: 'danger' }
  }
  if (move.type === 'fight' && screen.type === 'fight') return startQuestFight(actor, state, screen)
  return fail('Nie możesz teraz tego zrobić.')
}

async function startQuestFight(
  actor: Actor,
  state: QuestState,
  { monsters }: FightNode,
): Promise<ActionResult> {
  actor.requireAlive('Nie możesz walczyć, ponieważ jesteś martwy!')
  // Przygoda nie czeka, aż gracz odpocznie, więc walka może go wpędzić w dług.
  await applyChanges(actor, { energy: -FIGHT_ENERGY })
  const enemies = []
  for (const id of monsters) enemies.push(await findMonster(actor.tx, id, actor.row))
  const goto = await startTurnFight(actor, enemies, {
    returnTo: QUEST_PATH,
    origin: QUEST_KIND,
    data: state,
    pace: 'quest',
  })
  return { message: '', goto }
}
onFightEnd(QUEST_KIND, async (actor, { outcome, data }) => {
  const { quest, node } = data as QuestState
  const screen = screenOf(must(QUESTS[quest]), node) as FightNode
  const ending = screen[outcome === 'escape' ? 'draw' : outcome]
  return { message: await goTo(actor, quest, ending), goto: QUEST_PATH }
})

/** Przerywa przygodę. Gdy dalej jest już tylko zakończenie, los się dopełnił i nie da się przed nim uciec. */
export async function forfeitQuest(actor: Actor): Promise<ActionResult> {
  const { state, quest, screen } = must(await getJourney(actor.tx, actor.id), NO_QUEST)
  if (screen.type === 'end') fail('Ta przygoda dobiegła już końca.')
  const sealed = screen.type === 'text' && quest.nodes[screen.next]!.type === 'end'
  return { message: await goTo(actor, state.quest, sealed ? screen.next : 'forfeit') }
}

/** Gracz przeczytał zakończenie i wraca do gry. */
export async function leaveQuest(actor: Actor): Promise<ActionResult> {
  const { screen } = must(await getJourney(actor.tx, actor.id), NO_QUEST)
  if (screen.type !== 'end') return fail('Ta przygoda jeszcze trwa.')
  await endEncounter(actor.tx, actor.id)
  return { message: '', goto: PLACES[screen.goto].path }
}
