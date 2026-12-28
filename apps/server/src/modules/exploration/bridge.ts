import { formatNumber, LOCATION_PATHS, PLACES } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import type { Player } from '../../core/schema.ts'
import { done } from '../../core/trpc.ts'
import { type Encounter, endEncounter, getEncounter, saveEncounter } from '../../core/world.ts'
import { BRIDGE_TALES, RIDDLES, type Riddle } from './content.ts'
import { describeLoot, type Loot } from './finds.ts'

/** Przebieg: gracz stoi przed strażnikiem Mostu Śmierci. */
export const BRIDGE = 'bridge'
const QUESTIONS = 3
const DEAD = 'Martwi nie odpowiadają na pytania.'

interface BridgeState {
  /** Numer opowieści w `BRIDGE_TALES`. */
  tale: number
  /** Wylosowane zagadki; puste, dopóki gracz się nie zgodzi. */
  riddles: Riddle[]
  answered: number
}

const save = (actor: Actor, state: BridgeState): Promise<void> =>
  saveEncounter(actor.tx, actor.id, { kind: BRIDGE, path: PLACES.expedition.path, state })

export async function reachBridge(actor: Actor): Promise<string> {
  await save(actor, { tale: rng.int(0, BRIDGE_TALES.length - 1), riddles: [], answered: 0 })
  return 'Ktoś stoi ci na drodze i ma dla ciebie propozycję.'
}

const PRAISE = [
  () => 'Dobrze, oto pierwsze pytanie:',
  (answered: string) => `Doskonale, ${answered} na pierwsze pytanie! Oto drugie pytanie:`,
  (answered: string) =>
    `Doskonale, ${answered} na drugie pytanie! Cóż za niezwykła inteligencja! Oto trzecie pytanie:`,
]

export function describeBridge(encounter: Encounter | null, player: Pick<Player, 'gender'>) {
  if (encounter?.kind !== BRIDGE) return null
  const { tale, riddles, answered } = encounter.state as BridgeState
  const riddle = riddles[answered]
  const verb = player.gender === 'female' ? 'odpowiedziałaś' : 'odpowiedziałeś'
  return riddle
    ? { offer: null, praise: PRAISE[answered]!(verb), question: riddle.question }
    : { offer: BRIDGE_TALES[tale]!.offer, praise: null, question: null }
}

async function current(actor: Actor): Promise<BridgeState> {
  const encounter = await getEncounter(actor.tx, actor.id)
  return (encounter?.state as BridgeState | undefined) ?? fail('Nikt tu na ciebie nie czeka.')
}

export async function acceptChallenge(actor: Actor) {
  const state = await current(actor)
  actor.requireAlive(DEAD)
  if (state.riddles.length) fail('Pytania już padły. Nie ma odwrotu.')
  const pool = [...RIDDLES]
  const riddles = Array.from({ length: QUESTIONS }, () => pool.splice(rng.int(0, pool.length - 1), 1)[0]!)
  await save(actor, { ...state, riddles })
  return done('Podejmujesz wyzwanie.', { tone: 'info' })
}
export async function declineChallenge(actor: Actor) {
  const { riddles } = await current(actor)
  if (!actor.alive) {
    // Gracza zabił ktoś inny, gdy ten stał przed mostem.
    await endEncounter(actor.tx, actor.id)
    return done('Postać w kapturze pochyla się nad twoim ciałem, kręci głową i odchodzi.', {
      tone: 'info',
      goto: LOCATION_PATHS[actor.row.location],
    })
  }
  if (riddles.length) fail('Pytania już padły. Nie ma odwrotu.')
  await endEncounter(actor.tx, actor.id)
  return done('Rezygnujesz z wyzwania i idziesz dalej.', { tone: 'info' })
}

/** Wielkość liter, odstępy i znak dziesiętny nie mają znaczenia. */
const normalized = (answer: string): string =>
  answer.trim().toLocaleLowerCase('pl').replace(/\s+/g, ' ').replace(',', '.')

export async function answerRiddle(actor: Actor, answer: string) {
  const state = await current(actor)
  actor.requireAlive(DEAD)
  const riddle = state.riddles[state.answered] ?? fail('Nikt jeszcze o nic nie zapytał.')
  const tale = BRIDGE_TALES[state.tale]!
  if (normalized(answer) !== normalized(riddle.answer)) {
    await actor.update({ hp: 0 })
    await endEncounter(actor.tx, actor.id)
    return done('Zła odpowiedź. Giniesz!', { tone: 'danger', story: tale.failure })
  }
  if (state.answered + 1 < QUESTIONS) {
    await save(actor, { ...state, answered: state.answered + 1 })
    return done('Dobra odpowiedź!', { story: null })
  }
  await endEncounter(actor.tx, actor.id)
  const reward = await payReward(actor)
  const answered = actor.gendered('odpowiedziałeś', 'odpowiedziałaś')
  return done(`Doskonale, ${answered} na trzecie pytanie! Nie minie cię nagroda. ${reward}`, {
    story: tale.success,
  })
}

/** Każda nagroda to `amount` × mnożnik; `amount` rośnie z pierwiastkiem poziomu. */
const MINERALS: [Loot, number][] = [
  ['adamantium', 10],
  ['crystal', 5],
  ['meteor', 2.5],
]
const HERBS: [Loot, number][] = [
  ['illani', 40],
  ['illanias', 30],
  ['nutari', 20],
  ['dynallca', 10],
]
const GOLD = 1000

async function payReward(actor: Actor): Promise<string> {
  const kind = rng.pick(['energy', 'gold', 'minerals', 'herbs'] as const)
  const scale = Math.ceil(Math.sqrt(actor.row.level))
  const amount = 3 * rng.int(Math.ceil(scale / 2), scale)
  if (kind === 'energy') {
    await actor.update({ energy: actor.row.energy + amount })
    return `Ogarnia cię przypływ wewnętrznej mocy. Otrzymujesz [b]${amount}[/b] energii.`
  }
  if (kind === 'gold') {
    await actor.earn(GOLD * amount)
    return `Zauważasz na ziemi sporych rozmiarów sakiewkę. Podnosisz ją i chowasz. Otrzymujesz [b]${formatNumber(GOLD * amount)}[/b] sztuk złota.`
  }
  const goods = (kind === 'minerals' ? MINERALS : HERBS).map(
    ([resource, rate]) => [resource, Math.ceil(rate * amount)] as const,
  )
  for (const [resource, count] of goods) await actor.give(resource, count)
  const sack =
    kind === 'minerals'
      ? 'Zauważasz na ziemi woreczek z minerałami szlachetnymi. Podnosisz go i chowasz skrzętnie do plecaka.'
      : 'Zauważasz na ziemi worek z ziołami. Podnosisz go i przeglądasz z zadowoleniem, po czym chowasz do plecaka.'
  return `${sack} Otrzymujesz: ${goods.map(([resource, count]) => describeLoot(resource, count)).join(', ')}.`
}
