import type { LegacyPlayer } from './legacy.ts'
import type { ModernPlayer } from './modern.ts'
import type { State, WorldEventState } from './state.ts'

/** Jedna akcja wykonana w obu grach z tego samego stanu. */
export interface Scenario {
  name: string
  state: Partial<State>
  /** Ile powtórzeń; akcje losowe potrzebują setek, żeby porównać rozkłady. */
  trials?: number
  /** Zdarzenia świata, które trwają podczas scenariusza. */
  events?: WorldEventState[]
  /** Dodatkowe przygotowanie świata przed każdą próbą. */
  before?: (players: Pair) => Promise<unknown>
  /** Sprzątanie po każdej próbie, np. po klanie, który znalazłby się w następnych scenariuszach. */
  after?: (players: Pair) => Promise<unknown>
  legacy: (player: LegacyPlayer) => Promise<unknown>
  modern: (player: ModernPlayer) => Promise<unknown>
  /** Dodatkowe cechy świata do porównania, np. stan klanu. */
  extra?: (players: Pair) => Promise<{ legacy: Traits; modern: Traits }>
  /** Obie gry mają odmówić i niczego nie zmienić. */
  refused?: boolean
  /** Uzasadnione różnice: cecha → powód. */
  accepted?: Record<string, string>
  /** Świata nie da się dzielić, więc scenariusz idzie na jednej parze graczy. */
  serial?: boolean
}
type Traits = Record<string, number | string>
export interface Pair {
  legacy: LegacyPlayer
  modern: ModernPlayer
}
export const scenarios: Scenario[] = []
export const scenario = (definition: Scenario) => void scenarios.push(definition)
