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
  legacy: (player: LegacyPlayer) => Promise<unknown>
  modern: (player: ModernPlayer) => Promise<unknown>
  /** Sprzątanie po każdej próbie, gdy zmieniła w świecie coś, co przeszkadzałoby innym scenariuszom. */
  after?: (players: Pair) => Promise<unknown>
  /** Dodatkowe cechy świata do porównania, np. stan klanu; oglądane przed akcją i po niej. */
  extra?: (players: Pair) => Promise<Record<'legacy' | 'modern', Record<string, number | string>>>
  /** Obie gry mają odmówić i niczego nie zmienić. */
  refused?: boolean
  /** Uzasadnione różnice: cecha → powód. */
  accepted?: Record<string, string>
  /** Świata nie da się dzielić, więc scenariusz idzie na jednej parze graczy. */
  serial?: boolean
}
export interface Pair {
  legacy: LegacyPlayer
  modern: ModernPlayer
}
export const scenarios: Scenario[] = []
export const scenario = (definition: Scenario) => void scenarios.push(definition)
