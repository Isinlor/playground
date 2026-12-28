import type { QuestPlace, QuestSettings } from '../dsl.ts'

/** Przygody z kanałów. Szansę dodatkowo zmniejsza szczęście losowane przy każdym zwiedzaniu. */
export const IN_SEWERS: QuestSettings = { enabled: true, place: 'sewers', chance: 50, day: null }

/** Zadanie, którego czas minął: czeka, aż władze włączą je w panelu zadań. */
export const retired = (place: QuestPlace, chance = 100): QuestSettings => ({
  enabled: false,
  place,
  chance,
  day: null,
})
