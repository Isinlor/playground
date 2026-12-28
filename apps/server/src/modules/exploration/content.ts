import { formatNumber } from '@orodlin/shared'
import { rng } from '../../core/rng.ts'
import { content } from '../../core/seed.ts'

export type Underground = 'sewers' | 'shaft'
export type StoryKind = 'empty' | 'energy' | 'gold' | 'mithril' | 'astral' | 'herbs' | 'wood' | 'trap'
interface Story {
  /** Podziemia, w których opowieść się wydarza; null = w każdych. */
  place: Underground | null
  kind: StoryKind
  text: string
}
export interface Riddle {
  question: string
  answer: string
}
/** Spotkanie na Moście Śmierci: propozycja, skutek złej odpowiedzi i skutek trzech dobrych. */
interface BridgeTale {
  offer: string
  failure: string
  success: string
}

const STORIES = await content<Story>('underground-stories')
export const RIDDLES: readonly Riddle[] = await content<Riddle>('riddles')
export const BRIDGE_TALES: readonly BridgeTale[] = await content<BridgeTale>('bridge-of-death')

/** Losuje opowieść o wędrówce; `amount` trafia w miejsce znacznika {n}. */
export function tell(place: Underground, kind: StoryKind, amount = 0): string {
  const fitting = STORIES.filter((story) => story.kind === kind && (story.place ?? place) === place)
  return rng.pick(fitting).text.replace('{n}', formatNumber(amount))
}
