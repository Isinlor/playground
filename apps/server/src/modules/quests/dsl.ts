import type { Location, PlaceKey, Resource } from '@orodlin/shared'
import type { Player } from '../../core/schema.ts'

/**
 * Zadanie to graf ekranów. Każde leży w osobnym pliku katalogu `quests/`, razem ze swoimi tekstami.
 *
 * Teksty to BBCode z trzema dodatkami: `{wszedłeś|weszłaś}` dobiera formę do płci bohatera, `{imię}`
 * to jego imię, a `{złoto}` i `{doświadczenie}` podają, ile właśnie zyskał lub stracił.
 */
export interface Quest<Node extends string = string> {
  title: string
  /** Zaproszenie pokazywane graczowi. Zadanie bez zaproszenia zaczyna się samo. */
  teaser?: string
  /** Można je przejść wiele razy. */
  repeatable?: boolean
  /** Dodatkowy warunek spotkania zadania. */
  when?: (player: Player, taken: ReadonlySet<string>) => boolean
  /** Ustawienia, które władze mogą zmienić w panelu zadań. */
  defaults: QuestSettings
  start: NoInfer<Node>
  /** Ekran `forfeit` to zakończenie dla gracza, który rezygnuje; bez niego obowiązuje wspólne. */
  nodes: Record<Node, QuestNode<NoInfer<Node>>>
}

/** Miejsca, w których może się zacząć zadanie: strony gry i dwa szczególne przypadki. */
export const QUEST_PLACES = {
  anywhere: 'Dowolne miejsce',
  sewers: 'Kanały (podczas zwiedzania)',
  city: 'Miasto',
  forest: 'Las Krętych Ścieżek',
  mountains: 'Góry Migotliwe',
  mountainMine: 'Górska kopalnia',
  updates: 'Wieści',
  gossip: 'Plotki',
  tavern: 'Tawerna',
  market: 'Targowisko',
  warehouse: 'Królewski Skład',
  monuments: 'Posągi',
  staff: 'Sala audiencyjna',
  temple: 'Świątynia',
  library: 'Biblioteka',
  jail: 'Lochy',
} as const satisfies Partial<Record<PlaceKey | 'anywhere', string>>
export type QuestPlace = keyof typeof QUEST_PLACES

export interface QuestSettings {
  enabled: boolean
  place: QuestPlace
  /** Szansa w procentach przy każdych odwiedzinach miejsca. */
  chance: number
  /** Jedyny dzień roku (`MM-DD`), w którym zadanie się pojawia. */
  day: string | null
}

export type QuestNode<Node extends string = string> =
  TextNode<Node> | ChoiceNode<Node> | TestNode<Node> | RiddleNode<Node> | FightNode<Node> | EndNode

interface Screen {
  /** Śródtytuł nad tekstem, np. rozdział poradnika. */
  heading?: string
  text: string
  image?: { src: string; alt: string }
  /** Skutki wejścia na ten ekran. */
  effects?: Changes | ((hero: Hero) => Changes)
}
export interface TextNode<Node extends string = string> extends Screen {
  type: 'text'
  next: Node
}
export interface ChoiceNode<Node extends string = string> extends Screen {
  type: 'choice'
  options: { label: string; to: Node /** Cena wyboru w złocie. */; cost?: number }[]
}
/** Cichy test cech: gracz od razu widzi ekran, na który prowadzi wynik. */
export interface TestNode<Node extends string = string> {
  type: 'test'
  passes: (hero: Hero) => boolean
  pass: Node
  fail: Node
}
export interface RiddleNode<Node extends string = string> extends Screen {
  type: 'riddle'
  answer: string
  pass: Node
  fail: Node
}
export interface FightNode<Node extends string = string> extends Screen {
  type: 'fight'
  /** Numery potworów z bestiariusza; powtórzenie numeru to kolejny taki sam przeciwnik. */
  monsters: number[]
  victory: Node
  defeat: Node
  draw: Node
  escape: Node
}
export interface EndNode extends Screen {
  type: 'end'
  goto: PlaceKey
}

/** Cechy bohatera, od których może zależeć przebieg zadania. */
export type Hero = Pick<
  Player,
  'level' | 'hp' | 'mana' | 'energy' | 'gold' | 'speed' | 'agility' | 'intelligence'
>

/** Co się zmienia: przyrosty (ujemne to straty) oraz miejsce pobytu. */
export interface Changes {
  hp?: number
  mana?: number
  energy?: number
  gold?: number
  exp?: number
  resources?: Partial<Record<Resource, number>>
  location?: Location
  jail?: { verdict: string; duration: number; bail: number }
}

const FORFEIT = {
  type: 'end',
  text: 'Uciekasz, ile sił w nogach, nie oglądając się za siebie…',
  goto: 'updates',
} as const satisfies EndNode

/** Sprawdza podczas kompilacji, czy każde przejście prowadzi do istniejącego ekranu. */
export function defineQuest<Node extends string>(quest: Quest<Node>): Quest {
  return { ...quest, nodes: { forfeit: FORFEIT, ...quest.nodes } } as unknown as Quest
}
