import { formatNumber, type Gender, RESOURCE_LABELS, type Resource } from '@orodlin/shared'
import { must } from '../../core/errors.ts'
import type { Changes, Hero, Quest, QuestNode, TestNode } from './dsl.ts'

/** Silnik zadań: przechodzi po grafie ekranów i liczy skutki. Nie zna bazy, a losuje tylko przez `rng`. */

export const RIDDLE_ATTEMPTS = 3
export type ScreenNode = Exclude<QuestNode, TestNode>

export function screenOf(quest: Quest, key: string): ScreenNode {
  const node = must(quest.nodes[key], 'Ta przygoda nie ma takiego rozdziału.')
  if (node.type === 'test') throw new Error(`Ekran „${key}” jest testem, a nie miejscem postoju`)
  return node
}

/** Wchodzi na ekran `key`, rozstrzygając po drodze testy, i liczy skutki tego wejścia. */
export function enter(quest: Quest, key: string, hero: Hero): { node: string; changes: Changes } {
  let current = key
  for (let node = quest.nodes[current]; node?.type === 'test'; node = quest.nodes[current]) {
    current = node.passes(hero) ? node.pass : node.fail
  }
  const { effects } = screenOf(quest, current)
  return { node: current, changes: settle(typeof effects === 'function' ? effects(hero) : effects, hero) }
}

/** Życie i magia kończą się na zerze; złoto i energia mogą zejść poniżej. */
export function settle(changes: Changes = {}, hero: Hero): Changes {
  const settled = { ...changes }
  for (const key of ['hp', 'mana'] as const) {
    if (settled[key] !== undefined) settled[key] = Math.max(settled[key], -Math.max(0, hero[key]))
  }
  return settled
}

const normalise = (answer: string) => answer.trim().toLocaleLowerCase('pl')
export const isRight = (answer: string, given: string) => normalise(answer) === normalise(given)

/** Wstawia do tekstu formy zależne od płci, imię bohatera i wielkość zmian. */
export function tell(
  text: string,
  { name, gender, changes }: { name: string; gender: Gender | null; changes: Changes },
): string {
  const values: Record<string, string> = {
    imię: name,
    złoto: formatNumber(Math.abs(changes.gold ?? 0)),
    doświadczenie: formatNumber(changes.exp ?? 0),
  }
  return text
    .replaceAll(/\{([^{}|]*)\|([^{}|]*)\}/g, gender === 'female' ? '$2' : '$1')
    .replaceAll(/\{([^{}|]+)\}/g, (all, key: string) => values[key] ?? all)
}

const CHANGE_LABELS = {
  hp: 'Punkty życia',
  mana: 'Punkty magii',
  energy: 'Energia',
  gold: 'Złoto',
  exp: 'Doświadczenie',
} as const

/** Zmiany do pokazania graczowi, np. `{ label: 'Złoto', amount: -2000 }`. */
export function listChanges(changes: Changes): { label: string; amount: number }[] {
  return [
    ...Object.entries(CHANGE_LABELS).map(([key, label]) => ({
      label: label as string,
      amount: changes[key as keyof typeof CHANGE_LABELS] ?? 0,
    })),
    ...Object.entries(changes.resources ?? {}).map(([resource, amount]) => ({
      label: RESOURCE_LABELS[resource as Resource],
      amount,
    })),
  ].filter(({ amount }) => amount !== 0)
}
