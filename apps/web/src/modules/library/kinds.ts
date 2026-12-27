import type { Outputs } from '@/lib/trpc'

export type TextKind = Outputs['library']['home']['counts'][number]['kind']
export const KIND_LABELS: Record<TextKind, string> = {
  tale: 'Proza',
  poetry: 'Poezja',
  book: 'Księgi',
  workshop: 'Warsztaty Literackie',
}
export const kindOptions = (Object.entries(KIND_LABELS) as [TextKind, string][]).map(([value, label]) => ({
  value,
  label,
}))

export const SHELVES = { proza: 'tale', poezja: 'poetry', ksiegi: 'book', warsztaty: 'workshop' } as const
export type Shelf = keyof typeof SHELVES
export const shelfPath = (kind: TextKind) =>
  `/biblioteka/${(Object.keys(SHELVES) as Shelf[]).find((shelf) => SHELVES[shelf] === kind)}`
export const shelfTabs = [
  { to: '/biblioteka', label: 'Hol' },
  ...kindOptions.map(({ value, label }) => ({ to: shelfPath(value), label })),
]
