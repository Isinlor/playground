/** Trzy działy sądowego archiwum. */
export const SHELVES = {
  przepisy: { kind: 'rule', title: 'Przepisy', empty: 'Nie spisano jeszcze żadnych przepisów.' },
  sprawy: { kind: 'case', title: 'Toczące się sprawy', empty: 'Nie toczy się żadna sprawa.' },
  wyroki: { kind: 'verdict', title: 'Wyroki', empty: 'Nie zapadł jeszcze żaden wyrok.' },
} as const
export type Shelf = keyof typeof SHELVES

export const shelfTabs = [
  { to: '/sad', label: 'Hol' },
  ...Object.entries(SHELVES).map(([path, { title }]) => ({ to: `/sad/${path}`, label: title })),
]
export const shelfOf = (kind: (typeof SHELVES)[Shelf]['kind']) =>
  (Object.keys(SHELVES) as Shelf[]).find((shelf) => SHELVES[shelf].kind === kind)!
