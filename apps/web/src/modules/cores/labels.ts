import { formatDecimal } from '@orodlin/shared'
import type { Outputs } from '@/lib/trpc'

export type Core = Outputs['cores']['mine'][number]
export type Cost = NonNullable<Outputs['cores']['breedingCost']>['cost']
export type Arena = Core['arena']
export type CoreStat = Core['talents'][number]
type Named = Pick<Core, 'name' | 'species'>

export const GENDERS: Record<Core['gender'], string> = { male: 'Samiec', female: 'Samica' }
export const ARENAS: Record<Arena, { slug: string; label: string; kind: string }> = {
  normal: { slug: 'zwykla', label: 'Arena Zwykła', kind: 'zwykłe' },
  magic: { slug: 'magiczna', label: 'Arena Magiczna', kind: 'magiczne' },
}
export const CORE_STATS: { value: CoreStat; label: string }[] = [
  { value: 'attack', label: 'Atak' },
  { value: 'defence', label: 'Obrona' },
  { value: 'speed', label: 'Szybkość' },
]

/** Cechy, które gatunek ćwiczy szybciej. */
export const talentsLabel = (talents: readonly CoreStat[]): string =>
  CORE_STATS.filter((stat) => talents.includes(stat.value))
    .map((stat) => stat.label)
    .join(', ') || 'brak'
/** „Burek (Wilk)” albo samo „Wilk”, gdy chowaniec nie ma imienia. */
export const coreLabel = (core: Named) => (core.name ? `${core.name} (${core.species})` : core.species)
export const statusLabel = (core: Pick<Core, 'status' | 'hp'>): string => {
  if (core.hp <= 0) return 'Martwy'
  if (core.status === 'arena') return 'Gotowy do walki'
  return core.status === 'market' ? 'Wystawiony na sprzedaż' : 'Odpoczywa'
}
export const ageLabel = (core: Pick<Core, 'age' | 'maturity' | 'rest'>): string =>
  (core.age >= core.maturity ? 'dojrzały' : 'młody') +
  (core.rest > 0 ? ` (dni do możliwości rozrodu: ${core.rest})` : '')
export const statsLabel = (core: Pick<Core, 'attack' | 'defence' | 'speed' | 'hp' | 'maxHp'>): string =>
  `atak ${formatDecimal(core.attack)}, obrona ${formatDecimal(core.defence)}, szybkość ${formatDecimal(core.speed)}, życie ${formatDecimal(core.hp)} / ${formatDecimal(core.maxHp)}`
/** Pozycja listy rozwijanej: nazwa i cechy. */
export const coreOption = (core: Core) => ({
  value: core.id,
  label: `${coreLabel(core)}: ${statsLabel(core)}`,
})
