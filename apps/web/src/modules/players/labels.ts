import {
  type CharacterClass,
  CLASS_LABELS,
  formatNumber,
  LOCATION_LABELS,
  type Location,
} from '@orodlin/shared'

export const NONE = 'brak'
export const locationLabel = (location: Location | null) => (location ? LOCATION_LABELS[location] : NONE)
export const classLabel = (value: CharacterClass | null) => (value ? CLASS_LABELS[value] : NONE)
/** Zawsze dwa miejsca po przecinku, np. „1 234,50”. */
export const rankPointsLabel = (points: number): string => {
  const [whole, cents] = points.toFixed(2).split('.')
  return `${formatNumber(Number(whole))},${cents}`
}

/** Miejsce, w którym gracz był widziany: nazwa miasta albo strony. */
export const placeLabel = (place: { location?: Location; page?: string }): string =>
  place.location ? LOCATION_LABELS[place.location] : place.page || 'nie wiadomo gdzie'

export const medalImage = (icon: string | null): string => `/images/achievments/${icon ?? 'no_icon'}.png`
