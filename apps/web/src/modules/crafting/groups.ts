import type { ItemType } from '@orodlin/shared'

/** Nagłówki, pod którymi kuźnia i huta grupują ekwipunek. */
export const SMITH_GROUPS = [
  { type: 'weapon', label: 'Broń' },
  { type: 'armor', label: 'Zbroje' },
  { type: 'shield', label: 'Tarcze' },
  { type: 'helmet', label: 'Hełmy' },
  { type: 'legs', label: 'Nagolenniki' },
] as const satisfies readonly { type: ItemType; label: string }[]

export const smithGroupLabel = (type: ItemType): string =>
  SMITH_GROUPS.find((group) => group.type === type)?.label ?? ''
