import { formatNumber, type HouseCost, RESOURCE_GENITIVE, type Resource } from '@orodlin/shared'

const unitOf = (kind: 'gold' | 'points' | Resource) =>
  kind === 'gold' ? 'sztuk złota' : kind === 'points' ? 'punktów budowlanych' : RESOURCE_GENITIVE[kind]

/** „20 punktów budowlanych, 10 000 sztuk złota, 10 mithrilu” */
export const describeCost = (cost: HouseCost): string =>
  (Object.entries(cost) as [keyof HouseCost, number][])
    .map(([kind, amount]) => `${formatNumber(amount)} ${unitOf(kind)}`)
    .join(', ')
