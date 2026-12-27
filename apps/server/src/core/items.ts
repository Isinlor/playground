import { escapeBBCode, itemBonuses } from '@orodlin/shared'
import type { Item } from './schema.ts'

/** Nazwa przedmiotu z premiami w BBCode, do dzienników i komunikatów. */
export const describeItem = (item: Pick<Item, 'name'> & Parameters<typeof itemBonuses>[0]): string =>
  `[b]${escapeBBCode(item.name)}[/b] (${itemBonuses(item).join(', ')})`
