import type { Ref } from 'vue'

/** To, czego strona potrzebuje od zapytania. */
export interface GameQuery<T> {
  data: Ref<T | undefined>
  error: Ref<unknown>
  isPending: Ref<boolean>
  isFetching: Ref<boolean>
  refetch: () => Promise<unknown>
}
