import { computed, reactive, ref, type UnwrapNestedRefs } from 'vue'

/**
 * Stan listy porządkowanej przez serwer: kolumna sortowania, strona i filtry.
 * Filtry działają dopiero po zatwierdzeniu, a zmiana sortowania lub filtrów wraca na pierwszą stronę.
 *
 *   const listing = useListing('price', () => ({ sellerId: null as number | null }))
 *   const market = useGameQuery((api) => api.x.market.list, () => listing.input, { keepPrevious: true })
 *
 *   <FilterForm :listing="listing"> pola związane z listing.filters </FilterForm>
 *   <DataTable v-model:sort="listing.sort" remote … :rows="data.offers" />
 *   <PageNav v-model="listing.page" :pages="data.pages" />
 */
export function useListing<Sort extends string, Filters extends object>(
  initialSort: Sort,
  emptyFilters: () => Filters,
  /** Filtry narzucone z góry, np. z adresu strony; „Resetuj” je zdejmuje. */
  initialFilters: Partial<Filters> = {},
) {
  const query = ref({ sort: initialSort as string, descending: false, page: 1 })
  const startingFilters = (): Filters => ({ ...emptyFilters(), ...initialFilters })
  const applied = ref(startingFilters())
  const filters = ref(startingFilters())

  const sort = computed({
    get: () => ({ key: query.value.sort, descending: query.value.descending }),
    set: ({ key, descending }) => {
      query.value = { sort: key, descending, page: 1 }
    },
  })
  const page = computed({
    get: () => query.value.page,
    set: (value) => {
      query.value = { ...query.value, page: value }
    },
  })
  function apply() {
    applied.value = { ...filters.value }
    page.value = 1
  }
  function clear() {
    filters.value = emptyFilters() as typeof filters.value
    apply()
  }
  /** Dane dla zapytania o listę. */
  const input = computed(() => ({
    ...(applied.value as Filters),
    ...query.value,
    sort: query.value.sort as Sort,
  }))
  return reactive({ sort, page, filters, input, apply, clear })
}
export type Listing = Pick<UnwrapNestedRefs<ReturnType<typeof useListing>>, 'apply' | 'clear'>
