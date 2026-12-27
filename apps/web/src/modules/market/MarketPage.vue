<script setup lang="ts" generic="Row extends MarketOffer">
import { formatDecimal, formatNumber } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction } from '@/lib/query'
import type { GameQuery } from '@/lib/query-types'
import {
  ActionButton,
  type Column,
  DataTable,
  FilterForm,
  GamePage,
  PageNav,
  PageSection,
  PlayerField,
  PlayerLink,
  type TableSort,
} from '@/ui'
import AddOfferForm from './AddOfferForm.vue'
import BuyForm from './BuyForm.vue'
import { MARKETS, type StallKey, sellerPath } from './markets'
import PriceForm from './PriceForm.vue'

export interface MarketOffer {
  id: number
  amount: number
  price: number
  mine: boolean
  seller: { id: number; name: string; tag: string; tagSuffix: string }
  theft: { chance: string; energy: number } | null
}

/**
 * Strona dowolnego rynku: filtry (slot `filters`), oferty, zakup, kradzież i własne oferty.
 * `columns` to kolumny opisujące towar; ilość, sprzedawcę, cenę i przyciski dodaje ta strona.
 * Slot `cell-<kolumna>` podmienia zawartość komórki, a `extra` dodaje sekcje przed własnymi ofertami.
 */
const props = defineProps<{
  market: StallKey
  listing: {
    sort: TableSort
    page: number
    filters: { sellerId: number | null }
    apply: () => void
    clear: () => void
  }
  query: GameQuery<{ offers: Row[]; total: number; pages: number; page: number }>
  columns: readonly Column<Row>[]
  /** Nazwa towaru w formularzach pod tabelą. */
  label: (row: Row) => string
}>()
defineSlots<{
  filters(): unknown
  extra?(): unknown
  [cell: `cell-${string}`]: (props: { row: Row }) => unknown
}>()

const withdraw = useAction((api) => api.market[props.market].withdraw)
const withdrawAll = useAction((api) => api.market[props.market].withdrawAll)
const steal = useAction((api) => api.market[props.market].steal)

const columns = computed((): Column<Row>[] => [
  ...props.columns,
  { key: 'amount', label: 'Ilość', numeric: true, sortable: true },
  { key: 'price', label: 'Cena', numeric: true, sortable: true },
  { key: 'seller', label: 'Sprzedający', value: (row) => row.seller.name, sortable: true },
  { key: 'actions', label: '' },
])

/** Oferta otwarta w formularzu pod tabelą: do kupienia albo do zmiany ceny. Znika razem z ofertą. */
const opened = ref<{ form: 'buy' | 'price'; id: number } | null>(null)
const current = computed(() => {
  const row = props.query.data.value?.offers.find((offer) => offer.id === opened.value?.id)
  return row && { id: row.id, amount: row.amount, price: row.price, label: props.label(row) }
})
</script>

<template>
  <GamePage v-slot="{ data }" :title="MARKETS[market].label" :query="query">
    <PageSection title="Szukaj ofert">
      <FilterForm :listing="listing">
        <slot name="filters" />
        <PlayerField v-model="listing.filters.sellerId" label="Sprzedający" />
      </FilterForm>
    </PageSection>
    <PageSection title="Oferty">
      <p>Znalezione oferty: {{ formatNumber(data.total) }}</p>
      <div class="offers">
        <DataTable
          v-model:sort="listing.sort"
          remote
          label="Oferty"
          :columns="columns"
          :rows="data.offers"
          :row-key="(row) => row.id"
          empty="Nie ma takich ofert."
        >
          <template v-for="column in props.columns" :key="column.key" #[column.key]="{ row, value }">
            <slot :name="`cell-${column.key}`" :row="row">{{ typeof value === 'number' ? formatNumber(value) : value }}</slot>
          </template>
          <template #amount="{ row }">{{ formatNumber(row.amount) }}</template>
          <template #price="{ row }">{{ formatNumber(row.price) }}</template>
          <template #seller="{ row }">
            <strong v-if="row.mine">Twoja oferta</strong>
            <template v-else>
              <PlayerLink :player="row.seller" /> (<RouterLink :to="sellerPath(row.seller.id)">inne oferty</RouterLink>)
            </template>
          </template>
          <template #actions="{ row }">
            <div class="actions">
              <template v-if="row.mine">
                <ActionButton variant="quiet small" :action="withdraw" :input="{ offerId: row.id }">Wycofaj</ActionButton>
                <button type="button" class="btn quiet small" @click="opened = { form: 'price', id: row.id }">Zmień cenę</button>
              </template>
              <template v-else>
                <button type="button" class="btn small" @click="opened = { form: 'buy', id: row.id }">Kup</button>
                <ActionButton
                  v-if="row.theft"
                  variant="danger small"
                  :action="steal"
                  :input="{ offerId: row.id }"
                  :confirm="`Czy na pewno chcesz dokonać kradzieży? Szansa: ${row.theft.chance}. Zużyjesz energii: ${formatDecimal(row.theft.energy)}.`"
                >
                  Ukradnij
                </ActionButton>
              </template>
            </div>
          </template>
        </DataTable>
      </div>
      <PageNav :model-value="data.page" :pages="data.pages" label="Strony ofert" @update:model-value="listing.page = $event" />
      <template v-if="opened && current">
        <BuyForm v-if="opened.form === 'buy'" :key="`kup-${current.id}`" :market="market" :offer="current" @close="opened = null" />
        <PriceForm v-else :key="`cena-${current.id}`" :market="market" :offer="current" @close="opened = null" />
      </template>
    </PageSection>
    <slot name="extra" />
    <PageSection title="Twoje oferty">
      <AddOfferForm :market="market" />
      <div class="actions">
        <RouterLink class="btn quiet" to="/targowisko/moje-oferty">Moje oferty na wszystkich rynkach</RouterLink>
        <ActionButton variant="danger" :action="withdrawAll" confirm="Czy na pewno chcesz wycofać wszystkie swoje oferty?">
          Wycofaj wszystkie swoje oferty
        </ActionButton>
      </div>
    </PageSection>
  </GamePage>
</template>

<style scoped>
/* Rynek przedmiotów ma dziesięć kolumn, więc komórki muszą być ciaśniejsze niż zwykle. */
.offers :deep(:is(th, td)) {
  padding-inline: 0.3rem;
}
.offers .btn {
  white-space: nowrap;
}
</style>
