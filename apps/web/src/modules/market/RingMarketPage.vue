<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { type Column, DataTable, PageSection, TextField } from '@/ui'
import MarketPage from './MarketPage.vue'
import { useMarketListing } from './markets'

type Offer = Outputs['market']['rings']['list']['offers'][number]
type Kind = Outputs['market']['rings']['summary'][number]
const listing = useMarketListing(() => ({ name: '' }))
const market = useGameQuery(
  (api) => api.market.rings.list,
  () => listing.input,
  { keepPrevious: true },
)
const summary = useGameQuery((api) => api.market.rings.summary)

const columns: Column<Offer>[] = [
  { key: 'name', label: 'Nazwa', sortable: true },
  { key: 'power', label: 'Premia', numeric: true, sortable: true },
  { key: 'minLevel', label: 'Poziom', numeric: true, sortable: true },
]
const summaryColumns: Column<Kind>[] = [
  { key: 'name', label: 'Nazwa', sortable: true },
  { key: 'offers', label: 'Oferty', numeric: true, sortable: true },
  { key: 'rings', label: 'Pierścienie', numeric: true, sortable: true },
  { key: 'show', label: '' },
]
/** Pokazuje w tabeli ofert tylko pierścienie o tej nazwie. */
function show(name: string) {
  listing.clear()
  listing.filters.name = name
  listing.apply()
}
</script>

<template>
  <MarketPage market="rings" :listing="listing" :query="market" :columns="columns" :label="(row) => row.name">
    <template #filters>
      <TextField v-model="listing.filters.name" label="Nazwa" hint="* zastępuje dowolny tekst" />
    </template>
    <template #extra>
      <PageSection title="Spis wszystkich ofert">
        <DataTable
          label="Spis wszystkich ofert"
          :columns="summaryColumns"
          :rows="summary.data.value ?? []"
          :row-key="(row) => row.name"
          empty="Nie ma ofert na rynku."
        >
          <template #offers="{ row }">{{ formatNumber(row.offers) }}</template>
          <template #rings="{ row }">{{ formatNumber(row.rings) }}</template>
          <template #show="{ row }">
            <button type="button" class="btn quiet small" :aria-label="`Pokaż oferty: ${row.name}`" @click="show(row.name)">Pokaż</button>
          </template>
        </DataTable>
      </PageSection>
    </template>
  </MarketPage>
</template>
