<script setup lang="ts">
import { POTION_TYPE_LABELS, POTION_TYPES, type PotionType } from '@orodlin/shared'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { AmountField, type Column, SelectField, TextField } from '@/ui'
import MarketPage from './MarketPage.vue'
import { useMarketListing } from './markets'

type Offer = Outputs['market']['potions']['list']['offers'][number]
const listing = useMarketListing(() => ({
  type: null as PotionType | null,
  name: '',
  maxPrice: null as number | null,
  minPower: null as number | null,
}))
const market = useGameQuery(
  (api) => api.market.potions.list,
  () => listing.input,
  { keepPrevious: true },
)
const types = [
  { value: null, label: 'Dowolny' },
  ...POTION_TYPES.map((type) => ({ value: type, label: POTION_TYPE_LABELS[type] })),
]
const columns: Column<Offer>[] = [
  { key: 'name', label: 'Nazwa', sortable: true },
  { key: 'effect', label: 'Efekt', sortable: true },
  { key: 'power', label: 'Moc', numeric: true, sortable: true },
]
</script>

<template>
  <MarketPage market="potions" :listing="listing" :query="market" :columns="columns" :label="(row) => `${row.name} (moc: ${row.power})`">
    <template #filters>
      <SelectField v-model="listing.filters.type" label="Rodzaj" :options="types" />
      <TextField v-model="listing.filters.name" label="Nazwa" hint="* zastępuje dowolny tekst" />
      <AmountField v-model="listing.filters.maxPrice" label="Maks. cena" />
      <AmountField v-model="listing.filters.minPower" label="Min. moc" />
    </template>
  </MarketPage>
</template>
