<script setup lang="ts">
import { HERBS_AND_SEEDS, MINERALS, RESOURCE_LABELS, type Resource } from '@orodlin/shared'
import { useGameQuery } from '@/lib/query'
import type { GameQuery } from '@/lib/query-types'
import type { Outputs } from '@/lib/trpc'
import { type Column, SelectField } from '@/ui'
import MarketPage from './MarketPage.vue'
import { useMarketListing } from './markets'

/** Rynek minerałów albo ziół: różnią się tylko listą towarów. */
const props = defineProps<{ market: 'minerals' | 'herbs' }>()
const resources: readonly Resource[] = props.market === 'minerals' ? MINERALS : HERBS_AND_SEEDS

type Listing = Outputs['market']['minerals']['list']
type Offer = Listing['offers'][number]
const listing = useMarketListing(() => ({ resource: null as Resource | null }))
const market = useGameQuery(
  (api) => api.market[props.market].list as never,
  () => listing.input,
  { keepPrevious: true },
) as GameQuery<Listing>

const options = [
  { value: null, label: 'Dowolna' },
  ...resources.map((resource) => ({ value: resource, label: RESOURCE_LABELS[resource] })),
]
const label = (row: Offer) => RESOURCE_LABELS[row.resource]
const columns: Column<Offer>[] = [{ key: 'name', label: 'Nazwa', value: label, sortable: true }]
</script>

<template>
  <MarketPage :market="props.market" :listing="listing" :query="market" :columns="columns" :label="label">
    <template #filters>
      <SelectField v-model="listing.filters.resource" label="Nazwa" :options="options" />
    </template>
  </MarketPage>
</template>
