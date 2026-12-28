<script setup lang="ts">
import { ASTRAL, type AstralKind, astralLabel, isAstralPlanKind } from '@orodlin/shared'
import { computed } from 'vue'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { type Column, SelectField } from '@/ui'
import MarketPage from './MarketPage.vue'
import { useMarketListing } from './markets'

type Offer = Outputs['market']['astral']['list']['offers'][number]
const listing = useMarketListing(() => ({ kind: null as AstralKind | null, item: null as string | null }))
const market = useGameQuery(
  (api) => api.market.astral.list,
  () => listing.input,
  { keepPrevious: true },
)
const KINDS = Object.keys(ASTRAL) as AstralKind[]
const kinds = [
  { value: null, label: 'Dowolny' },
  ...KINDS.map((kind) => ({ value: kind, label: ASTRAL[kind].group })),
]
/** Nazwy elementów pod kluczami, których używa serwer: „M3” to czwarta mapa. */
const items = computed(() => [
  { value: null, label: 'Dowolna' },
  ...KINDS.filter((kind) => !listing.filters.kind || kind === listing.filters.kind).flatMap((kind) =>
    ASTRAL[kind].names.map((name, tier) => ({
      value: `${kind}${tier}`,
      label: name,
      group: ASTRAL[kind].group,
    })),
  ),
])
const columns: Column<Offer>[] = [
  { key: 'name', label: 'Nazwa', value: ({ kind, tier }) => astralLabel(kind, tier), sortable: true },
  {
    key: 'piece',
    label: 'Fragment',
    value: ({ kind, piece }) => (isAstralPlanKind(kind) ? piece + 1 : 'komponent'),
    sortable: true,
  },
]
</script>

<template>
  <MarketPage
    market="astral"
    :listing="listing"
    :query="market"
    :columns="columns"
    :label="(row) => astralLabel(row.kind, row.tier, row.piece)"
  >
    <template #filters>
      <SelectField v-model="listing.filters.kind" label="Rodzaj" :options="kinds" @update:model-value="listing.filters.item = null" />
      <SelectField v-model="listing.filters.item" label="Nazwa" :options="items" />
    </template>
    <template #cell-name="{ row }">
      {{ astralLabel(row.kind, row.tier) }} <span class="muted">({{ ASTRAL[row.kind].group.toLowerCase() }})</span>
    </template>
  </MarketPage>
</template>
