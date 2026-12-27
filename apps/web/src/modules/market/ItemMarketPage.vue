<script setup lang="ts">
import { ITEM_TYPE_LABELS, ITEM_TYPES, type ItemType } from '@orodlin/shared'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { AmountField, type Column, SelectField, TextField } from '@/ui'
import MarketPage from './MarketPage.vue'
import { useMarketListing } from './markets'

type Offer = Outputs['market']['items']['list']['offers'][number]
const listing = useMarketListing(() => ({
  type: null as ItemType | null,
  name: '',
  minLevel: null as number | null,
  maxLevel: null as number | null,
  maxPrice: null as number | null,
  minPower: null as number | null,
  minSpeed: null as number | null,
  minAgility: null as number | null,
  minDurability: null as number | null,
}))
const market = useGameQuery(
  (api) => api.market.items.list,
  () => listing.input,
  { keepPrevious: true },
)
const types = [
  { value: null, label: 'Dowolny' },
  ...ITEM_TYPES.map((type) => ({ value: type, label: ITEM_TYPE_LABELS[type] })),
]
const columns: Column<Offer>[] = [
  { key: 'name', label: 'Nazwa', sortable: true },
  { key: 'minLevel', label: 'Poziom', numeric: true, sortable: true },
  { key: 'power', label: 'Moc', numeric: true, sortable: true },
  {
    key: 'durability',
    label: 'Wytrz.',
    numeric: true,
    sortable: true,
    value: ({ type, durability, maxDurability }) => {
      if (type === 'arrows') return `${durability} szt.`
      return maxDurability ? `${durability}/${maxDurability}` : '–'
    },
  },
  { key: 'speedBonus', label: 'Szyb.', numeric: true, sortable: true },
  { key: 'agility', label: 'Zręcz.', numeric: true, sortable: true, value: (row) => 0 - row.agilityPenalty },
]
</script>

<template>
  <MarketPage market="items" :listing="listing" :query="market" :columns="columns" :label="(row) => row.name">
    <template #filters>
      <SelectField v-model="listing.filters.type" label="Rodzaj" :options="types" />
      <TextField v-model="listing.filters.name" label="Nazwa" hint="* zastępuje dowolny tekst" />
      <AmountField v-model="listing.filters.minLevel" label="Min. poziom" />
      <AmountField v-model="listing.filters.maxLevel" label="Maks. poziom" />
      <AmountField v-model="listing.filters.maxPrice" label="Maks. cena" />
      <AmountField v-model="listing.filters.minPower" label="Min. moc" />
      <AmountField v-model="listing.filters.minSpeed" label="Min. premia do szybkości" />
      <AmountField v-model="listing.filters.minAgility" label="Min. premia do zręczności" />
      <AmountField v-model="listing.filters.minDurability" label="Min. wytrzymałość" />
    </template>
    <template #cell-name="{ row }">
      <strong>{{ row.name }}</strong>
      <span class="muted">
        ({{ ITEM_TYPE_LABELS[row.type].toLowerCase() }}<template v-if="row.twoHanded">, dwuręczna</template><template v-if="row.poison">, zatrucie {{ row.poison }}</template>)
      </span>
    </template>
  </MarketPage>
</template>
