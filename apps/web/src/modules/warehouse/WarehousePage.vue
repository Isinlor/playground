<script setup lang="ts">
import { formatNumber, HERBS_AND_SEEDS, PLACES, RESOURCE_LABELS, resourceIcon } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { DataTable, GamePage, PageSection, RichText } from '@/ui'
import content from './content.json'

type Good = Outputs['warehouse']['overview']['goods'][number]

const warehouse = useGameQuery((api) => api.warehouse.overview)
const isHerb = (good: Good) => (HERBS_AND_SEEDS as readonly string[]).includes(good.resource)
const TABLES = [
  { title: 'Minerały', label: 'Minerał', has: (good: Good) => !isHerb(good) },
  { title: 'Zioła', label: 'Zioło', has: isHerb },
]
</script>

<template>
  <GamePage v-slot="{ data }" :title="PLACES.warehouse.label" :query="warehouse">
    <RichText :source="content.welcome[data.town]" />
    <p v-if="data.caravan"><strong>{{ content.caravan }}</strong></p>
    <PageSection v-for="table in TABLES" :key="table.title" :title="table.title">
      <DataTable
        :label="table.title"
        :columns="[
          { key: 'resource', label: table.label, value: (good) => RESOURCE_LABELS[good.resource], sortable: true },
          { key: 'sell', label: 'Skup', numeric: true, sortable: true },
          { key: 'buy', label: 'Sprzedaż', numeric: true, sortable: true },
          { key: 'stock', label: 'Ilość', numeric: true, sortable: true },
          { key: 'owned', label: 'Masz', numeric: true, sortable: true },
          { key: 'actions', label: '' },
        ]"
        :rows="data.goods.filter(table.has)"
        :row-key="(good) => good.resource"
      >
        <template #resource="{ row }">
          <img class="icon" :src="`/images/icons/minerals/medium/${resourceIcon(row.resource)}`" alt="" />
          {{ RESOURCE_LABELS[row.resource] }}
        </template>
        <template #sell="{ row }">{{ formatNumber(row.sell) }}</template>
        <template #buy="{ row }">{{ formatNumber(row.buy) }}</template>
        <template #stock="{ row }">{{ formatNumber(row.stock) }}</template>
        <template #owned="{ row }">{{ formatNumber(row.owned) }}</template>
        <template #actions="{ row }">
          <RouterLink
            :to="`${PLACES.warehouse.path}/${row.resource}`"
            :aria-label="`Handel i historia: ${RESOURCE_LABELS[row.resource]}`"
          >
            Handel i historia
          </RouterLink>
        </template>
      </DataTable>
    </PageSection>
  </GamePage>
</template>
