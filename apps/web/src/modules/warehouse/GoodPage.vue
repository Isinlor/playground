<script setup lang="ts">
import {
  formatDecimal,
  formatNumber,
  PLACES,
  RESOURCE_GENITIVE,
  RESOURCE_LABELS,
  type Resource,
} from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, DataTable, GamePage, PageSection } from '@/ui'
import content from './content.json'
import TradeChart from './TradeChart.vue'

const props = defineProps<{ resource: Resource }>()

const good = useGameQuery(
  (api) => api.warehouse.good,
  () => ({ resource: props.resource }),
)
const sell = useAction((api) => api.warehouse.sell)
const buy = useAction((api) => api.warehouse.buy)
const offered = ref<number | null>(null)
const wanted = ref<number | null>(null)

const dayLabel = (daysAgo: number) => (daysAgo ? `-${daysAgo}` : 'Dziś')
</script>

<template>
  <GamePage v-slot="{ data }" :title="RESOURCE_LABELS[resource] ?? PLACES.warehouse.label" :query="good">
    <div class="columns">
      <PageSection title="Co możesz nam zaoferować?">
        <p>
          Masz przy sobie <strong>{{ formatNumber(data.owned) }}</strong> sztuk {{ RESOURCE_GENITIVE[resource] }}. Cena
          skupu za sztukę: <strong>{{ formatNumber(data.sell) }}</strong>.
        </p>
        <ActionForm :action="sell" :input="{ resource, amount: offered }" submit="Sprzedaj" @done="offered = null">
          <AmountField v-model="offered" name="amount" label="Ile sprzedać" :max="data.owned" />
        </ActionForm>
      </PageSection>
      <PageSection title="Co chcesz kupić?">
        <p>
          W magazynie znajduje się <strong>{{ formatNumber(data.stock) }}</strong> sztuk
          {{ RESOURCE_GENITIVE[resource] }}. Cena za sztukę: <strong>{{ formatNumber(data.buy) }}</strong>.
        </p>
        <ActionForm :action="buy" :input="{ resource, amount: wanted }" submit="Kup" @done="wanted = null">
          <AmountField v-model="wanted" name="amount" label="Ile kupić" :max="data.affordable" />
        </ActionForm>
      </PageSection>
    </div>
    <PageSection title="Historia">
      <p>{{ content.history }}</p>
      <TradeChart
        v-if="data.history.some((day) => day.sold || day.bought)"
        :days="data.history.map((day) => ({ ...day, label: dayLabel(day.daysAgo) }))"
      />
      <p v-else class="empty">Brak danych! Wróć za parę dni.</p>
      <DataTable
        label="Historia handlu"
        :columns="[
          { key: 'daysAgo', label: 'Dzień' },
          { key: 'sold', label: 'Skup', numeric: true },
          { key: 'bought', label: 'Sprzedaż', numeric: true },
          { key: 'stock', label: 'Ilość', numeric: true },
          { key: 'price', label: 'Cena', numeric: true },
        ]"
        :rows="data.history"
        :row-key="(day) => day.daysAgo"
      >
        <template #daysAgo="{ row }">{{ dayLabel(row.daysAgo) }}</template>
        <template #sold="{ row }">{{ formatNumber(row.sold) }}</template>
        <template #bought="{ row }">{{ formatNumber(row.bought) }}</template>
        <template #stock="{ row }">{{ formatNumber(row.stock) }}</template>
        <template #price="{ row }">{{ formatDecimal(row.price) }}</template>
      </DataTable>
    </PageSection>
    <p>
      <RouterLink :to="PLACES.warehouse.path">Wróć do cennika</RouterLink> ·
      <RouterLink :to="`${PLACES.riches.path}/encyklopedia`">Encyklopedia surowców</RouterLink>
    </p>
  </GamePage>
</template>
