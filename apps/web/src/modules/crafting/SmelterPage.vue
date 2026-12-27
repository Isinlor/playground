<script setup lang="ts">
import { formatDecimal, formatNumber, RESOURCE_LABELS } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  ActionForm,
  AmountField,
  DataTable,
  GamePage,
  PageSection,
  RichText,
  SelectField,
} from '@/ui'
import CostList from './CostList.vue'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import StockList from './StockList.vue'

type Metal = Outputs['crafting']['smelter']['overview']['metals'][number]['metal']
const smelter = useGameQuery((api) => api.crafting.smelter.overview)
const upgrade = useAction((api) => api.crafting.smelter.upgrade)
const smelt = useAction((api) => api.crafting.smelter.smelt, { onSuccess: () => (amount.value = null) })
const metal = ref<Metal | null>('copper')
const amount = ref<number | null>(null)

const chosen = computed(() => smelter.data.value?.metals.find((m) => m.metal === metal.value))
const names = (metals: readonly Metal[]) => metals.map((m) => RESOURCE_LABELS[m].toLowerCase()).join(', ')
</script>

<template>
  <GamePage v-slot="{ data }" title="Huta" :query="smelter">
    <CraftTabs workshop="smelter" />
    <RichText :source="content.smelter.intro" />
    <PageSection v-if="data.metals.length" title="Wytapianie sztabek">
      <RichText :source="content.smelter.smelt" />
      <DataTable
        label="Receptury"
        :columns="[
          { key: 'metal', label: 'Metal' },
          { key: 'ores', label: 'Rudy na sztabkę' },
          { key: 'max', label: 'Najwięcej sztabek', numeric: true },
          { key: 'energy', label: 'Energia na sztabkę', numeric: true },
          { key: 'total', label: 'Energia na wszystkie', numeric: true },
        ]"
        :rows="data.metals"
        :row-key="(row) => row.metal"
      >
        <template #metal="{ row }">{{ RESOURCE_LABELS[row.metal] }}</template>
        <template #ores="{ row }"><CostList :costs="row.ores" :stock="data.ores" /></template>
        <template #max="{ row }">{{ formatNumber(row.max) }}</template>
        <template #energy="{ row }">około {{ formatDecimal(row.energy) }}</template>
        <template #total="{ row }">około {{ formatDecimal(row.max * row.energy) }}</template>
      </DataTable>
      <div class="columns">
        <ActionForm :action="smelt" :input="{ metal, amount }" submit="Wytapiaj">
          <SelectField
            v-model="metal"
            name="metal"
            label="Metal"
            :options="data.metals.map((m) => ({ value: m.metal, label: RESOURCE_LABELS[m.metal] }))"
          />
          <AmountField v-model="amount" name="amount" label="Liczba prób" :max="chosen?.max" />
        </ActionForm>
        <StockList :stock="data.ores" :energy="data.energy" />
      </div>
      <RichText class="muted" :source="content.smelter.approximate" />
    </PageSection>
    <PageSection title="Rozbudowa huty">
      <p>Poziom Twojej huty: <strong>{{ data.level }}</strong></p>
      <template v-if="data.next">
        <RichText :source="content.smelter.upgrade" />
        <p>
          Poziom {{ data.next.level }} – {{ names(data.next.metals) }}. Cena: {{ formatNumber(data.next.cost) }} sztuk
          złota.
        </p>
        <ActionButton :action="upgrade">{{ data.level ? 'Ulepsz hutę' : 'Kup hutę' }}</ActionButton>
      </template>
      <p v-else>Twoja huta jest już w pełni rozbudowana.</p>
    </PageSection>
  </GamePage>
</template>
