<script setup lang="ts">
import { formatDecimal, PLACES, type Resource } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, DataTable, GamePage, PageSection, RichText, SelectField } from '@/ui'
import CostList from './CostList.vue'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import StockList from './StockList.vue'

const alchemy = useGameQuery((api) => api.crafting.alchemy.overview)
const brew = useAction((api) => api.crafting.alchemy.brew, { onSuccess: () => (amount.value = null) })
const planId = ref<number | null>(null)
const amount = ref<number | null>(null)

/** Ile prób wystarczy na wybrany przepis; bez wybranego przepisu nie ma czego liczyć. */
const possible = computed(() => {
  const data = alchemy.data.value
  const recipe = data?.recipes.find((r) => r.id === planId.value)
  if (!data || !recipe) return undefined
  const limits = (Object.entries(recipe.herbs) as [Resource, number][]).map(
    ([herb, needed]) => ((data.herbs as Partial<Record<Resource, number>>)[herb] ?? 0) / needed,
  )
  return Math.floor(Math.min(data.energy / recipe.energy, ...limits))
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Pracownia alchemiczna" :query="alchemy">
    <CraftTabs workshop="alchemy" />
    <RichText :source="content.alchemy.intro" />
    <PageSection title="Warzenie mikstur">
      <RichText :source="content.alchemy.work" />
      <p v-if="!data.recipes.length" class="empty">
        Nie masz jeszcze żadnych przepisów.
        <RouterLink :to="`${PLACES.alchemy.path}/przepisy`">Kup pierwszy przepis</RouterLink>.
      </p>
      <template v-else>
        <div class="columns">
          <ActionForm :action="brew" :input="{ planId, amount }" submit="Wykonuj">
            <SelectField
              v-model="planId"
              name="planId"
              label="Mikstura"
              placeholder="Wybierz przepis"
              :options="data.recipes.map((r) => ({ value: r.id, label: `${r.name} (poziom ${r.level})` }))"
            />
            <AmountField v-model="amount" name="amount" label="Liczba prób" :max="possible" />
          </ActionForm>
          <StockList :stock="data.herbs" :energy="data.energy" />
        </div>
        <DataTable
          label="Twoje przepisy"
          :columns="[
            { key: 'name', label: 'Mikstura', sortable: true },
            { key: 'level', label: 'Poziom', numeric: true, sortable: true },
            { key: 'herbs', label: 'Zioła na próbę' },
            { key: 'energy', label: 'Energia na próbę', numeric: true, sortable: true },
          ]"
          :rows="data.recipes"
          :row-key="(recipe) => recipe.id"
        >
          <template #herbs="{ row }"><CostList :costs="row.herbs" :stock="data.herbs" /></template>
          <template #energy="{ row }">{{ formatDecimal(row.energy) }}</template>
        </DataTable>
      </template>
    </PageSection>
  </GamePage>
</template>
