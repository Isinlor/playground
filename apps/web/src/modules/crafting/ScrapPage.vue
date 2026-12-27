<script setup lang="ts">
import { formatDecimal, formatNumber } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import {
  ActionButton,
  ActionForm,
  AmountField,
  DataTable,
  GamePage,
  ItemName,
  PageSection,
  RichText,
  SelectField,
} from '@/ui'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import { SMITH_GROUPS, smithGroupLabel } from './groups'

const gear = useGameQuery((api) => api.crafting.smelter.gear)
const scrap = useAction((api) => api.crafting.smelter.scrap, { onSuccess: () => (amount.value = 1) })
const scrapAll = useAction((api) => api.crafting.smelter.scrapAll)

const itemId = ref<number | null>(null)
const amount = ref<number | null>(1)
const chosen = computed(() => gear.data.value?.items.find((item) => item.id === itemId.value))
const groups = computed(() =>
  SMITH_GROUPS.map((group) => ({
    ...group,
    items: gear.data.value?.items.filter((item) => item.type === group.type) ?? [],
  })).filter((group) => group.items.length),
)
const totals = (items: { amount: number; costs: { coal: number; energy: number } }[]) => {
  const sum = (cost: 'coal' | 'energy') =>
    items.reduce((all, item) => all + item.amount * item.costs[cost], 0)
  return `${formatNumber(sum('coal'))} brył węgla i ${formatDecimal(sum('energy'))} energii`
}
</script>

<template>
  <GamePage v-slot="{ data }" title="Przetapianie ekwipunku" :query="gear">
    <CraftTabs workshop="smelter" />
    <RichText :source="content.smelter.scrap" />
    <p v-if="!data.items.length" class="empty">Nie masz w plecaku niczego, co można by przetopić.</p>
    <template v-else>
      <PageSection title="Przetop przedmiot">
        <p>
          Poziom huty: {{ data.level }}. Masz {{ formatNumber(data.coal) }} brył węgla i {{ formatDecimal(data.energy) }}
          energii.
        </p>
        <ActionForm inline :action="scrap" :input="{ itemId, amount }" submit="Przetop">
          <SelectField
            v-model="itemId"
            name="itemId"
            label="Przedmiot"
            placeholder="Wybierz przedmiot"
            :options="
              data.items.map((item) => ({
                value: item.id,
                label: `${item.name} × ${item.amount}`,
                group: smithGroupLabel(item.type),
                disabled: !item.possible,
              }))
            "
          />
          <AmountField v-model="amount" name="amount" label="Liczba sztuk" :max="chosen?.amount" />
        </ActionForm>
      </PageSection>
      <PageSection v-for="group in groups" :key="group.type" :title="group.label">
        <DataTable
          :label="group.label"
          :columns="[
            { key: 'name', label: 'Nazwa' },
            { key: 'minLevel', label: 'Poziom', numeric: true },
            { key: 'coal', label: 'Węgiel za sztukę', numeric: true },
            { key: 'energy', label: 'Energia za sztukę', numeric: true },
          ]"
          :rows="group.items"
          :row-key="(item) => item.id"
        >
          <template #name="{ row }">
            <ItemName :item="row" />
            <span v-if="!row.possible" class="muted"> – zbyt niski poziom huty</span>
          </template>
          <template #coal="{ row }">{{ row.costs.coal }}</template>
          <template #energy="{ row }">{{ formatDecimal(row.costs.energy) }}</template>
        </DataTable>
        <ActionButton
          variant="quiet small"
          :action="scrapAll"
          :input="{ type: group.type }"
          :confirm="`Przetopić wszystko z grupy „${group.label}”? Potrzeba na to ${totals(group.items)}.`"
        >
          Przetop wszystko: {{ group.label }}
        </ActionButton>
      </PageSection>
    </template>
  </GamePage>
</template>
