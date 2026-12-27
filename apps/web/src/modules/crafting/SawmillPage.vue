<script setup lang="ts">
import { ITEM_TYPE_LABELS, PLACES, type Resource } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionForm, AmountField, GamePage, PageSection, RichText, SelectField } from '@/ui'
import CostList from './CostList.vue'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import StockList from './StockList.vue'
import UnfinishedWork from './UnfinishedWork.vue'

type BowWood = Outputs['crafting']['sawmill']['overview']['bows'][number]['wood']
const sawmill = useGameQuery((api) => api.crafting.sawmill.overview)
const carve = useAction((api) => api.crafting.sawmill.carve, { onSuccess: () => (energy.value = null) })
const resume = useAction((api) => api.crafting.sawmill.resume)

const planId = ref<number | null>(null)
const wood = ref<BowWood | null>('hazel')
const energy = ref<number | null>(null)

const plan = computed(() => sawmill.data.value?.plans.find((p) => p.id === planId.value))
const costs = computed<Partial<Record<Resource, number>> | null>(() => {
  if (!plan.value || !sawmill.data.value) return null
  const { arrows, bows } = sawmill.data.value
  const woods = plan.value.type === 'bow' ? bows.find((bow) => bow.wood === wood.value)?.woods : arrows
  return Object.fromEntries((woods ?? []).map((resource) => [resource, plan.value!.wood]))
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Tartak" :query="sawmill">
    <CraftTabs workshop="sawmill" />
    <RichText :source="content.sawmill.intro" />
    <UnfinishedWork v-if="data.work" :work="data.work" :energy="data.energy" :action="resume" />
    <PageSection v-else title="Wykonywanie przedmiotów">
      <RichText :source="content.sawmill.work" />
      <p v-if="!data.plans.length" class="empty">
        Nie masz jeszcze żadnych planów.
        <RouterLink :to="`${PLACES.sawmill.path}/plany`">Kup pierwszy plan</RouterLink>.
      </p>
      <div v-else class="columns">
        <ActionForm :action="carve" :input="{ planId, wood: wood ?? undefined, energy }" submit="Wykonuj">
          <SelectField
            v-model="planId"
            name="planId"
            label="Przedmiot"
            placeholder="Wybierz plan"
            :options="
              data.plans.map((p) => ({
                value: p.id,
                label: `${p.name} (poziom ${p.level})`,
                group: ITEM_TYPE_LABELS[p.type],
              }))
            "
          />
          <SelectField
            v-if="plan?.type === 'bow'"
            v-model="wood"
            name="wood"
            label="Rodzaj łuku"
            :options="data.bows.map((bow) => ({ value: bow.wood, label: bow.suffix }))"
          />
          <p v-if="plan && costs">
            Jedna próba: {{ plan.energy }} energii oraz <CostList :costs="costs" :stock="data.woods" />
          </p>
          <AmountField
            v-model="energy"
            name="energy"
            label="Energia do zużycia"
            hint="Mniej niż na jedną próbę oznacza pracę na raty"
            :max="Math.floor(data.energy)"
          />
        </ActionForm>
        <StockList :stock="data.woods" :energy="data.energy" />
      </div>
    </PageSection>
  </GamePage>
</template>
