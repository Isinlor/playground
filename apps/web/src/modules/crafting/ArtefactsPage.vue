<script setup lang="ts">
import { STAT_GENITIVE, STATS, type Stat } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage, PageSection, RichText, SelectField } from '@/ui'
import CostList from './CostList.vue'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import StockList from './StockList.vue'
import UnfinishedWork from './UnfinishedWork.vue'

const artefacts = useGameQuery((api) => api.crafting.jeweller.artefacts)
const make = useAction((api) => api.crafting.jeweller.makeArtefacts, {
  onSuccess: () => (energy.value = null),
})
const resume = useAction((api) => api.crafting.jeweller.resume)

const planId = ref<number | null>(null)
const stat = ref<Stat | 'random' | null>('random')
const energy = ref<number | null>(null)
const plan = computed(() => artefacts.data.value?.plans.find((p) => p.id === planId.value))
const chosenStat = computed(() => (plan.value?.canChoose && stat.value !== 'random' ? stat.value : null))
const minerals = computed(() => {
  if (!plan.value) return {}
  const { adamantium, crystal, meteor } = plan.value.costs
  return { adamantium, crystal, meteor }
})
const statOptions = [
  { value: 'random' as const, label: 'losowa' },
  ...STATS.map((value) => ({ value, label: STAT_GENITIVE[value] })),
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Artefakty" :query="artefacts">
    <CraftTabs workshop="jeweller" />
    <RichText :source="content.jeweller.artefacts" />
    <p v-if="!data.artisan" class="empty">Tylko rzemieślnik może wykonywać takie pierścienie!</p>
    <UnfinishedWork v-else-if="data.work" :work="data.work" :energy="data.energy" :action="resume" />
    <p v-else-if="!data.plans.length" class="empty">Nie masz jeszcze żadnych planów artefaktów.</p>
    <PageSection v-else title="Wykonywanie artefaktów">
      <div class="columns">
        <ActionForm :action="make" :input="{ planId, stat: chosenStat, energy }" submit="Wykonuj">
          <SelectField
            v-model="planId"
            name="planId"
            label="Pierścień"
            placeholder="Wybierz plan"
            :options="
              data.plans.map((p) => ({ value: p.id, label: `${p.name} (poziom ${p.level}, do +${p.maxBonus})` }))
            "
          />
          <SelectField
            v-if="plan?.canChoose"
            v-model="stat"
            name="stat"
            label="Premia do cechy"
            :options="statOptions"
          />
          <p v-else-if="plan" class="muted">
            Premia przypadnie losowej cesze: jej wybór wymaga {{ plan.level * 4 }} poziomu jubilerstwa.
          </p>
          <p v-if="plan">
            Jedna próba: zwykły pierścień, {{ plan.costs.energy }} energii oraz
            <CostList :costs="minerals" :stock="data.stock" />
          </p>
          <AmountField
            v-model="energy"
            name="energy"
            label="Energia do zużycia"
            hint="Mniej niż na jedną próbę oznacza pracę na raty, a nadmiar przepada"
            :max="Math.floor(data.energy)"
          />
        </ActionForm>
        <div>
          <StockList :stock="data.stock" :energy="data.energy" />
          <p>Zwykłych pierścieni w plecaku: {{ data.rings }}</p>
        </div>
      </div>
    </PageSection>
  </GamePage>
</template>
