<script setup lang="ts">
import { formatDecimal, STAT_GENITIVE, STAT_LABELS, STATS, type Stat } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage, PageSection, RichText, SelectField } from '@/ui'
import content from './content.json'

const school = useGameQuery((api) => api.combat.training.overview)
const train = useAction((api) => api.combat.training.train)
const stat = ref<Stat | null>('strength')
const times = ref<number | null>(1)
const intros: Partial<Record<string, string>> = content.training

const forecast = computed(() => {
  const data = school.data.value
  if (!data || !stat.value || !times.value) return undefined
  const gain = formatDecimal(data.gains[stat.value] * times.value)
  return `Koszt treningu: ${times.value * data.energyCost} energii. Zyskasz ${gain} ${STAT_GENITIVE[stat.value]}. Trenować?`
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Szkolenie" :query="school">
    <RichText :source="intros[data.town] ?? ''" />
    <ul aria-label="Cennik">
      <li v-for="key in STATS" :key="key">
        {{ data.energyCost }} energii za <strong>{{ formatDecimal(data.gains[key]) }}</strong> {{ STAT_GENITIVE[key] }}
      </li>
    </ul>
    <PageSection title="Trening">
      <ActionForm :action="train" :input="{ stat, times }" submit="Trenuj" :confirm="forecast">
        <SelectField
          v-model="stat"
          name="stat"
          label="Cecha"
          :options="STATS.map((value) => ({ value, label: STAT_LABELS[value] }))"
        />
        <AmountField v-model="times" name="times" label="Ile razy" :max="data.maxTimes" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>
