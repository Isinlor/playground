<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, type Column, DataTable, PageSection, SelectField } from '@/ui'
import { BURGLARY_GOODS, type BurglaryGoods, ESPIONAGE_TOPICS, type EspionageTopic } from './labels'
import SpyReport from './SpyReport.vue'

/** Przestępstwa, których łotrzyk może dopuścić się na oglądanym graczu. */
const props = defineProps<{ profile: { ref: { id: number } } }>()
const playerId = computed(() => props.profile.ref.id)
const { me } = useMe()

const crimes = useGameQuery(
  (api) => api.rogue.playerCrimes,
  () => ({ playerId: playerId.value }),
  { enabled: () => me.value?.class === 'rogue' },
)
const goods = ref<BurglaryGoods | null>(null)
const topic = ref<EspionageTopic | null>(null)
const report = ref<string | null>(null)

const pickpocket = useAction((api) => api.rogue.pickpocket)
const burgle = useAction((api) => api.rogue.burgle)
const assassinate = useAction((api) => api.rogue.assassinate)
const spy = useAction((api) => api.rogue.spyOnPlayer, {
  onSuccess: (result) => (report.value = result.report),
})

const LABELS = {
  pickpocket: 'Kradzież kieszonkowa',
  burglary: 'Kradzież z włamaniem',
  espionage: 'Wywiad',
  assassination: 'Skrytobójstwo',
} as const
type Crime = keyof typeof LABELS
interface Row {
  crime: Crime
  chance: string
  energy: number
  refusal: string | null
}
const rows = computed<Row[]>(() => {
  const options = crimes.data.value
  return options ? (Object.keys(LABELS) as Crime[]).map((crime) => ({ crime, ...options[crime] })) : []
})
const columns: Column<Row>[] = [
  { key: 'crime', label: 'Przestępstwo', value: ({ crime }) => LABELS[crime] },
  { key: 'chance', label: 'Szansa' },
  { key: 'energy', label: 'Energia', value: ({ energy }) => formatDecimal(energy), numeric: true },
  { key: 'act', label: 'Działanie', value: () => null },
]
</script>

<template>
  <PageSection v-if="rows.length" title="Łotrzykowskie sztuczki">
    <DataTable label="Łotrzykowskie sztuczki" :columns="columns" :rows="rows" :row-key="(row) => row.crime">
      <template #act="{ row }">
        <span v-if="row.refusal" class="muted">{{ row.refusal }}</span>
        <ActionButton v-else-if="row.crime === 'pickpocket'" variant="small" :action="pickpocket" :input="{ playerId }">
          Sięgnij do sakiewki
        </ActionButton>
        <div v-else-if="row.crime === 'burglary'" class="stack">
          <SelectField v-if="crimes.data.value?.burglary.choice" v-model="goods" name="goods" label="Co ukraść" :options="BURGLARY_GOODS" />
          <ActionButton variant="small" :action="burgle" :input="{ playerId, goods }">Włam się do skrytki</ActionButton>
        </div>
        <div v-else-if="row.crime === 'espionage'" class="stack">
          <SelectField v-if="crimes.data.value?.espionage.choice" v-model="topic" name="topic" label="Czego się dowiedzieć" :options="ESPIONAGE_TOPICS" />
          <ActionButton variant="small" :action="spy" :input="{ playerId, topic }">Szpieguj</ActionButton>
        </div>
        <ActionButton
          v-else
          variant="danger small"
          :action="assassinate"
          :input="{ playerId }"
          confirm="Czy na pewno chcesz dokonać skrytobójstwa?"
        >
          Zabij
        </ActionButton>
      </template>
    </DataTable>
    <SpyReport v-if="report" :report="report" />
  </PageSection>
</template>

<style scoped>
.stack {
  justify-items: start;
  margin: 0;
}
</style>
