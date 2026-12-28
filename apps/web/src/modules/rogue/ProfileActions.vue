<script setup lang="ts">
import { computed, ref } from 'vue'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, SelectField } from '@/ui'
import CrimeTable, { type Crime } from './CrimeTable.vue'
import { BURGLARY_GOODS, type BurglaryGoods, ESPIONAGE_TOPICS, type EspionageTopic } from './labels'
import SpyReport from './SpyReport.vue'

/** Przestępstwa, których łotrzyk może dopuścić się na oglądanym graczu i w jego strażnicy. */
const props = defineProps<{ profile: { ref: { id: number } } }>()
const playerId = computed(() => props.profile.ref.id)
const { me } = useMe()

const options = useGameQuery(
  (api) => api.rogue.playerCrimes,
  () => ({ playerId: playerId.value }),
  { enabled: () => me.value?.class === 'rogue' },
)
const goods = ref<BurglaryGoods | null>(null)
const topic = ref<EspionageTopic | null>(null)
const report = ref<string | null>(null)
const showReport = { onSuccess: (result: { report: string | null }) => (report.value = result.report) }

const pickpocket = useAction((api) => api.rogue.pickpocket)
const burgle = useAction((api) => api.rogue.burgle)
const spy = useAction((api) => api.rogue.spyOnPlayer, showReport)
const assassinate = useAction((api) => api.rogue.assassinate)
const spyOnOutpost = useAction((api) => api.rogue.spyOnOutpost, showReport)
const assassinateBeast = useAction((api) => api.rogue.assassinateBeast)

type PlayerCrime =
  | (Crime & { kind: 'pickpocket' | 'assassination' | 'outpost' })
  | (Crime & { kind: 'burglary' | 'espionage'; choice: boolean })
  | (Crime & { kind: 'beast'; id: number })
const crimes = computed<PlayerCrime[]>(() => {
  const found = options.data.value
  if (!found) return []
  const { pickpocket, burglary, espionage, assassination, outpost, beasts } = found
  return [
    { kind: 'pickpocket', key: 'pickpocket', label: 'Kradzież kieszonkowa', ...pickpocket },
    { kind: 'burglary', key: 'burglary', label: 'Kradzież z włamaniem', ...burglary },
    { kind: 'espionage', key: 'espionage', label: 'Wywiad', ...espionage },
    { kind: 'assassination', key: 'assassination', label: 'Skrytobójstwo', ...assassination },
    ...(outpost ? [{ kind: 'outpost' as const, key: 'outpost', label: 'Wywiad strażnicy', ...outpost }] : []),
    ...beasts.map((beast) => ({
      kind: 'beast' as const,
      key: `beast-${beast.id}`,
      label: `Skrytobójstwo bestii: ${beast.name}`,
      ...beast,
    })),
  ]
})
</script>

<template>
  <CrimeTable :crimes="crimes">
    <template #act="{ crime }">
      <ActionButton v-if="crime.kind === 'pickpocket'" variant="small" :action="pickpocket" :input="{ playerId }">
        Sięgnij do sakiewki
      </ActionButton>
      <template v-else-if="crime.kind === 'burglary'">
        <SelectField v-if="crime.choice" v-model="goods" name="goods" label="Co ukraść" :options="BURGLARY_GOODS" />
        <ActionButton variant="small" :action="burgle" :input="{ playerId, goods }">Włam się do skrytki</ActionButton>
      </template>
      <template v-else-if="crime.kind === 'espionage'">
        <SelectField v-if="crime.choice" v-model="topic" name="topic" label="Czego się dowiedzieć" :options="ESPIONAGE_TOPICS" />
        <ActionButton variant="small" :action="spy" :input="{ playerId, topic }">Szpieguj</ActionButton>
      </template>
      <ActionButton v-else-if="crime.kind === 'outpost'" variant="small" :action="spyOnOutpost" :input="{ playerId }">
        Szpieguj strażnicę
      </ActionButton>
      <ActionButton
        v-else-if="crime.kind === 'beast'"
        variant="danger small"
        :action="assassinateBeast"
        :input="{ playerId, beastId: crime.id }"
        confirm="Czy na pewno chcesz zabić tę bestię?"
      >
        Zabij bestię
      </ActionButton>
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
    <SpyReport v-if="report" :report="report" />
  </CrimeTable>
</template>
