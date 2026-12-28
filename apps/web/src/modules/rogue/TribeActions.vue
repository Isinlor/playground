<script setup lang="ts">
import { computed, ref } from 'vue'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, SelectField } from '@/ui'
import CrimeTable, { type Crime } from './CrimeTable.vue'
import { TRIBE_STORES, type TribeStore } from './labels'
import SpyReport from './SpyReport.vue'

/** Przestępstwa, których łotrzyk może dopuścić się w siedzibie oglądanego klanu. */
const props = defineProps<{ tribe: { id: number } }>()
const tribeId = computed(() => props.tribe.id)
const { me } = useMe()

const options = useGameQuery(
  (api) => api.rogue.tribeCrimes,
  () => ({ tribeId: tribeId.value }),
  { enabled: () => me.value?.class === 'rogue' },
)
const store = ref<TribeStore | null>(null)
const report = ref<string | null>(null)

const robTreasury = useAction((api) => api.rogue.robTreasury)
const robStore = useAction((api) => api.rogue.robStore)
const spy = useAction((api) => api.rogue.spyOnTribe, {
  onSuccess: (result) => (report.value = result.report),
})

type TribeCrime = Crime & { choice?: boolean }
const crimes = computed<TribeCrime[]>(() => {
  const found = options.data.value
  if (!found) return []
  return [
    { key: 'treasury', label: 'Włamanie do skarbca', ...found.treasury },
    { key: 'store', label: 'Włamanie do magazynów', ...found.store },
    { key: 'espionage', label: 'Wywiad', ...found.espionage },
  ]
})
</script>

<template>
  <CrimeTable :crimes="crimes">
    <template #act="{ crime }">
      <ActionButton v-if="crime.key === 'treasury'" variant="small" :action="robTreasury" :input="{ tribeId }">
        Włam się do skarbca
      </ActionButton>
      <template v-else-if="crime.key === 'store'">
        <SelectField v-if="crime.choice" v-model="store" name="store" label="Dokąd się włamać" :options="TRIBE_STORES" />
        <ActionButton variant="small" :action="robStore" :input="{ tribeId, store }">Włam się do magazynów</ActionButton>
      </template>
      <ActionButton v-else variant="small" :action="spy" :input="{ tribeId }">Szpieguj klan</ActionButton>
    </template>
    <SpyReport v-if="report" :report="report" />
  </CrimeTable>
</template>
