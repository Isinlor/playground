<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, PlayerField, SelectField } from '@/ui'
import StaffPage from './StaffPage.vue'

const RANKS = [
  { value: 'resident', label: 'Mieszkaniec' },
  { value: 'lawyer', label: 'Prawnik' },
  { value: 'juror', label: 'Ławnik' },
] as const
const setRank = useAction((api) => api.admin.setCourtRank)
const playerId = ref<number | null>(null)
const rank = ref<(typeof RANKS)[number]['value'] | null>(null)
</script>

<template>
  <StaffPage title="Panel Sędziego" :can="['judgeStuff']">
    <p>
      Możesz przyjąć w poczet ludzi sądu każdego, kto jest zwykłym mieszkańcem, oraz zmienić rangę prawnika, ławnika
      albo sędziego.
    </p>
    <ActionForm :action="setRank" :input="{ playerId, rank }" submit="Dodaj" @done="playerId = null">
      <PlayerField v-model="playerId" name="playerId" label="Gracz" />
      <SelectField v-model="rank" name="rank" label="Jako" :options="RANKS" placeholder="Wybierz rangę" />
    </ActionForm>
  </StaffPage>
</template>
