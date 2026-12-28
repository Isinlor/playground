<script setup lang="ts">
import { formatDecimal, formatNumber, PLACES } from '@orodlin/shared'
import { ref, watch } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage } from '@/ui'

const info = useGameQuery((api) => api.equipment.restInfo)
const rest = useAction((api) => api.equipment.rest)
const times = ref<number | null>(null)
watch(
  () => info.data.value?.suggested,
  (suggested) => (times.value = suggested || null),
  { immediate: true },
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Odpoczynek" :query="info">
    <p>
      Tutaj możesz odpocząć, regenerując swoje <strong>punkty magii</strong>. Obecnie możesz odzyskać
      <strong>{{ formatNumber(data.missing) }}</strong> z nich. Jeden odpoczynek przywraca do
      {{ formatNumber(data.perRest) }} punktów magii i kosztuje {{ formatDecimal(data.energyPerRest) }} energii.
    </p>
    <ActionForm :action="rest" :input="{ times }" submit="Odpoczywaj">
      <AmountField v-model="times" name="times" label="Ile razy chcesz odpocząć" />
    </ActionForm>
    <p><RouterLink :to="PLACES.stats.path">Powrót do statystyk</RouterLink></p>
  </GamePage>
</template>
