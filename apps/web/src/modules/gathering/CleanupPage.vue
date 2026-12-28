<script setup lang="ts">
import { formatNumber, PLACES } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage, RichText } from '@/ui'
import content from './content.json'

const TITLES = { altara: PLACES.cleanup.label, ardulith: 'Podziemna wartownia', town3: 'Łajba' }

const job = useGameQuery((api) => api.gathering.cleanup)
const work = useAction((api) => api.gathering.cleanCity)
const amount = ref<number | null>(1)
const title = computed(() => TITLES[job.data.value?.town ?? 'altara'])
</script>

<template>
  <GamePage v-slot="{ data }" :title="title" :query="job">
    <template v-if="data.alive">
      <RichText :source="`${content.cleanup[data.town]} [b]${formatNumber(data.wage)}[/b] sztuk złota.`" />
      <ActionForm inline submit="Pracuj" :action="work" :input="{ amount }">
        <AmountField v-model="amount" name="amount" label="Ile razy" :max="data.energy" :step="data.step" />
      </ActionForm>
    </template>
    <p v-else>Nie możesz pracować, ponieważ jesteś martwy!</p>
  </GamePage>
</template>
