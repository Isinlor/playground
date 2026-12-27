<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, RichText, StatList } from '@/ui'
import { ARENAS, talentsLabel } from './labels'

const props = defineProps<{ id: number }>()
const details = useGameQuery(
  (api) => api.cores.speciesDetails,
  () => ({ id: props.id }),
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Gatunek chowańca" :query="details">
    <h2>{{ data.name }}</h2>
    <StatList
      label="Gatunek"
      :items="[
        { label: 'Arena', value: ARENAS[data.arena].label },
        { label: 'Atuty', value: talentsLabel(data.talents) },
      ]"
    />
    <RichText :source="data.description" />
    <p><RouterLink to="/chowance/gatunki">Wszystkie gatunki</RouterLink></p>
  </GamePage>
</template>
