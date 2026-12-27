<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import BeastCard from './BeastCard.vue'

const props = defineProps<{ id: number }>()
const beast = useGameQuery(
  (api) => api.combat.bestiary.monster,
  () => ({ id: props.id }),
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Bestiariusz" :query="beast">
    <h2>{{ data.name }}</h2>
    <BeastCard :beast="data" />
    <p><RouterLink to="/bestiariusz">Wróć do spisu bestii</RouterLink></p>
  </GamePage>
</template>
