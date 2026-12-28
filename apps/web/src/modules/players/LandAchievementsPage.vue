<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import LandProgress from './LandProgress.vue'

const { me } = useMe()
const land = useGameQuery((api) => api.players.landAchievements)
</script>

<template>
  <GamePage v-slot="{ data }" title="Osiągnięcia krainy" :query="land">
    <p>Przeglądasz statystyki krainy dla wszystkich osiągnięć.</p>
    <p v-if="me"><RouterLink :to="`/osiagniecia/gracz/${me.id}`">Wróć do swoich osiągnięć</RouterLink></p>
    <ul class="plain" aria-label="Osiągnięcia krainy">
      <li v-for="achievement in data" :key="achievement.key">
        <LandProgress :achievement="achievement">
          <RouterLink :to="`/osiagniecia/krainy/${achievement.key}`">{{ achievement.title }}</RouterLink>
        </LandProgress>
      </li>
    </ul>
  </GamePage>
</template>
