<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'
import content from './content.json'

const arena = useGameQuery((api) => api.combat.arena.overview)
const intros: Partial<Record<string, string>> = content.arena
</script>

<template>
  <GamePage v-slot="{ data }" title="Arena Walk" :query="arena">
    <RichText :source="intros[data.town] ?? ''" />
    <ul>
      <li><RouterLink to="/arena/rywale">Chcę walczyć z osobami na tym samym poziomie co ja albo wyższym.</RouterLink></li>
      <li v-if="data.hasMonsters"><RouterLink to="/arena/potwory">Chcę trenować z potworami.</RouterLink></li>
      <li><RouterLink :to="PLACES.fightLogs.path">Chcę zobaczyć historię swoich walk.</RouterLink></li>
    </ul>
  </GamePage>
</template>
