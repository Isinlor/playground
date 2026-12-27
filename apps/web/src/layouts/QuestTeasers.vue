<script setup lang="ts">
import { useRoute } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePanel, RichText } from '@/ui'

/** Zadania zaczynające się w odwiedzanym miejscu. */
const route = useRoute()
const quests = useGameQuery(
  (api) => api.shell.quests,
  () => ({ path: route.path }),
)
</script>

<template>
  <GamePanel v-if="quests.data.value?.length" title="Przygoda">
    <RichText v-for="quest in quests.data.value" :key="quest.id" :source="quest.teaser" />
  </GamePanel>
</template>
