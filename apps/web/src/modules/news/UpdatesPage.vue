<script setup lang="ts">
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { useVisited } from '@/lib/visited'
import { GamePage } from '@/ui'
import StoryBoard from './StoryBoard.vue'

const board = useGameQuery((api) => api.news.updates.board)
const { can } = useMe()
const writes = computed(() => can('adminStuff') || can('techStuff'))
useVisited('updates')
</script>

<template>
  <GamePage v-slot="{ data }" title="Wieści" :query="board">
    <p v-if="writes"><RouterLink class="btn" to="/wiesci/dodaj">Dodaj wieść</RouterLink></p>
    <StoryBoard v-if="data.length" :stories="data" path="/wiesci" earlier="Wcześniejsze wieści" />
    <p v-else class="empty">Heroldowie nie mają jeszcze nic do ogłoszenia.</p>
  </GamePage>
</template>
