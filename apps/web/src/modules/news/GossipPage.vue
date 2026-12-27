<script setup lang="ts">
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { useVisited } from '@/lib/visited'
import { GamePage } from '@/ui'
import StoryBoard from './StoryBoard.vue'

const board = useGameQuery((api) => api.news.gossip.board)
const { can } = useMe()
const moderates = computed(() => can('adminStuff') || can('princeStuff') || can('gamemasterStuff'))
useVisited('news')
</script>

<template>
  <GamePage v-slot="{ data }" title="Plotki" :query="board">
    <div class="actions">
      <RouterLink class="btn" to="/plotki/dodaj">Dodaj nową plotkę</RouterLink>
      <RouterLink v-if="moderates" class="btn quiet" to="/plotki/poczekalnia">Sprawdź oczekujące plotki</RouterLink>
      <span class="muted">oczekujące: {{ data.waiting }}, zaakceptowane: {{ data.accepted }}</span>
    </div>
    <StoryBoard v-if="data.items.length" :stories="data.items" path="/plotki" earlier="Wcześniejsze plotki" />
    <p v-else class="empty">Nikt jeszcze niczego nie wyszeptał.</p>
  </GamePage>
</template>

<style scoped>
.actions {
  margin-bottom: 1rem;
}
</style>
