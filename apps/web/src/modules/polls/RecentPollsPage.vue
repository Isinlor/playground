<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { formatDate } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'
import PollResults from './PollResults.vue'

const recent = useGameQuery((api) => api.polls.recent)
</script>

<template>
  <GamePage v-slot="{ data }" title="Ostatnie ankiety" :query="recent">
    <ul v-if="data.length" class="stack" aria-label="Ankiety">
      <li v-for="poll in data" :key="poll.id" class="card">
        <h2><RichText :source="poll.question" inline /></h2>
        <p class="muted">Ogłoszona {{ formatDate(poll.createdAt) }}</p>
        <PollResults :poll="poll" />
        <RouterLink :to="`/ankiety/${poll.id}`">Komentarze ({{ poll.comments }})</RouterLink>
      </li>
    </ul>
    <p v-else class="empty">Nie ma jeszcze ankiet.</p>
    <RouterLink to="/ankiety">Wróć do Hali Zgromadzeń</RouterLink>
  </GamePage>
</template>
