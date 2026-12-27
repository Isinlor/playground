<script setup lang="ts">
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import EditPollForm from './EditPollForm.vue'

const current = useGameQuery((api) => api.polls.current)
</script>

<template>
  <GamePage v-slot="{ data }" title="Edycja ankiety" :query="current">
    <EditPollForm v-if="data.poll" :poll="data.poll" />
    <p v-else class="empty">Nie ma jeszcze ankiet.</p>
  </GamePage>
</template>
