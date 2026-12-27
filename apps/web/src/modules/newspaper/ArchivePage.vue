<script setup lang="ts">
import { plural } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { formatDate } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'

const archive = useGameQuery((api) => api.newspaper.archive)
</script>

<template>
  <GamePage v-slot="{ data }" title="Archiwum Głosu Orodlinu" :query="archive">
    <ul v-if="data.length" aria-label="Dawne numery">
      <li v-for="issue in data" :key="issue.id">
        <RouterLink :to="`/gazeta/numer/${issue.id}`">Numer {{ issue.id }}</RouterLink>
        <span class="muted">
          , {{ formatDate(issue.publishedAt) }}, {{ issue.articles }} {{ plural(issue.articles, 'artykuł', 'artykuły', 'artykułów') }}
        </span>
      </li>
    </ul>
    <p v-else class="empty">Archiwum jest jeszcze puste.</p>
    <RouterLink to="/gazeta">Wróć do redakcji</RouterLink>
  </GamePage>
</template>
