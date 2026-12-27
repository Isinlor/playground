<script setup lang="ts">
import { onMounted } from 'vue'
import { RouterLink } from 'vue-router'
import { formatDate } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage, PageSection, PlayerLink } from '@/ui'
import { bySection, SECTION_LABELS } from './sections'

const props = defineProps<{ id: string }>()
const issue = useGameQuery((api) => api.newspaper.issue, { id: Number(props.id) })
const visit = useAction((api) => api.newspaper.visit, { silent: true })
onMounted(() => visit.run())
</script>

<template>
  <GamePage v-slot="{ data }" :title="`Głos Orodlinu, numer ${id}`" :query="issue">
    <p class="muted">Wydany {{ formatDate(data.publishedAt) }}</p>
    <PageSection v-for="group in bySection(data.articles)" :key="group.section" :title="SECTION_LABELS[group.section]">
      <ul>
        <li v-for="article in group.articles" :key="article.id">
          <RouterLink :to="`/gazeta/artykul/${article.id}`">{{ article.title }}</RouterLink>,
          <PlayerLink :player="article.author" />
          <span class="muted"> · czytań: {{ article.views }}, komentarze: {{ article.comments }}</span>
          <span v-if="article.newComments" class="badge">nowe</span>
        </li>
      </ul>
    </PageSection>
    <RouterLink to="/gazeta">Wróć do redakcji</RouterLink>
  </GamePage>
</template>
