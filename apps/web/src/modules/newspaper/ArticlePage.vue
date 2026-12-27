<script setup lang="ts">
import { onMounted } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage, PlayerLink, RichText } from '@/ui'
import CommentList from '../news/CommentList.vue'
import { SECTION_LABELS } from './sections'

const props = defineProps<{ id: string }>()
const article = useGameQuery((api) => api.newspaper.article, { id: Number(props.id) })
const read = useAction((api) => api.newspaper.read, { silent: true })
onMounted(() => read.run({ id: Number(props.id) }))
</script>

<template>
  <GamePage v-slot="{ data }" :title="article.data.value?.title ?? 'Głos Orodlinu'" :query="article">
    <p class="muted">
      {{ SECTION_LABELS[data.section] }}, autor: <PlayerLink :player="data.author" />
      <template v-if="data.issueId">, czytań: {{ data.views }}</template>
    </p>
    <RichText :source="data.body" />
    <nav v-if="data.previous || data.next" class="actions" aria-label="Sąsiednie strony">
      <RouterLink v-if="data.previous" class="btn quiet small" :to="`/gazeta/artykul/${data.previous.id}`" :title="data.previous.title">Poprzednia strona</RouterLink>
      <RouterLink v-if="data.next" class="btn quiet small" :to="`/gazeta/artykul/${data.next.id}`" :title="data.next.title">Następna strona</RouterLink>
    </nav>
    <template v-if="data.issueId">
      <CommentList subject="article" :id="data.id" />
      <RouterLink :to="`/gazeta/numer/${data.issueId}`">Wróć do spisu treści</RouterLink>
    </template>
    <p v-else>
      <RouterLink :to="`/gazeta/artykul/${data.id}/edycja`">Popraw artykuł</RouterLink> ·
      <RouterLink to="/gazeta/redakcja">Wróć do redakcji</RouterLink>
    </p>
  </GamePage>
</template>
