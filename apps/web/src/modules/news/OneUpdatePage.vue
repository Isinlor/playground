<script setup lang="ts">
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import CommentList from './CommentList.vue'
import StoryArticle from './StoryArticle.vue'

const props = defineProps<{ id: string }>()
const story = useGameQuery((api) => api.news.updates.show, { id: Number(props.id) })
const { can } = useMe()
const writes = computed(() => can('adminStuff') || can('techStuff'))
</script>

<template>
  <GamePage v-slot="{ data }" :title="story.data.value?.title ?? 'Wieść'" :query="story">
    <StoryArticle :story="data" :date="data.createdAt">
      <p v-if="data.editedAt" class="muted">Ostatnia zmiana: {{ formatDateTime(data.editedAt) }}</p>
      <p v-if="writes"><RouterLink :to="`/wiesci/${data.id}/edycja`">Zmień</RouterLink></p>
    </StoryArticle>
    <CommentList subject="update" :id="data.id" />
    <RouterLink to="/wiesci">Wróć do wieści</RouterLink>
  </GamePage>
</template>
