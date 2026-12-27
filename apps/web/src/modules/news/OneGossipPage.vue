<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import CommentList from './CommentList.vue'
import StoryArticle from './StoryArticle.vue'

const props = defineProps<{ id: string }>()
const story = useGameQuery((api) => api.news.gossip.show, { id: Number(props.id) })
</script>

<template>
  <GamePage v-slot="{ data }" :title="story.data.value?.title ?? 'Plotka'" :query="story">
    <StoryArticle :story="data" :date="data.publishedAt!" />
    <CommentList subject="gossip" :id="data.id" />
    <RouterLink to="/plotki">Wróć do plotek</RouterLink>
  </GamePage>
</template>
