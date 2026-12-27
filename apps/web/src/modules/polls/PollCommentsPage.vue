<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'
import CommentList from '../news/CommentList.vue'
import PollResults from './PollResults.vue'

const props = defineProps<{ id: string }>()
const poll = useGameQuery((api) => api.polls.show, { id: Number(props.id) })
</script>

<template>
  <GamePage v-slot="{ data }" title="Ankieta" :query="poll">
    <h2><RichText :source="data.question" inline /></h2>
    <PollResults :poll="data" />
    <CommentList subject="poll" :id="data.id" />
    <RouterLink to="/ankiety">Wróć do Hali Zgromadzeń</RouterLink>
  </GamePage>
</template>
