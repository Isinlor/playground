<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import StoryForm from './StoryForm.vue'

const props = defineProps<{ id: string }>()
const story = useGameQuery((api) => api.news.updates.show, { id: Number(props.id) })
const edit = useAction((api) => api.news.updates.edit)
</script>

<template>
  <GamePage v-slot="{ data }" title="Edycja wieści" :query="story">
    <StoryForm :id="data.id" :action="edit" :initial="data" submit="Zapisz" can-fable />
  </GamePage>
</template>
