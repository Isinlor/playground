<script setup lang="ts">
import { useAction } from '@/lib/query'
import { GamePage } from '@/ui'
import StoryForm from './StoryForm.vue'

const add = useAction((api) => api.news.updates.add)
</script>

<template>
  <GamePage title="Nowa wieść">
    <StoryForm :action="add" submit="Dodaj wieść" can-fable />
  </GamePage>
</template>
