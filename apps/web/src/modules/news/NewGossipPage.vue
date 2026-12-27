<script setup lang="ts">
import { useMe } from '@/lib/me'
import { useAction } from '@/lib/query'
import { GamePage } from '@/ui'
import StoryForm from './StoryForm.vue'

const add = useAction((api) => api.news.gossip.add)
const { can } = useMe()
</script>

<template>
  <GamePage title="Nowa plotka">
    <p>Masz nowinę wartą rozgłoszenia? Najpierw trafi do poczekalni, a po zaakceptowaniu obiegnie całą krainę.</p>
    <StoryForm :action="add" submit="Dodaj plotkę" :can-fable="can('viewFable')" />
  </GamePage>
</template>
