<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import EntryForm from './EntryForm.vue'

const world = useGameQuery((api) => api.shell.world)
const write = useAction((api) => api.chronicles.write)
</script>

<template>
  <GamePage v-slot="{ data }" title="Pisz Kroniki" :query="world">
    <EntryForm :action="write" :initial="{ era: data.era, day: data.day, title: '', body: '' }" submit="Zapisz w Kronikach" />
  </GamePage>
</template>
