<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PlayerLink } from '@/ui'
import TextShelf from './TextShelf.vue'

const props = defineProps<{ id: string }>()
const author = useGameQuery((api) => api.library.author, { id: Number(props.id) })
</script>

<template>
  <GamePage v-slot="{ data }" title="Teksty autora" :query="author">
    <p>Autor: <strong><PlayerLink :player="data" /></strong></p>
    <TextShelf :author-id="data.id" />
    <RouterLink to="/biblioteka">Wróć do biblioteki</RouterLink>
  </GamePage>
</template>
