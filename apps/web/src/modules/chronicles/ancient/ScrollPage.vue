<script setup lang="ts">
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'

const SHELVES = {
  'wasteland-library': '/pradawne-kroniki/wasteland/biblioteka',
  'wasteland-chronicle': '/pradawne-kroniki/wasteland/kronika',
  'vallheru-library': '/pradawne-kroniki/vallheru/biblioteka',
  'vallheru-newspaper': '/pradawne-kroniki/vallheru/vallweek',
}
const props = defineProps<{ collection: keyof typeof SHELVES; id: string }>()
const scroll = useGameQuery((api) => api.chronicles.ancient.text, {
  collection: props.collection,
  id: Number(props.id),
})
const shelf = computed(() => SHELVES[props.collection])
</script>

<template>
  <GamePage v-slot="{ data }" :title="scroll.data.value?.title ?? 'Pradawne Kroniki'" :query="scroll">
    <p v-if="data.author" class="muted">Autor: {{ data.author }}</p>
    <RichText :source="data.body" />
    <RouterLink :to="shelf">Odłóż zwój na półkę</RouterLink>
  </GamePage>
</template>
