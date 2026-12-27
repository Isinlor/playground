<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import TextShelf from './TextShelf.vue'

const props = defineProps<{ id: string }>()
const series = useGameQuery((api) => api.library.oneSeries, { id: Number(props.id) })
</script>

<template>
  <GamePage v-slot="{ data }" :title="`Seria: ${series.data.value?.title ?? ''}`" :query="series">
    <TextShelf :series-id="data.id" />
    <div class="actions">
      <RouterLink v-if="data.mine" class="btn" :to="`/biblioteka/dodaj?seria=${data.id}`">Dopisz kolejną część</RouterLink>
      <RouterLink to="/biblioteka">Wróć do biblioteki</RouterLink>
    </div>
  </GamePage>
</template>
