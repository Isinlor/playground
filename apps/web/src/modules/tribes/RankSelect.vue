<script setup lang="ts">
import { useAction } from '@/lib/query'

/** Ranga klanowicza; wybór z listy od razu ją zmienia. */
const props = defineProps<{
  player: { id: number; name: string }
  rankId: number | null
  ranks: { id: number; name: string }[]
}>()
const setRank = useAction((api) => api.tribes.members.setRank)
const change = (event: Event) => {
  const { value } = event.target as HTMLSelectElement
  void setRank.run({ playerId: props.player.id, rankId: value ? Number(value) : null })
}
</script>

<template>
  <select class="input" :aria-label="`Ranga: ${player.name}`" :value="rankId ?? ''" :disabled="setRank.pending" @change="change">
    <option value="">Brak rangi</option>
    <option v-for="rank in ranks" :key="rank.id" :value="rank.id">{{ rank.name }}</option>
  </select>
</template>
