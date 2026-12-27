<script setup lang="ts">
import { RouterLink } from 'vue-router'

defineProps<{ player: { id: number; name: string; tag?: string; tagSuffix?: string } }>()
</script>

<template>
  <span v-if="player.id === 0">{{ player.name }}</span>
  <RouterLink v-else :to="`/gracz/${player.id}`">{{ player.tag }}{{ player.name }}{{ player.tagSuffix }}</RouterLink>
</template>
