<script setup lang="ts">
import { RouterLink } from 'vue-router'

defineProps<{
  collection: 'wasteland-library' | 'wasteland-chronicle' | 'vallheru-library' | 'vallheru-newspaper'
  scrolls: { id: number; title: string; author: string | null }[]
  label: string
}>()
</script>

<template>
  <ul :aria-label="label">
    <li v-for="scroll in scrolls" :key="scroll.id">
      <RouterLink :to="`/pradawne-kroniki/zwoj/${collection}/${scroll.id}`">{{ scroll.title }}</RouterLink>
      <span v-if="scroll.author" class="muted">, {{ scroll.author }}</span>
    </li>
  </ul>
</template>
