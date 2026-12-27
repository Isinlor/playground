<script setup lang="ts">
import { RouterLink } from 'vue-router'

/** Autor tekstu; nazwisko tych, którzy opuścili krainę, zostaje na okładce bez odnośnika. */
defineProps<{ id: number | null; name: string }>()
</script>

<template>
  <RouterLink v-if="id" :to="`/biblioteka/autor/${id}`">{{ name }}</RouterLink>
  <span v-else>{{ name }} <span class="muted">(poza Orodlinem)</span></span>
</template>
