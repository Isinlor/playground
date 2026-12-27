<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { PlayerLink, RichText } from '@/ui'

/** Plotka albo wieść: podpis, treść i liczba komentarzy. */
defineProps<{
  story: {
    title: string
    body: string
    fable: boolean
    comments?: number
    author: { id: number; name: string; tag?: string; tagSuffix?: string }
  }
  date: string | Date
  /** Adres strony z komentarzami; pusty, gdy to właśnie ta strona. */
  to?: string
}>()
</script>

<template>
  <article :aria-label="story.title">
    <p class="muted">
      <span v-if="story.fable" class="badge">fabularna</span>
      {{ formatDateTime(date) }}, <PlayerLink :player="story.author" />
    </p>
    <RichText :source="story.body" />
    <slot />
    <p v-if="to"><RouterLink :to="to">Komentarze ({{ story.comments }})</RouterLink></p>
  </article>
</template>
