<script setup lang="ts">
import { PageSection, RichText } from '@/ui'

/** To, czego dowiedział się szpieg; ten sam tekst czeka w dzienniku. */
defineProps<{ report: string }>()
</script>

<template>
  <PageSection title="Raport szpiega"><RichText :source="report" /></PageSection>
</template>
