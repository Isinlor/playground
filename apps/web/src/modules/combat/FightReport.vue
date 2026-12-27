<script setup lang="ts">
import { PageSection, RichText } from '@/ui'

/** Opis stoczonej walki: kolejne ciosy, a pod nimi wynik, zdobycze i straty. */
defineProps<{ report: readonly string[]; summary?: readonly string[]; title?: string }>()
</script>

<template>
  <PageSection :title="title ?? 'Przebieg walki'">
    <ol v-if="report.length" class="fight-report">
      <li v-for="(line, index) in report" :key="index"><RichText :source="line" inline /></li>
    </ol>
    <RichText v-for="(line, index) in summary" :key="index" :source="line" />
  </PageSection>
</template>

<style scoped>
.fight-report {
  max-height: 24rem;
  margin: 0 0 1rem;
  padding: 0.75rem 1rem 0.75rem 3rem;
  overflow-y: auto;
  border: 1px solid var(--line-soft);
  border-radius: var(--radius);
}
</style>
