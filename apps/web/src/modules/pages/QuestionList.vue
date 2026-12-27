<script setup lang="ts">
import { PageSection, RichText } from '@/ui'

/** Pytania i odpowiedzi podzielone na tematy; odpowiedź rozwija się po kliknięciu. */
defineProps<{ topics: { topic: string; intro: string; items: { question: string; answer: string }[] }[] }>()
</script>

<template>
  <PageSection v-for="topic in topics" :key="topic.topic" :title="topic.topic">
    <RichText v-if="topic.intro" :source="topic.intro" />
    <details v-for="item in topic.items" :key="item.question">
      <summary>{{ item.question }}</summary>
      <RichText :source="item.answer" />
    </details>
  </PageSection>
</template>

<style scoped>
details {
  border-bottom: 1px solid var(--line-soft);
}
summary {
  padding: 0.35rem 0;
  font-weight: 700;
  cursor: pointer;
}
</style>
