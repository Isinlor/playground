<script setup lang="ts">
import { PageSection } from '@/ui'
import StoryArticle from './StoryArticle.vue'

interface Story {
  id: number
  title: string
  body: string
  fable: boolean
  comments: number
  createdAt: string | Date
  publishedAt?: string | Date | null
  author: { id: number; name: string }
}
/** Najnowszy tekst w całości, a pod nim wcześniejsze, zwinięte do tytułów. */
defineProps<{ stories: Story[]; path: string; earlier: string }>()
</script>

<template>
  <template v-if="stories[0]">
    <PageSection :title="stories[0].title">
      <StoryArticle :story="stories[0]" :date="stories[0].publishedAt ?? stories[0].createdAt" :to="`${path}/${stories[0].id}`" />
    </PageSection>
    <PageSection v-if="stories.length > 1" :title="earlier">
      <details v-for="story in stories.slice(1)" :key="story.id" class="story">
        <summary>{{ story.title }}</summary>
        <StoryArticle :story="story" :date="story.publishedAt ?? story.createdAt" :to="`${path}/${story.id}`" />
      </details>
    </PageSection>
  </template>
</template>

<style scoped>
.story {
  border-bottom: 1px solid var(--line-soft);

  > summary {
    padding: 0.4rem 0;
    font-weight: 700;
    cursor: pointer;
  }
}
</style>
