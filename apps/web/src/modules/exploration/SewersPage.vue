<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage, PageSection, RichText } from '@/ui'
import content from './content.json'

const sewers = useGameQuery((api) => api.exploration.sewers.overview)
const story = ref<string | null>(null)
const explore = useAction((api) => api.exploration.sewers.explore, {
  onSuccess: (result) => (story.value = result.story),
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Kanały" :query="sewers">
    <PageSection v-if="story" title="W kanałach"><RichText :source="story" /></PageSection>
    <RichText v-else :source="content.sewers" />
    <div class="actions">
      <ActionButton :action="explore">{{ story ? 'Zwiedzaj dalej' : 'Tak, zwiedzaj kanały' }}</ActionButton>
      <span class="muted">
        Zwiedzanie kosztuje {{ formatDecimal(data.cost) }} energii, a masz jej {{ formatDecimal(data.energy) }}.
      </span>
    </div>
  </GamePage>
</template>
