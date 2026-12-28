<script setup lang="ts">
import {
  RESOURCE_GROUP_LABELS,
  RESOURCE_GROUPS,
  RESOURCE_LABELS,
  type Resource,
  resourceIcon,
} from '@orodlin/shared'
import { GamePage, PageSection, RichText } from '@/ui'
import content from './content.json'
import RichesTabs from './RichesTabs.vue'

const texts: Record<string, string> = content.resources
const resourceEntry = (resource: Resource) => ({
  key: resource,
  label: RESOURCE_LABELS[resource],
  icon: resourceIcon(resource),
})
const GROUPS = [
  ...(['ores', 'metals', 'woods', 'herbs'] as const).map((group) => ({
    title: RESOURCE_GROUP_LABELS[group],
    entries: RESOURCE_GROUPS[group].map(resourceEntry),
  })),
  {
    title: 'Bogactwa',
    entries: [
      { key: 'gold', label: 'Złoto', icon: 'gold.png' },
      { key: 'map', label: 'Mapy', icon: 'map.png' },
    ],
  },
]
</script>

<template>
  <GamePage title="Encyklopedia surowców">
    <RichesTabs />
    <PageSection v-for="group in GROUPS" :key="group.title" :title="group.title">
      <details v-for="entry in group.entries" :key="entry.key">
        <summary>{{ entry.label }}</summary>
        <div class="entry">
          <img :src="`/images/icons/minerals/large/${entry.icon}`" alt="" loading="lazy" />
          <RichText :source="texts[entry.key]!" />
        </div>
      </details>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.entry {
  display: flex;
  align-items: flex-start;
  gap: 1rem;
  padding: 0.6rem 0;

  img {
    flex: none;
    max-width: 6rem;
  }
}
</style>
