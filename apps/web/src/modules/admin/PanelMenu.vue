<script setup lang="ts">
import type { Permission } from '@orodlin/shared'
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { PageSection } from '@/ui'

export interface PanelLink {
  to: string
  label: string
  /** Wystarczy jedno z uprawnień; bez nich odnośnika nie widać. */
  can?: readonly Permission[]
  /** Liczba czekających spraw. */
  count?: number
}
/** Narzędzia panelu, pogrupowane jak dawniej; każdy widzi tylko te, których może użyć. */
const props = defineProps<{ groups: readonly { title: string; links: readonly PanelLink[] }[] }>()
const { can } = useMe()
const visible = computed(() =>
  props.groups
    .map((group) => ({ ...group, links: group.links.filter((link) => !link.can || link.can.some(can)) }))
    .filter((group) => group.links.length),
)
</script>

<template>
  <div class="cards">
    <PageSection v-for="group in visible" :key="group.title" :title="group.title" class="card">
      <ul class="plain">
        <li v-for="link in group.links" :key="link.label">
          <RouterLink :to="link.to">{{ link.label }}</RouterLink>
          <span v-if="link.count" class="badge">{{ link.count }}</span>
        </li>
      </ul>
    </PageSection>
  </div>
</template>

<style scoped>
/* W siatce odstępy robi `gap`, a nie margines, który sekcje mają na zwykłej stronie. */
.card {
  margin: 0;
}
</style>
