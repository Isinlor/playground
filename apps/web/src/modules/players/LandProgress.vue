<script setup lang="ts">
import { formatDecimal, formatNumber } from '@orodlin/shared'
import type { Outputs } from '@/lib/trpc'
import { medalImage } from './labels'

/** Medal i to, jaka część krainy go zdobyła. */
defineProps<{ achievement: Outputs['players']['landAchievements'][number] }>()
</script>

<template>
  <div class="land-medal">
    <img :src="medalImage(achievement.icon)" alt="" />
    <div>
      <h3><slot>{{ achievement.title }}</slot></h3>
      <p class="muted">{{ achievement.hint }}: {{ formatNumber(achievement.goal) }}</p>
      <p>
        Postęp krainy w odblokowaniu osiągnięcia:
        <strong>{{ formatDecimal(achievement.percent) }}%</strong> ({{ formatNumber(achievement.owners) }})
      </p>
      <progress :value="achievement.percent" max="100" :aria-label="`Postęp krainy: ${achievement.title}`" />
    </div>
  </div>
</template>

<style scoped>
.land-medal {
  display: grid;
  grid-template-columns: 5rem minmax(0, 1fr);
  align-items: center;
  gap: 0.75rem;
  margin-bottom: 1rem;

  h3,
  p {
    margin: 0;
  }
  progress {
    width: 100%;
    accent-color: var(--accent);
  }
}
</style>
