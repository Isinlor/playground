<script setup lang="ts">
import { RouterLink, useRoute } from 'vue-router'

defineProps<{ label: string; tabs: readonly { to: string; label: string; count?: number }[] }>()
const route = useRoute()
const isCurrent = (to: string) => (to.includes('?') ? route.fullPath === to : route.path === to)
</script>

<template>
  <nav :aria-label="label">
    <ul class="tabs">
      <li v-for="tab in tabs" :key="tab.to">
        <RouterLink :to="tab.to" :aria-current="isCurrent(tab.to) ? 'page' : undefined">
          {{ tab.label }} <span v-if="tab.count" class="badge">{{ tab.count }}</span>
        </RouterLink>
      </li>
    </ul>
  </nav>
</template>
