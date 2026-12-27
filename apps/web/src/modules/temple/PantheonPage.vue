<script setup lang="ts">
import { DEITIES, DEITY_LABELS, type Deity } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection, RichText } from '@/ui'
import gods from './content/gods.json'
import TempleTabs from './TempleTabs.vue'

const temple = useGameQuery((api) => api.temple.overview)
const chosen = ref<Deity | null>(null)
const deity = computed(() => chosen.value ?? temple.data.value?.deity ?? DEITIES[0])
</script>

<template>
  <GamePage title="Panteon Orodlin" :query="temple">
    <TempleTabs />
    <p>Na ścianach wiszą wizerunki bóstw, a w starej księdze na cokole spisano ich dzieje.</p>
    <div class="actions gods" role="group" aria-label="Bóstwa">
      <button
        v-for="god in DEITIES"
        :key="god"
        type="button"
        class="btn small"
        :class="{ quiet: god !== deity }"
        :aria-pressed="god === deity"
        @click="chosen = god"
      >
        {{ DEITY_LABELS[god] }}
      </button>
    </div>
    <PageSection :title="DEITY_LABELS[deity]"><RichText :source="gods[deity]" /></PageSection>
  </GamePage>
</template>

<style scoped>
.gods {
  margin-bottom: 1rem;
}
</style>
