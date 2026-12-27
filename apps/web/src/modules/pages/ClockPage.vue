<script setup lang="ts">
import { useIntervalFn, useNow } from '@vueuse/core'
import { computed } from 'vue'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'
import content from './content/places.json'

const world = useGameQuery((api) => api.shell.world, undefined, { refetchInterval: 60_000 })
const now = useNow({ scheduler: (update) => useIntervalFn(update, 1000) })
const { me } = useMe()
const time = computed(() => now.value.toLocaleTimeString('pl-PL', { timeZone: 'Europe/Warsaw' }))
const untilReset = computed(() => {
  const next = world.data.value?.nextReset
  const minutes = Math.max(
    0,
    Math.ceil((new Date(next ?? now.value).getTime() - now.value.getTime()) / 60_000),
  )
  return `${Math.floor(minutes / 60)} godz. ${minutes % 60} min`
})
</script>

<template>
  <GamePage v-slot="{ data }" :title="me?.location === 'ardulith' ? 'Zegar miejski' : 'Zegar słoneczny'" :query="world">
    <RichText v-if="me?.location === 'ardulith'" :source="content.machine" />
    <p class="time">
      Jest <strong>{{ data.day }}. dzień {{ data.era }}. ery</strong>, godzina <strong role="timer">{{ time }}</strong>.
    </p>
    <p>Najbliższy reset za <strong>{{ untilReset }}</strong>.</p>
    <ul>
      <li><strong>Główny reset</strong> (początek dnia w Orodlinie) o godzinie <strong>24</strong>.</li>
      <li><strong>Odzyskanie energii</strong> dodatkowo o godzinach <strong>8, 10, 12, 14, 16, 18, 20, 21, 22 i 23</strong>.</li>
    </ul>
  </GamePage>
</template>

<style scoped>
.time {
  font-size: 1.3rem;
}
</style>
