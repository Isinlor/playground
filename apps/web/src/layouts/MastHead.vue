<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { useIntervalFn, useNow } from '@vueuse/core'
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'

const world = useGameQuery((api) => api.shell.world, undefined, { refetchInterval: 60_000 })
const now = useNow({ scheduler: (update) => useIntervalFn(update, 1000) })
const clock = computed(() =>
  now.value.toLocaleTimeString('pl-PL', { hour: '2-digit', minute: '2-digit', timeZone: 'Europe/Warsaw' }),
)
const untilReset = computed(() => {
  const next = world.data.value?.nextReset
  if (!next) return '–'
  const minutes = Math.max(0, Math.ceil((new Date(next).getTime() - now.value.getTime()) / 60_000))
  return `${Math.floor(minutes / 60)} godz. ${minutes % 60} min`
})
</script>

<template>
  <header class="masthead">
    <RouterLink class="brand" to="/">Orodlin</RouterLink>
    <dl v-if="world.data.value" aria-label="Informacje o krainie">
      <div><dt>Era</dt><dd>{{ world.data.value.era }}</dd></div>
      <div><dt>Dzień</dt><dd>{{ world.data.value.day }}</dd></div>
      <div><dt>Godzina</dt><dd>{{ clock }}</dd></div>
      <div><dt>Do resetu</dt><dd>{{ untilReset }}</dd></div>
      <div><dt>Mieszkańcy</dt><dd><RouterLink to="/mieszkancy">{{ formatNumber(world.data.value.playerCount) }}</RouterLink></dd></div>
      <div><dt>W krainie</dt><dd><RouterLink to="/online">{{ world.data.value.onlineCount }}</RouterLink></dd></div>
    </dl>
  </header>
</template>
