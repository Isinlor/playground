<script setup lang="ts">
import { useIntervalFn, useNow } from '@vueuse/core'
import { computed } from 'vue'
import { gameHour } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import { GamePanel, PlayerLink } from '@/ui'

const online = useGameQuery((api) => api.shell.online, undefined, { refetchInterval: 60_000 })
const now = useNow({ scheduler: (update) => useIntervalFn(update, 60_000) })
const timeOfDay = computed(() => {
  const hour = gameHour(now.value)
  if (hour < 7 || hour >= 21) return { image: 'night', label: 'Noc' }
  if (hour < 11) return { image: 'dawn', label: 'Świt' }
  if (hour < 17) return { image: 'daytime', label: 'Dzień' }
  return { image: 'twilight', label: 'Zmierzch' }
})
</script>

<template>
  <p style="text-align: center"><img :src="`/images/timesofday/${timeOfDay.image}.png`" :alt="timeOfDay.label" /></p>
  <GamePanel title="W krainie" class="side">
    <ul v-if="online.data.value">
      <li v-for="player in online.data.value.players" :key="player.id">
        <img v-if="player.icon" class="icon" :src="player.icon" :alt="player.role ?? ''" :title="player.role ?? ''" />
        <PlayerLink :player="player" />
      </li>
    </ul>
    <p v-if="online.data.value" class="muted">
      W tawernie: {{ online.data.value.rooms.izba }}<br />W piwnicy: {{ online.data.value.rooms.piwnica }}
    </p>
  </GamePanel>
</template>
