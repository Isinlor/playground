<script setup lang="ts">
import { computed } from 'vue'
import { useGameQuery } from '@/lib/query'
import { TabBar } from '@/ui'

const rooms = useGameQuery((api) => api.chat.rooms, undefined, { refetchInterval: 60_000 })
const tabs = computed(() => [
  ...(rooms.data.value?.tavern ?? []).map(({ room, title, count }) => ({
    to: room === 'izba' ? '/tawerna' : `/tawerna/${room}`,
    label: title,
    count,
  })),
  ...(rooms.data.value?.tribeRoom ? [{ to: '/tawerna/klan', label: 'Karczma klanowa' }] : []),
])
</script>

<template>
  <TabBar label="Wybierz pokój" :tabs="tabs" />
</template>
