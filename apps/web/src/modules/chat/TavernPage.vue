<script setup lang="ts">
import { GamePage } from '@/ui'
import ChatRoom from './ChatRoom.vue'
import TavernTabs from './TavernTabs.vue'

defineProps<{ room: string }>()
</script>

<template>
  <GamePage title="Tawerna">
    <TavernTabs />
    <ChatRoom :key="room" :room="room" />
  </GamePage>
</template>
