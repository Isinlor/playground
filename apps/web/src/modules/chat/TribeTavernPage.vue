<script setup lang="ts">
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import ChatRoom from './ChatRoom.vue'
import TavernTabs from './TavernTabs.vue'

const rooms = useGameQuery((api) => api.chat.rooms)
</script>

<template>
  <GamePage v-slot="{ data }" title="Karczma klanowa" :query="rooms">
    <TavernTabs />
    <ChatRoom v-if="data.tribeRoom" :room="data.tribeRoom" />
    <p v-else class="empty">Nie należysz do klanu, który zbudował własną karczmę.</p>
  </GamePage>
</template>
