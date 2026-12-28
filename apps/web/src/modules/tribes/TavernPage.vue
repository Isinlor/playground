<script setup lang="ts">
import { useGameQuery } from '@/lib/query'
import ChatRoom from '@/modules/chat/ChatRoom.vue'
import TribePage from './TribePage.vue'

const rooms = useGameQuery((api) => api.chat.rooms)
</script>

<template>
  <TribePage v-slot="{ data }" title="Karczma klanowa" :query="rooms">
    <ChatRoom v-if="data.tribeRoom" :room="data.tribeRoom" />
    <p v-else class="empty">Twój klan nie wybudował jeszcze karczmy.</p>
  </TribePage>
</template>
