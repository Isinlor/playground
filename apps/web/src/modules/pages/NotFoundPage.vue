<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { GamePage } from '@/ui'
</script>

<template>
  <GamePage title="Nie ma takiego miejsca">
    <p>Droga, którą idziesz, donikąd nie prowadzi.</p>
    <RouterLink to="/">Wróć na znany szlak</RouterLink>
  </GamePage>
</template>
