<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'
import content from './content.json'

// Zapytanie sprawdza też, czy gracz może tu wejść.
const casino = useGameQuery((api) => api.casino.blackjack.overview)
</script>

<template>
  <GamePage title="Kasyno" :query="casino">
    <RichText :source="content.casino" />
    <p><RouterLink class="btn" to="/kasyno/oczko">Zagraj z Rekinowym Drewutem w Oczko</RouterLink></p>
  </GamePage>
</template>
