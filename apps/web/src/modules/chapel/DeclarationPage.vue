<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, GamePage, PlayerField } from '@/ui'
import content from './content.json'

// Zapytanie sprawdza prawo wstępu do kaplicy, zanim gracz wypełni deklarację.
const chapel = useGameQuery((api) => api.chapel.overview)
const propose = useAction((api) => api.chapel.propose)
const playerId = ref<number | null>(null)
</script>

<template>
  <GamePage title="Zgłoś ślub" :query="chapel">
    <p>{{ content.declaration }}</p>
    <ActionForm :action="propose" :input="{ playerId }" submit="Wyślij" confirm="Czy na pewno chcesz zawrzeć związek z tą osobą?" @done="playerId = null">
      <PlayerField v-model="playerId" name="playerId" label="Wybranka lub wybranek serca" />
    </ActionForm>
    <RouterLink to="/kaplica">Wróć do kaplicy</RouterLink>
  </GamePage>
</template>
