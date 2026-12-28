<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage } from '@/ui'
import content from './content.json'

const mine = useGameQuery((api) => api.gathering.mountainMine)
const prospect = useAction((api) => api.gathering.prospect)
const amount = ref<number | null>(null)
</script>

<template>
  <GamePage v-slot="{ data }" :title="PLACES.mountainMine.label" :query="mine">
    <template v-if="data.alive">
      <p>{{ content.mountainMine }}</p>
      <ActionForm inline submit="Szukaj minerałów" :action="prospect" :input="{ amount }">
        <AmountField v-model="amount" name="amount" label="Ile razy" :max="data.energy" />
      </ActionForm>
    </template>
    <p v-else>Nie możesz pracować w kopalni, ponieważ jesteś martwy!</p>
    <p><RouterLink :to="PLACES.mountains.path">Wróć w góry</RouterLink></p>
  </GamePage>
</template>
