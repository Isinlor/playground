<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { GamePage } from '@/ui'

/** Rama podstron ustawień: dane konta i droga powrotna. */
defineProps<{ title: string }>()
defineSlots<{ default(props: { data: Outputs['account']['settings'] }): unknown }>()
const settings = useGameQuery((api) => api.account.settings)
</script>

<template>
  <GamePage :title="title" :query="settings">
    <template #head><RouterLink to="/konto">Wróć do opcji konta</RouterLink></template>
    <template #default="{ data }"><slot :data="data" /></template>
  </GamePage>
</template>
