<script setup lang="ts">
import { computed } from 'vue'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import PanelMenu from './PanelMenu.vue'
import VerificationList from './VerificationList.vue'

const { can } = useMe()
const panel = useGameQuery(
  (api) => api.admin.panel,
  () => ({ name: 'gamemaster' as const }),
)
const groups = computed(() => [
  {
    title: 'Narzędzia Mistrza Gry',
    links: [
      { to: '/panel/postac', label: 'Zmień graczowi imię lub profil' },
      { to: '/panel/postac', label: 'Zmień graczowi wizerunek' },
      {
        to: '/plotki/poczekalnia',
        label: 'Sprawdź oczekujące plotki',
        count: panel.data.value?.waitingGossip,
      },
      { to: '/panel/zadania', label: 'Ustal, gdzie i kiedy zaczynają się zadania' },
    ],
  },
])
</script>

<template>
  <GamePage title="Panel Mistrza Gry" :query="panel">
    <p>Witaj w Panelu Mistrza Gry. Co chcesz zrobić?</p>
    <PanelMenu :groups="groups" />
    <VerificationList v-if="can('characterAccept')" />
  </GamePage>
</template>
