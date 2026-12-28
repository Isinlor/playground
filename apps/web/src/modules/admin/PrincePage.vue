<script setup lang="ts">
import { computed } from 'vue'
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import PanelMenu from './PanelMenu.vue'

const panel = useGameQuery(
  (api) => api.admin.panel,
  () => ({ name: 'prince' as const }),
)
const groups = computed(() => [
  {
    title: 'Porządek w krainie',
    links: [
      { to: '/panel/lochy', label: 'Wyślij gracza do więzienia' },
      { to: '/panel/grzywna', label: 'Zabierz złoto graczowi' },
      { to: '/panel/karczmarza', label: 'Zablokuj/odblokuj wiadomości od gracza na czacie' },
      { to: '/panel/karczmarza', label: 'Wyczyść karczmę' },
      { to: '/panel/karczmarza#archiwum', label: 'Archiwum karczmy', can: ['innkeeperStuff'] as const },
      { to: '/panel/blokada-poczty', label: 'Zablokuj/odblokuj wiadomości od gracza na poczcie' },
      { to: '/panel/adresy-ip', label: 'Szpieguj IP', can: ['spyIP'] as const },
    ],
  },
  {
    title: 'Postacie i wieści',
    links: [
      { to: '/panel/postac', label: 'Zmień graczowi imię lub profil' },
      { to: '/panel/postac', label: 'Zmień graczowi wizerunek' },
      {
        to: '/plotki/poczekalnia',
        label: 'Sprawdź oczekujące plotki',
        count: panel.data.value?.waitingGossip,
      },
      { to: '/plotki/dodaj', label: 'Dodaj plotkę' },
      { to: '/zespol', label: 'Zespół Orodlin' },
    ],
  },
])
</script>

<template>
  <GamePage title="Panel Księcia" :query="panel">
    <p>Witaj w panelu Księcia. Co chcesz zrobić?</p>
    <PanelMenu :groups="groups" />
  </GamePage>
</template>
