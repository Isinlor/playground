<script setup lang="ts">
import { computed } from 'vue'
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import PanelMenu from './PanelMenu.vue'

const panel = useGameQuery(
  (api) => api.admin.panel,
  () => ({ name: 'administration' as const }),
)
const groups = computed(() => [
  {
    title: 'Wieści/plotki/ankiety',
    links: [
      { to: '/wiesci/dodaj', label: 'Dodaj wieść' },
      {
        to: '/plotki/poczekalnia',
        label: 'Sprawdź oczekujące plotki',
        count: panel.data.value?.waitingGossip,
      },
      { to: '/plotki/dodaj', label: 'Dodaj plotkę' },
      { to: '/ankiety/nowa', label: 'Dodaj nową ankietę' },
    ],
  },
  {
    title: 'Banowanie/kasowanie kont',
    links: [
      { to: '/panel/dzienniki', label: 'Logi graczy' },
      { to: '/panel/blokady', label: 'Zbanuj/odbanuj gracza' },
      { to: '/panel/konta', label: 'Skasuj użytkownika lub nieaktywnych graczy' },
      { to: '/panel/adresy-ip', label: 'Szpieguj IP', can: ['spyIP'] as const },
      { to: '/panel/wielokrotne-konta', label: 'Szukanie multikont' },
      { to: '/panel/wielokrotne-konta#porownanie', label: 'Sprawdzanie informacji na podstawie ID' },
      { to: '/panel/poczta-gracza', label: 'Przeglądanie poczty graczy' },
    ],
  },
  {
    title: 'Opcje moderatora',
    links: [
      { to: '/panel/karczmarza', label: 'Zablokuj/odblokuj wiadomości od gracza na czacie' },
      { to: '/panel/blokada-poczty', label: 'Zablokuj/odblokuj wiadomości od gracza na poczcie' },
      { to: '/panel/karczmarza#archiwum', label: 'Archiwum karczmy', can: ['innkeeperStuff'] as const },
      { to: '/panel/karczmarza', label: 'Wyczyść karczmę' },
      { to: '/panel/slowa-zabronione', label: 'Dodaj/usuń słowo do listy słów zabronionych' },
    ],
  },
  {
    title: 'Operacje na graczach',
    links: [
      { to: '/panel/konta', label: 'Stwórz nowego gracza', can: ['createPlayers'] as const },
      { to: '/panel/konta', label: 'Zwykły i karny reset gracza', can: ['resetPlayers'] as const },
      { to: '/panel/nagrody', label: 'Przyznaj reputację' },
      { to: '/panel/nagrody', label: 'Dotuj użytkownika' },
      { to: '/panel/grzywna', label: 'Zabierz złoto graczowi' },
      { to: '/panel/lochy', label: 'Wyślij gracza do więzienia lub go uwolnij' },
      { to: '/panel/postac', label: 'Zmień graczowi imię lub profil' },
      { to: '/panel/postac', label: 'Zmień graczowi wizerunek' },
      { to: '/panel/role', label: 'Uprawnienia', can: ['viewGroups', 'editGroups'] as const },
      { to: '/aleja-zasluzonych', label: 'Dodaj gracza do Alei zasłużonych' },
      { to: '/panel/rozsylka', label: 'Wyślij wiadomość lub maila do wszystkich graczy' },
    ],
  },
  {
    title: 'Edycja elementów gry',
    links: [
      { to: '/panel/sklepy', label: 'Dodaj przedmiot' },
      { to: '/panel/potwory', label: 'Dodaj lub edytuj potwora' },
      { to: '/panel/sklepy', label: 'Dodaj plan u kowala lub w tartaku' },
      { to: '/panel/sklepy', label: 'Dodaj czar' },
    ],
  },
  {
    title: 'Opcje administracyjne',
    links: [
      { to: '/panel/swiat', label: 'Edytuj znaczniki meta' },
      { to: '/zmiany', label: 'Dodaj wpis o zmianach w grze', can: ['maintainChanges'] as const },
      { to: '/panel/swiat', label: 'Zablokuj/odblokuj rejestrację' },
      { to: '/panel/swiat', label: 'Zamknij/otwórz grę (blokada nie dotyczy grupy władców)' },
      { to: '/panel/swiat', label: 'Rozpocznij nową erę' },
    ],
  },
])
</script>

<template>
  <GamePage v-slot="{ data }" title="Panel administracyjny" :query="panel">
    <p>Witaj w panelu administracyjnym. Co chcesz zrobić?</p>
    <p v-if="data.closedByAdmin !== null" class="card">
      Gra jest zamknięta dla wszystkich oprócz grupy władców. Powód: {{ data.closedByAdmin }}
    </p>
    <p v-if="!data.registrationOpen" class="card">Rejestracja nowych graczy jest zablokowana.</p>
    <PanelMenu :groups="groups" />
  </GamePage>
</template>
