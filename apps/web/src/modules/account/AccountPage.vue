<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { GamePage } from '@/ui'

const GROUPS = [
  {
    title: 'Postać',
    links: [
      { to: '/konto/imie', label: 'Zmień imię' },
      { to: '/konto/profil', label: 'Edytuj profil' },
      { to: '/konto/opis', label: 'Opis' },
      { to: '/konto/awatar', label: 'Edytuj awatar' },
      { to: '/konto/rangi', label: 'Zmień główną rangę' },
      { to: '/konto/sygnatury', label: 'Sygnatury' },
      { to: '/konto/immunitet', label: 'Immunitet' },
      { to: '/konto/reset', label: 'Resetuj postać' },
    ],
  },
  {
    title: 'Konto',
    links: [
      { to: '/konto/haslo', label: 'Zmień hasło' },
      { to: '/konto/kontakt', label: 'Edytuj informacje kontaktowe' },
      { to: '/konto/polaczone', label: 'Zarządzaj kontami społecznościowymi' },
      { to: '/konto/zamrozenie', label: 'Zamrożenie konta' },
      { to: '/konto/usuniecie', label: 'Usunięcie konta' },
    ],
  },
  {
    title: 'Wygląd gry',
    links: [
      { to: '/konto/opcje', label: 'Dodatkowe opcje' },
      { to: '/konto/zakladki', label: 'Modyfikuj zakładki' },
      { to: '/konto/odnosniki', label: 'Własne odnośniki' },
    ],
  },
  {
    title: 'O grze',
    links: [
      { to: '/zmiany', label: 'Ostatnie zmiany' },
      { to: '/konto/blad', label: 'Zgłoś błąd' },
    ],
  },
]
</script>

<template>
  <GamePage title="Opcje konta">
    <p>Witaj w ustawieniach swojego konta. Co chcesz robić?</p>
    <div class="cards">
      <nav v-for="group in GROUPS" :key="group.title" class="card" :aria-label="group.title">
        <h2>{{ group.title }}</h2>
        <ul>
          <li v-for="link in group.links" :key="link.to">
            <RouterLink :to="link.to">{{ link.label }}</RouterLink>
          </li>
        </ul>
      </nav>
    </div>
  </GamePage>
</template>
