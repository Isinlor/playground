<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { GamePage } from '@/ui'

const PLACES = [
  { to: '/tawerna', name: 'Tawerna', text: 'Rozmowy na żywo przy kuflu, na serio i w roli swojej postaci.' },
  { to: '/biblioteka', name: 'Biblioteka', text: 'Opowiadania, wiersze i warsztaty literackie mieszkańców.' },
  {
    to: '/gazeta',
    name: 'Głos Orodlinu',
    text: 'Gazeta, którą tworzą ochotnicy, a artykuły przysyła każdy, kto chce.',
  },
  {
    to: '/plotki',
    name: 'Plotki',
    text: 'O czym szepcze się na rynku. Własną plotkę też możesz puścić w obieg.',
  },
  { to: '/ankiety', name: 'Hala Zgromadzeń', text: 'Tu mieszkańcy głosują, w którą stronę ma pójść gra.' },
  { to: '/kroniki', name: 'Kroniki', text: 'Zapis ważnych wydarzeń, do którego każdy może coś dorzucić.' },
]
</script>

<template>
  <GamePage title="Społeczność">
    <p>Orodlin to przede wszystkim ludzie. Gdy skończy Ci się energia, zapraszamy tutaj:</p>
    <ul class="cards">
      <li v-for="place in PLACES" :key="place.to" class="card">
        <h2><RouterLink :to="place.to">{{ place.name }}</RouterLink></h2>
        <p>{{ place.text }}</p>
      </li>
    </ul>
    <p>
      Wieści możesz śledzić także poza grą przez <a href="/rss.xml">kanał RSS</a>. Masz pomysł na kolejną pozycję?
      <RouterLink to="/kontakt">Napisz do nas</RouterLink>.
    </p>
  </GamePage>
</template>
