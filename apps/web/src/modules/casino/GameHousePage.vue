<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'
import content from './content.json'

// Zapytanie sprawdza też, czy gracz może tu wejść.
const slots = useGameQuery((api) => api.casino.slots.overview)
</script>

<template>
  <GamePage title="Rozbrykane Fircyki" :query="slots">
    <RichText :source="content.gameHouse" />
    <ul class="cards">
      <li class="card">
        <h2><RouterLink to="/gry/loteria">Loteria</RouterLink></h2>
        <p>Kup los i czekaj na cotygodniowe losowanie Wielkiej Loterii.</p>
      </li>
      <li class="card">
        <h2><RouterLink to="/gry/jednocyca-ladacznica">Jednocyca Ladacznica</RouterLink></h2>
        <p>Zakręć korbą i traf trzy takie same symbole.</p>
      </li>
    </ul>
  </GamePage>
</template>
