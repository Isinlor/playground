<script setup lang="ts">
import { GamePage } from '@/ui'

const SCREENS = [
  'Widok na wszystkie bogactwa gracza',
  'Encyklopedia minerałów, ziół, metali i drewna',
  'Strażnica, którą walczy się z innymi graczami',
  'Targowisko z minerałami',
  'Mapa Królestwa Orodlin',
]
</script>

<template>
  <GamePage title="Zrzuty ekranu">
    <p>Tak Orodlin wyglądał w swoich pierwszych erach. Kliknij obrazek, aby go powiększyć.</p>
    <ul class="cards">
      <li v-for="(caption, index) in SCREENS" :key="caption" class="card">
        <figure>
          <a :href="`/images/screens/${index + 1}.png`" target="_blank">
            <img :src="`/images/screens/thumbs/${index + 1}_small.png`" :alt="caption" loading="lazy" />
          </a>
          <figcaption>{{ caption }}</figcaption>
        </figure>
      </li>
    </ul>
  </GamePage>
</template>
