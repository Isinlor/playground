<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { GamePage, PageSection, RichText } from '@/ui'
import content from '../content.json'

const WINGS = [
  {
    name: 'Wasteland',
    shelves: [
      { to: '/pradawne-kroniki/wasteland/kronika', label: 'Kronika' },
      { to: '/pradawne-kroniki/wasteland/spis', label: 'Spis powszechny' },
      { to: '/pradawne-kroniki/wasteland/biblioteka', label: 'Biblioteka Wastelandu' },
      { to: '/pradawne-kroniki/wasteland/bohaterowie', label: 'Bohaterowie i budowniczy Astralnej Machiny' },
    ],
  },
  {
    name: 'Vallheru',
    shelves: [
      { to: '/pradawne-kroniki/vallheru/vallweek', label: 'Vallweek' },
      { to: '/pradawne-kroniki/vallheru/spis', label: 'Spis powszechny' },
      { to: '/pradawne-kroniki/vallheru/biblioteka', label: 'Biblioteka Vallheru' },
      { to: '/pradawne-kroniki/vallheru/bohaterowie', label: 'Bohaterowie i budowniczy Astralnej Machiny' },
    ],
  },
]
</script>

<template>
  <GamePage title="Pradawne Kroniki">
    <RichText :source="content.ancient" />
    <div class="columns">
      <PageSection v-for="wing in WINGS" :key="wing.name" :title="wing.name">
        <ul>
          <li v-for="shelf in wing.shelves" :key="shelf.to"><RouterLink :to="shelf.to">{{ shelf.label }}</RouterLink></li>
        </ul>
      </PageSection>
    </div>
  </GamePage>
</template>
