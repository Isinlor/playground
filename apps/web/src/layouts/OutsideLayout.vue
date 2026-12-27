<script setup lang="ts">
import { RouterLink, useRoute } from 'vue-router'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { GamePanel } from '@/ui'
import FlashMessage from './FlashMessage.vue'
import MastHead from './MastHead.vue'
import SiteFooter from './SiteFooter.vue'

const route = useRoute()
const { me } = useMe()
const world = useGameQuery((api) => api.shell.world)
const LINKS = [
  { to: '/', label: 'O grze' },
  { to: '/aktualnosci', label: 'Wieści' },
  { to: '/regulamin', label: 'Zasady' },
  { to: '/spolecznosc', label: 'Społeczność' },
  { to: '/kontakt', label: 'Kontakt' },
]
</script>

<template>
  <div class="shell">
    <MastHead />
    <nav aria-label="Menu główne">
      <ul class="nav">
        <li v-for="link in LINKS" :key="link.to">
          <RouterLink :to="link.to" :aria-current="route.path === link.to ? 'page' : undefined">{{ link.label }}</RouterLink>
        </li>
        <li v-if="me"><RouterLink to="/miasto">Do gry</RouterLink></li>
        <template v-else>
          <li><RouterLink to="/logowanie">Logowanie</RouterLink></li>
          <li><RouterLink to="/rejestracja">Rejestracja</RouterLink></li>
        </template>
      </ul>
    </nav>
    <div class="outside">
      <main>
        <FlashMessage />
        <slot />
      </main>
      <aside class="side" aria-label="Kraina">
        <GamePanel title="Kraina">
          <ul v-if="world.data.value">
            <li>Mieszkańców: <strong>{{ world.data.value.playerCount }}</strong></li>
            <li>Kont od początku: <strong>{{ world.data.value.playersEver }}</strong></li>
            <li>Teraz w grze: <strong>{{ world.data.value.onlineCount }}</strong></li>
            <li>Rekord: <strong>{{ world.data.value.onlineRecord }}</strong></li>
            <li v-if="world.data.value.newest">Najnowszy: <strong>{{ world.data.value.newest.name }}</strong></li>
          </ul>
        </GamePanel>
      </aside>
    </div>
    <SiteFooter />
  </div>
</template>
