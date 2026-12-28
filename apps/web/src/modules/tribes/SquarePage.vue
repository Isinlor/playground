<script setup lang="ts">
import { TRIBE_BUILDINGS } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { RichText } from '@/ui'
import { BUILDING_PATHS, buildingPicture } from './navigation'
import TribePage from './TribePage.vue'

const home = useGameQuery((api) => api.tribes.home)
</script>

<template>
  <TribePage v-slot="{ data }" title="Plac klanowy" :query="home">
    <div class="heading">
      <img v-if="data.logo" :src="data.logo" :alt="`Herb klanu ${data.name}`" />
      <div>
        <h2>{{ data.name }}</h2>
        <p class="muted">
          {{ data.isLeader ? 'Jesteś przywódcą tego klanu.' : data.rank ? `Twoja ranga: ${data.rank}.` : 'Nie masz jeszcze rangi.' }}
        </p>
        <RouterLink :to="`/klany/${data.id}`">Profil zewnętrzny</RouterLink>
      </div>
    </div>
    <RichText v-if="data.privateMessage" class="card" :source="data.privateMessage" />
    <ul class="cards" aria-label="Budynki klanu">
      <li v-for="{ type, level } in data.buildings" :key="type" class="card">
        <h3>
          <RouterLink v-if="BUILDING_PATHS[type]" :to="BUILDING_PATHS[type]!">{{ TRIBE_BUILDINGS[type].label }}</RouterLink>
          <template v-else>{{ TRIBE_BUILDINGS[type].label }}</template>{{ ' ' }}
          <span v-if="TRIBE_BUILDINGS[type].max > 1" class="badge">poziom {{ level }}</span>
        </h3>
        <img v-if="buildingPicture(type)" class="picture" :src="buildingPicture(type)!" alt="" loading="lazy" />
        <p>{{ TRIBE_BUILDINGS[type].description }}</p>
      </li>
    </ul>
  </TribePage>
</template>

<style scoped>
.heading {
  display: flex;
  flex-wrap: wrap;
  gap: 1rem;
  margin-bottom: 1rem;
}
.picture {
  display: block;
  height: 9rem;
  max-width: 100%;
  margin-block: 0.5rem;
  border-radius: 0.25rem;
}
</style>
