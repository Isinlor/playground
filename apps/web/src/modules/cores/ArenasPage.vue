<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { GamePage } from '@/ui'
import CoreTabs from './CoreTabs.vue'
import content from './content.json'
import { ARENAS } from './labels'
</script>

<template>
  <GamePage title="Arena Chowańców">
    <CoreTabs />
    <p>{{ content.arenas }}</p>
    <ul class="cards">
      <li v-for="arena in ARENAS" :key="arena.slug" class="card">
        <h2><RouterLink :to="`/chowance/arena/${arena.slug}`">{{ arena.label }}</RouterLink></h2>
        <p>Walczą na niej chowańce {{ arena.kind }}.</p>
      </li>
    </ul>
  </GamePage>
</template>
