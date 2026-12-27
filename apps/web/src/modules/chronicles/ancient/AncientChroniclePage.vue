<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import ScrollList from './ScrollList.vue'

const chronicle = useGameQuery((api) => api.chronicles.ancient.chronicle)
</script>

<template>
  <GamePage v-slot="{ data }" title="Kronika Wastelandu" :query="chronicle">
    <ScrollList collection="wasteland-chronicle" :scrolls="data" label="Rozdziały kroniki" />
    <RouterLink to="/pradawne-kroniki">Wróć do pulpitu</RouterLink>
  </GamePage>
</template>
