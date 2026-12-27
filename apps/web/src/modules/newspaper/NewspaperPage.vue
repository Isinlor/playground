<script setup lang="ts">
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'
import content from './content.json'

const home = useGameQuery((api) => api.newspaper.home)
const { me } = useMe()
const scenery = computed(() => (me.value?.location === 'ardulith' ? content.office : content.welcome))
</script>

<template>
  <GamePage v-slot="{ data }" title="Redakcja gazety" :query="home">
    <RichText :source="scenery" />
    <ul>
      <li v-if="data.latest"><RouterLink :to="`/gazeta/numer/${data.latest}`">Czytaj najnowszy numer Głosu Orodlinu</RouterLink></li>
      <li v-else>Nie ma jeszcze opublikowanych numerów gazety.</li>
      <li><RouterLink to="/gazeta/archiwum">Archiwum Głosu Orodlinu</RouterLink></li>
      <li><RouterLink to="/gazeta/poczta">Skrzynka pocztowa</RouterLink></li>
      <li v-if="data.canEdit"><RouterLink to="/gazeta/redakcja">Redakcja Głosu Orodlinu</RouterLink></li>
    </ul>
  </GamePage>
</template>
