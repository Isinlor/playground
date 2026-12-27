<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection } from '@/ui'
import ScrollList from './ScrollList.vue'

const vallweek = useGameQuery((api) => api.chronicles.ancient.newspaper)
</script>

<template>
  <GamePage v-slot="{ data }" title="Vallweek" :query="vallweek">
    <p>Zachowane numery gazety Vallheru.</p>
    <PageSection v-for="issue in data" :key="issue.number" :title="`Numer ${issue.number}`">
      <details v-for="section in issue.sections" :key="section.name">
        <summary>{{ section.name }}</summary>
        <ScrollList collection="vallheru-newspaper" :scrolls="section.articles" :label="`${section.name}, numer ${issue.number}`" />
      </details>
    </PageSection>
    <RouterLink to="/pradawne-kroniki">Wróć do pulpitu</RouterLink>
  </GamePage>
</template>
