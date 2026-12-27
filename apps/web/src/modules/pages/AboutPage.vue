<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { GamePage, PageSection, RichText } from '@/ui'
import about from './content/about.json'
</script>

<template>
  <GamePage title="Informacje o grze">
    <PageSection v-for="chapter in about.about" :key="chapter.title" :title="chapter.title">
      <template v-for="(block, index) in chapter.body" :key="index">
        <p v-if="typeof block === 'string'"><RichText :source="block" inline /></p>
        <ul v-else>
          <li v-for="point in block" :key="point"><RichText :source="point" inline /></li>
        </ul>
      </template>
    </PageSection>
    <PageSection title="Zajrzyj też tutaj">
      <ul>
        <li><RouterLink to="/zrzuty">Zrzuty ekranu</RouterLink></li>
        <li><RouterLink to="/faq">Najczęściej zadawane pytania</RouterLink></li>
        <li><RouterLink to="/fabularny-faq">Fabularny FAQ</RouterLink></li>
        <li><RouterLink to="/ranking">Ranking graczy</RouterLink></li>
        <li><RouterLink to="/encyklopedia">Encyklopedia Orodlin</RouterLink></li>
      </ul>
    </PageSection>
  </GamePage>
</template>
