<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { GamePage, PageSection } from '@/ui'
import content from './content.json'
</script>

<template>
  <GamePage title="Regulamin Biblioteki">
    <PageSection title="Zasady dodawania tekstów">
      <ol><li v-for="rule in content.textRules" :key="rule">{{ rule }}</li></ol>
    </PageSection>
    <PageSection title="Zasady komentowania tekstów">
      <ol><li v-for="rule in content.commentRules" :key="rule">{{ rule }}</li></ol>
    </PageSection>
    <RouterLink to="/biblioteka">Wróć do biblioteki</RouterLink>
  </GamePage>
</template>
