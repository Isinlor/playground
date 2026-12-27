<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { GamePage, PageSection } from '@/ui'
import topics from './content/help.json'

const collator = new Intl.Collator('pl')
const sorted = [...topics, { slug: 'bbcode', title: 'Znaczniki BBCode' }].sort((a, b) =>
  collator.compare(a.title, b.title),
)
</script>

<template>
  <GamePage title="Pomoc">
    <p>
      Czego chcesz się dowiedzieć? Na częste pytania odpowiada <RouterLink to="/faq">FAQ</RouterLink>, a na te o odgrywaniu
      postaci <RouterLink to="/fabularny-faq">Fabularny FAQ</RouterLink>.
    </p>
    <PageSection title="Tematy pomocy">
      <ul class="topics">
        <li v-for="topic in sorted" :key="topic.slug"><RouterLink :to="`/pomoc/${topic.slug}`">{{ topic.title }}</RouterLink></li>
      </ul>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.topics {
  columns: 13rem;
}
</style>
