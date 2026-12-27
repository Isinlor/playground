<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { GamePage } from '@/ui'
import topics from './content/faq.json'
import QuestionList from './QuestionList.vue'
</script>

<template>
  <GamePage title="FAQ">
    <p>
      Najczęściej zadawane pytania. Nie ma tu Twojego? Zajrzyj do <RouterLink to="/pomoc">Pomocy</RouterLink>, a jeśli
      pytasz o odgrywanie postaci, do <RouterLink to="/fabularny-faq">Fabularnego FAQ</RouterLink>.
    </p>
    <QuestionList :topics="topics" />
  </GamePage>
</template>
