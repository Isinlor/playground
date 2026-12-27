<script setup lang="ts">
import { GamePage } from '@/ui'
import topics from './content/story-faq.json'
import QuestionList from './QuestionList.vue'
</script>

<template>
  <GamePage title="Fabularny FAQ"><QuestionList :topics="topics" /></GamePage>
</template>
