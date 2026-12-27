<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useAction } from '@/lib/query'
import { GamePage } from '@/ui'
import ArticleForm from './ArticleForm.vue'

const send = useAction((api) => api.newspaper.send)
</script>

<template>
  <GamePage title="Skrzynka pocztowa">
    <p>W skrzynce pocztowej możesz przesyłać redaktorom swoje artykuły oraz ogłoszenia do gazety.</p>
    <ArticleForm :action="send" submit="Wyślij" />
    <RouterLink to="/gazeta">Wróć do redakcji</RouterLink>
  </GamePage>
</template>
