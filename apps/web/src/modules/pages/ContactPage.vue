<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'

const contact = useGameQuery((api) => api.pages.contact)
</script>

<template>
  <GamePage v-slot="{ data }" title="Kontakt" :query="contact">
    <p>Masz z czymś problem albo coś ważnego do przekazania? Napisz do osób, które opiekują się grą.</p>
    <p v-if="data.email">E-mail: <a :href="`mailto:${data.email}`"><strong>{{ data.email }}</strong></a></p>
    <template v-if="data.rulers.length">
      <p>Jeśli grasz, możesz też wysłać w grze wiadomość do władców:</p>
      <ul aria-label="Władcy">
        <li v-for="ruler in data.rulers" :key="ruler.id">
          <RouterLink :to="`/profil/${ruler.id}`">{{ ruler.tag }}{{ ruler.name }}{{ ruler.tagSuffix }}</RouterLink>
        </li>
      </ul>
    </template>
  </GamePage>
</template>
