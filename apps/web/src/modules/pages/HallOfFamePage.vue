<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection } from '@/ui'
import content from './content/places.json'

const hall = useGameQuery((api) => api.pages.hallOfFame)
</script>

<template>
  <GamePage v-slot="{ data }" title="Hala Chwały" :query="hall">
    <p>{{ content.hall }}</p>
    <PageSection title="Galeria Bohaterów">
      <ul v-if="data.heroes.length" class="cards">
        <li v-for="hero in data.heroes" :key="hero.id" class="card">
          <h3>{{ hero.name }}</h3>
          <p>Zasłynął jako: {{ hero.fame }}</p>
          <p>Czynu dokonał w {{ hero.era }}. erze.</p>
          <p class="muted">
            ID w dawnych czasach: {{ hero.formerId }}, obecnie:
            <RouterLink v-if="hero.playerId" :to="`/gracz/${hero.playerId}`">{{ hero.playerId }}</RouterLink>
            <template v-else>odszedł</template>
          </p>
        </li>
      </ul>
      <p v-else class="empty">Nie ma jeszcze bohaterów na tym świecie!</p>
      <p>Pamiętaj, iż pewnego dnia i Twój pomnik może znaleźć się w tym gmachu. A więc, przyszli bohaterowie, do dzieła!</p>
    </PageSection>
    <PageSection title="Galeria Klanów">
      <p>{{ content.hallOfTribes }}</p>
      <ul v-if="data.tribes.length" class="cards">
        <li v-for="tribe in data.tribes" :key="tribe.id" class="card">
          <h3>{{ tribe.name }}</h3>
          <p>Czynu tego dokonali w {{ tribe.era }}. erze.</p>
          <p class="muted">Liczba członków w dawnych czasach: {{ formatNumber(tribe.members) }}</p>
        </li>
      </ul>
      <p v-else class="empty">Jeszcze żaden klan nie wybudował Astralnej Machiny w krainie Orodlin!</p>
    </PageSection>
  </GamePage>
</template>
