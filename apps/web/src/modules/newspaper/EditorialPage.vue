<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage, PageSection, PlayerLink } from '@/ui'
import { bySection, SECTION_LABELS } from './sections'

const draft = useGameQuery((api) => api.newspaper.draft)
const remove = useAction((api) => api.newspaper.remove)
const release = useAction((api) => api.newspaper.release)
</script>

<template>
  <GamePage v-slot="{ data }" title="Redakcja Głosu Orodlinu" :query="draft">
    <p>
      Tutaj powstaje najbliższy numer gazety. Możesz poprawiać i wyrzucać artykuły nadesłane przez mieszkańców, a także
      dodawać własne.
    </p>
    <PageSection v-for="group in bySection(data)" :key="group.section" :title="SECTION_LABELS[group.section]">
      <ul class="stack">
        <li v-for="article in group.articles" :key="article.id" class="card actions">
          <RouterLink :to="`/gazeta/artykul/${article.id}`">{{ article.title }}</RouterLink>
          <PlayerLink :player="article.author" />
          <RouterLink class="btn quiet small" :to="`/gazeta/artykul/${article.id}/edycja`">Popraw</RouterLink>
          <ActionButton :action="remove" :input="{ id: article.id }" variant="danger small" confirm="Na pewno wyrzucić ten artykuł?">
            Wyrzuć
          </ActionButton>
        </li>
      </ul>
    </PageSection>
    <p v-if="!data.length" class="empty">Nikt nie nadesłał jeszcze niczego do nowego numeru.</p>
    <div class="actions">
      <RouterLink class="btn quiet" to="/gazeta/poczta">Dodaj artykuł</RouterLink>
      <ActionButton :action="release" :disabled="!data.length" confirm="Na pewno opublikować ten numer? Po publikacji artykułów nie da się już zmienić.">
        Publikuj najnowszy numer
      </ActionButton>
      <RouterLink to="/gazeta">Wróć</RouterLink>
    </div>
  </GamePage>
</template>
