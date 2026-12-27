<script setup lang="ts">
import { formatNumber, plural } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection, RichText, TabBar } from '@/ui'
import AuthorName from './AuthorName.vue'
import content from './content.json'
import { KIND_LABELS, shelfPath, shelfTabs } from './kinds'

const library = useGameQuery((api) => api.library.home)
const texts = (count: number) => `${formatNumber(count)} ${plural(count, 'tekst', 'teksty', 'tekstów')}`
</script>

<template>
  <GamePage v-slot="{ data }" title="Biblioteka" :query="library">
    <TabBar label="Biblioteka" :tabs="shelfTabs" />
    <RichText :source="content.hall" />
    <PageSection title="Zbiory">
      <ul class="cards">
        <li v-for="shelf in data.counts" :key="shelf.kind" class="card">
          <h3><RouterLink :to="shelfPath(shelf.kind)">{{ KIND_LABELS[shelf.kind] }}</RouterLink></h3>
          <p>{{ texts(shelf.count) }}</p>
        </li>
      </ul>
      <p>
        Na dołączenie do zbiorów {{ plural(data.waiting, 'oczekuje', 'oczekują', 'oczekuje') }} {{ texts(data.waiting) }}.
        Wszelkie prawa autorskie należą do autorów tekstów.
      </p>
      <div class="actions">
        <RouterLink class="btn" to="/biblioteka/dodaj">Dodaj tekst</RouterLink>
        <RouterLink v-if="data.canManage" class="btn quiet" to="/biblioteka/poczekalnia">Panel Bibliotekarza</RouterLink>
        <RouterLink to="/biblioteka/regulamin">Regulamin Biblioteki</RouterLink>
        <RouterLink to="/kroniki">Kroniki Orodlin</RouterLink>
        <RouterLink to="/encyklopedia">Encyklopedia Orodlin</RouterLink>
      </div>
    </PageSection>
    <PageSection title="Ostatnio dodane teksty">
      <ul v-if="data.lastAdded.length">
        <li v-for="text in data.lastAdded" :key="text.id">
          <RouterLink :to="`/biblioteka/tekst/${text.id}`">{{ text.title }}</RouterLink>,
          <AuthorName :id="text.authorId" :name="text.authorName" />
          <span class="muted"> · {{ KIND_LABELS[text.kind] }}</span>
        </li>
      </ul>
      <p v-else class="empty">Półki czekają na pierwszy tekst.</p>
    </PageSection>
  </GamePage>
</template>
