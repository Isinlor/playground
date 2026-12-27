<script setup lang="ts">
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { useVisited } from '@/lib/visited'
import { ActionButton, CheckField, GamePage, PageSection, RichText } from '@/ui'
import content from './content.json'

const chronicles = useGameQuery((api) => api.chronicles.index)
const remove = useAction((api) => api.chronicles.remove)
useVisited('chronicles')

const chosen = ref<number[]>([])
const eras = computed(() => {
  const entries = chronicles.data.value?.entries ?? []
  return [...new Set(entries.map((entry) => entry.era))].map((era) => ({
    era,
    entries: entries.filter((entry) => entry.era === era),
  }))
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Kroniki Orodlin" :query="chronicles">
    <RichText :source="content.hall" />
    <div class="actions links">
      <RouterLink class="btn quiet" to="/kroniki/propozycja">Wyślij propozycję wydarzenia</RouterLink>
      <RouterLink class="btn quiet" to="/kroniki/zdarzenia">Zdarzenia losowe</RouterLink>
      <template v-if="data.canWrite">
        <RouterLink class="btn" to="/kroniki/pisz">Pisz Kroniki</RouterLink>
        <RouterLink class="btn quiet" to="/kroniki/propozycje">Pokaż nadesłane propozycje</RouterLink>
      </template>
      <RouterLink to="/biblioteka">Powrót do holu głównego Biblioteki</RouterLink>
    </div>
    <PageSection v-for="{ era, entries } in eras" :key="era" :title="`Era ${era}`">
      <ul class="stack">
        <li v-for="entry in entries" :key="entry.id" class="card">
          <h3><RouterLink :to="`/kroniki/${entry.id}`">Dzień {{ entry.day }}: {{ entry.title }}</RouterLink></h3>
          <p>{{ entry.excerpt }}</p>
          <CheckField v-if="data.canWrite" v-model="chosen" :value="entry.id">Zaznacz „{{ entry.title }}”</CheckField>
        </li>
      </ul>
    </PageSection>
    <p v-if="!data.entries.length" class="empty">Aktualnie nie ma jeszcze żadnej Kroniki.</p>
    <ActionButton
      v-else-if="data.canWrite"
      :action="remove"
      :input="{ ids: chosen }"
      variant="danger"
      :disabled="!chosen.length"
      confirm="Na pewno usunąć zaznaczone zapisy?"
      @done="chosen = []"
    >
      Usuń zaznaczone
    </ActionButton>
  </GamePage>
</template>

<style scoped>
.links {
  margin-bottom: 1rem;
}
</style>
