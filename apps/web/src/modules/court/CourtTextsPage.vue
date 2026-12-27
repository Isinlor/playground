<script setup lang="ts">
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { formatDate } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, BBCodeField, GamePage, PageSection, TabBar, TextField } from '@/ui'
import { SHELVES, type Shelf, shelfTabs } from './shelves'

const props = defineProps<{ shelf: Shelf }>()
const section = computed(() => SHELVES[props.shelf])
const texts = useGameQuery(
  (api) => api.court.texts,
  () => ({ kind: section.value.kind }),
)
const add = useAction((api) => api.court.add)
const fresh = ref({ title: '', body: '' })
</script>

<template>
  <GamePage v-slot="{ data }" :title="section.title" :query="texts">
    <TabBar label="Sąd" :tabs="shelfTabs" />
    <ul v-if="data.texts.length" :aria-label="section.title">
      <li v-for="text in data.texts" :key="text.id">
        <RouterLink :to="`/sad/${text.id}`">{{ text.title }}</RouterLink>
        <span class="muted"> ({{ formatDate(text.updatedAt) }})</span>
      </li>
    </ul>
    <p v-else class="empty">{{ section.empty }}</p>
    <PageSection v-if="data.canJudge" title="Dodaj tekst">
      <ActionForm :action="add" :input="{ ...fresh, kind: section.kind }" submit="Dodaj tekst">
        <TextField v-model="fresh.title" name="title" label="Tytuł" :maxlength="200" />
        <BBCodeField v-model="fresh.body" name="body" label="Treść" :rows="14" :maxlength="100000" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>
