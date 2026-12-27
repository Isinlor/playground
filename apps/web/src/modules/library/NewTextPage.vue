<script setup lang="ts">
import { computed, ref } from 'vue'
import { RouterLink, useRoute } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, BBCodeField, GamePage, SelectField, TextField } from '@/ui'
import { kindOptions, type TextKind } from './kinds'

const NONE = 0
const NEW = -1
const route = useRoute()
const mySeries = useGameQuery((api) => api.library.mySeries)
const add = useAction((api) => api.library.add)

const kind = ref<TextKind | null>(null)
const title = ref('')
const body = ref('')
const series = ref<number | null>(Number(route.query.seria) || NONE)
const newSeries = ref('')
const seriesOptions = computed(() => [
  { value: NONE, label: 'brak' },
  { value: NEW, label: 'nowa seria' },
  ...(mySeries.data.value ?? []).map(({ id, title }) => ({ value: id, label: title })),
])
const input = computed(() => ({
  kind: kind.value,
  title: title.value,
  body: body.value,
  seriesId: series.value && series.value > 0 ? series.value : null,
  newSeries: series.value === NEW ? newSeries.value : '',
}))
</script>

<template>
  <GamePage title="Dodaj tekst" :query="mySeries">
    <p>
      Zanim wyślesz tekst, przeczytaj <RouterLink to="/biblioteka/regulamin">Regulamin Biblioteki</RouterLink>. O przyjęciu
      utworu do zbiorów decyduje bibliotekarz.
    </p>
    <ActionForm :action="add" :input="input" submit="Dodaj">
      <SelectField v-model="kind" name="kind" label="Typ" :options="kindOptions" placeholder="Wybierz typ" />
      <SelectField v-model="series" name="seriesId" label="Seria" :options="seriesOptions" />
      <TextField v-if="series === NEW" v-model="newSeries" name="newSeries" label="Nazwa nowej serii" :maxlength="150" />
      <TextField v-model="title" name="title" label="Tytuł" :maxlength="150" />
      <BBCodeField v-model="body" name="body" label="Treść" :rows="16" :maxlength="500000" />
    </ActionForm>
  </GamePage>
</template>
