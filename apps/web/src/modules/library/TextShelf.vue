<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { ref, watch } from 'vue'
import { RouterLink } from 'vue-router'
import { formatDate } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { DataTable, PageNav, SelectField } from '@/ui'
import AuthorName from './AuthorName.vue'
import { KIND_LABELS, type TextKind } from './kinds'

/** Lista tekstów jednego typu, autora albo serii, z sortowaniem i filtrem. */
const props = defineProps<{ kind?: TextKind; authorId?: number; seriesId?: number }>()

const SORTS = [
  { value: 'newest', label: 'Od najnowszych' },
  { value: 'oldest', label: 'Od najstarszych' },
  { value: 'titleUp', label: 'Tytuły rosnąco' },
  { value: 'titleDown', label: 'Tytuły malejąco' },
  { value: 'popular', label: 'Najpopularniejsze' },
] as const
const FILTERS = [
  { value: 'all', label: 'Wszystkie' },
  { value: 'unread', label: 'Nieprzeczytane' },
  { value: 'read', label: 'Przeczytane' },
] as const
const sort = ref<(typeof SORTS)[number]['value'] | null>(props.seriesId ? 'oldest' : 'newest')
const filter = ref<(typeof FILTERS)[number]['value'] | null>('all')
const page = ref(1)
watch([sort, filter], () => {
  page.value = 1
})

const shelf = useGameQuery(
  (api) => api.library.texts,
  () => ({
    kind: props.kind ?? null,
    authorId: props.authorId ?? null,
    seriesId: props.seriesId ?? null,
    sort: sort.value!,
    filter: filter.value!,
    page: page.value,
  }),
)
type Text = Outputs['library']['texts']['texts'][number]
const columns = [
  { key: 'title', label: 'Tytuł' },
  ...(props.authorId ? [] : [{ key: 'authorName', label: 'Autor' }]),
  ...(props.kind ? [] : [{ key: 'kind', label: 'Typ', value: (row: Text) => KIND_LABELS[row.kind] }]),
  ...(props.seriesId ? [] : [{ key: 'series', label: 'Seria' }]),
  { key: 'score', label: 'Ocena', numeric: true },
  { key: 'views', label: 'Czytań', numeric: true },
  { key: 'comments', label: 'Komentarze', numeric: true },
  { key: 'acceptedAt', label: 'Dodano', value: (row: Text) => formatDate(row.acceptedAt!) },
]
</script>

<template>
  <div class="form inline">
    <SelectField v-model="sort" label="Kolejność" :options="SORTS" />
    <SelectField v-model="filter" label="Pokaż" :options="FILTERS" />
  </div>
  <template v-if="shelf.data.value">
    <DataTable label="Teksty" :columns="columns" :rows="shelf.data.value.texts" :row-key="(row) => row.id" empty="Nie ma tu takich tekstów.">
      <template #title="{ row }">
        <RouterLink :to="`/biblioteka/tekst/${row.id}`">{{ row.title }}</RouterLink>
        <span v-if="!row.read" class="badge">nowy</span>
      </template>
      <template #authorName="{ row }"><AuthorName :id="row.authorId" :name="row.authorName" /></template>
      <template #series="{ row }">
        <RouterLink v-if="row.seriesId" :to="`/biblioteka/seria/${row.seriesId}`">{{ row.series }}</RouterLink>
      </template>
      <template #score="{ row }">{{ row.score === null ? 'brak' : formatDecimal(row.score) }}</template>
    </DataTable>
    <PageNav v-model="page" :pages="shelf.data.value.pages" />
  </template>
</template>
