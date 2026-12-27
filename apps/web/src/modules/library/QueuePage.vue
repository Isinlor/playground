<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { formatDate } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import { DataTable, GamePage } from '@/ui'
import AuthorName from './AuthorName.vue'
import { KIND_LABELS } from './kinds'

const waiting = useGameQuery((api) => api.library.waiting)
</script>

<template>
  <GamePage v-slot="{ data }" title="Panel Bibliotekarza" :query="waiting">
    <p>Oto teksty, które czekają na przyjęcie do biblioteki. Otwórz tekst, aby go poprawić, zaakceptować albo odrzucić.</p>
    <DataTable
      label="Oczekujące teksty"
      :columns="[
        { key: 'title', label: 'Tytuł' },
        { key: 'authorName', label: 'Autor' },
        { key: 'kind', label: 'Typ', value: (row) => KIND_LABELS[row.kind] },
        { key: 'createdAt', label: 'Nadesłano', value: (row) => formatDate(row.createdAt) },
      ]"
      :rows="data"
      :row-key="(row) => row.id"
      empty="Żaden tekst nie czeka na decyzję."
    >
      <template #title="{ row }"><RouterLink :to="`/biblioteka/tekst/${row.id}`">{{ row.title }}</RouterLink></template>
      <template #authorName="{ row }"><AuthorName :id="row.authorId" :name="row.authorName" /></template>
    </DataTable>
    <RouterLink to="/biblioteka">Wróć do biblioteki</RouterLink>
  </GamePage>
</template>
