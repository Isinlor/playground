<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink, useRouter } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, BBCodeField, CheckField, DataTable, PageSection, PlayerLink, TextField } from '@/ui'
import TribePage from './TribePage.vue'

const router = useRouter()
const word = ref('')
const search = ref('')
const forum = useGameQuery(
  (api) => api.tribes.forum.topics,
  () => ({ search: search.value }),
)
const title = ref('')
const body = ref('')
const sticky = ref(false)
const add = useAction((api) => api.tribes.forum.add, {
  onSuccess: ({ topicId }) => void router.push(`/moj-klan/forum/${topicId}`),
})
</script>

<template>
  <TribePage v-slot="{ data }" title="Forum klanu" :query="forum">
    <form class="form inline" role="search" @submit.prevent="search = word.trim()">
      <TextField v-model="word" label="Szukane słowo" type="search" :maxlength="100" />
      <button type="submit" class="btn quiet">Szukaj</button>
    </form>
    <p v-if="search && data.topics.length">
      Oto lista tematów, w których znajduje się szukane słowo: <strong>{{ search }}</strong>
    </p>
    <DataTable
      label="Tematy"
      :columns="[
        { key: 'title', label: 'Temat', sortable: true },
        { key: 'author', label: 'Autor', value: (topic) => topic.author.name, sortable: true },
        { key: 'replies', label: 'Odpowiedzi', numeric: true, sortable: true },
      ]"
      :rows="data.topics"
      :row-key="(topic) => topic.id"
      :empty="search ? 'Nie ma takiego słowa na tym forum!' : 'Nikt jeszcze nie założył żadnego tematu.'"
    >
      <template #title="{ row }">
        <component :is="row.sticky ? 'strong' : 'span'">
          <RouterLink :to="`/moj-klan/forum/${row.id}`">{{ row.title }}</RouterLink>
        </component>
        <span v-if="row.sticky" class="muted"> (przyklejony)</span>
        <span v-if="row.isNew" class="badge">nowe</span>
      </template>
      <template #author="{ row }"><PlayerLink :player="row.author" /></template>
    </DataTable>
    <PageSection title="Dodaj temat">
      <ActionForm :action="add" :input="{ title, body, sticky }" submit="Dodaj temat">
        <TextField v-model="title" name="title" label="Temat" :maxlength="100" />
        <BBCodeField v-model="body" name="body" label="Treść" :maxlength="20000" />
        <CheckField v-if="data.canManage" v-model="sticky" label="Przyklejony" />
      </ActionForm>
    </PageSection>
  </TribePage>
</template>
