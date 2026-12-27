<script setup lang="ts">
import { ref, watch } from 'vue'
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, CheckField, type Column, DataTable, GamePage, PageNav, PlayerLink } from '@/ui'
import MailTabs from './MailTabs.vue'

type Thread = Outputs['mail']['threads']['threads'][number]

const page = ref(1)
const checked = ref<number[]>([])
const threads = useGameQuery(
  (api) => api.mail.threads,
  () => ({ page: page.value }),
)
const deleteThreads = useAction((api) => api.mail.deleteThreads, { onSuccess: () => (checked.value = []) })
const clear = useAction((api) => api.mail.clear)
watch(page, () => {
  checked.value = []
})

const COLUMNS: Column<Thread>[] = [
  { key: 'check', label: '' },
  { key: 'state', label: 'Stan' },
  { key: 'messages', label: 'Listy', numeric: true, sortable: true },
  { key: 'lastAt', label: 'Data', sortable: true },
  { key: 'partner', label: 'Rozmówca', value: (thread) => thread.partner.name, sortable: true },
  { key: 'subject', label: 'Temat', sortable: true },
]
const stateOf = (thread: Thread) =>
  thread.unread
    ? { icon: 'new.gif', label: 'Nieprzeczytane' }
    : thread.saved
      ? { icon: 'star.png', label: 'Zapisane' }
      : { icon: 'starblank.png', label: 'Przeczytane' }
const invert = (rows: readonly Thread[]) => {
  checked.value = rows.map((row) => row.id).filter((id) => !checked.value.includes(id))
}
</script>

<template>
  <GamePage v-slot="{ data }" title="Wiadomości" :query="threads">
    <MailTabs />
    <DataTable
      label="Wątki"
      :columns="COLUMNS"
      :rows="data.threads"
      :row-key="(thread) => thread.id"
      empty="Twoja skrzynka jest pusta."
    >
      <template #check="{ row }">
        <CheckField v-model="checked" :value="row.id"><span class="visually-hidden">{{ row.subject }}</span></CheckField>
      </template>
      <template #state="{ row }">
        <img :src="`/images/icons/${stateOf(row).icon}`" :alt="stateOf(row).label" :title="stateOf(row).label" />
      </template>
      <template #lastAt="{ row }">{{ formatDateTime(row.lastAt) }}</template>
      <template #partner="{ row }"><PlayerLink :player="row.partner" /></template>
      <template #subject="{ row }">
        <span v-if="row.official" class="badge">Urzędowe</span>
        <RouterLink :to="`/wiadomosci/${row.id}`">
          <strong v-if="row.unread">{{ row.subject }}</strong>
          <template v-else>{{ row.subject }}</template>
        </RouterLink>
      </template>
    </DataTable>
    <PageNav v-model="page" :pages="data.pages" />
    <div v-if="data.threads.length" class="actions">
      <button type="button" class="btn quiet small" @click="checked = data.threads.map((thread) => thread.id)">
        Zaznacz wszystko
      </button>
      <button type="button" class="btn quiet small" @click="checked = []">Odznacz wszystko</button>
      <button type="button" class="btn quiet small" @click="invert(data.threads)">Odwróć zaznaczenie</button>
      <ActionButton
        :action="deleteThreads"
        :input="{ ids: checked }"
        confirm="Ta akcja usunie wszystkie zaznaczone wątki. Czy chcesz kontynuować?"
        >Usuń zaznaczone</ActionButton
      >
      <ActionButton
        :action="clear"
        variant="danger"
        confirm="Ta akcja usunie wszystkie wiadomości oprócz zapisanych oraz nieprzeczytanych. Czy chcesz kontynuować?"
        >Wyczyść pocztę</ActionButton
      >
    </div>
  </GamePage>
</template>
