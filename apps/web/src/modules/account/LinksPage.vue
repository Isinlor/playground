<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionButton, ActionForm, DataTable, PageSection, TextField } from '@/ui'
import SettingsPage from './SettingsPage.vue'

type Link = { label: string; url: string }
const save = useAction((api) => api.account.saveLink, { onSuccess: () => edit(null) })
const move = useAction((api) => api.account.moveLink)
const remove = useAction((api) => api.account.removeLink, { onSuccess: () => edit(null) })

const editedUrl = ref<string | null>(null)
const url = ref('')
const label = ref('')
function edit(link: Link | null) {
  editedUrl.value = link?.url ?? null
  url.value = link?.url ?? ''
  label.value = link?.label ?? ''
}
const columns = [
  { key: 'url', label: 'Adres' },
  { key: 'label', label: 'Nazwa' },
  { key: 'actions', label: 'Działanie', value: () => null },
]
</script>

<template>
  <SettingsPage v-slot="{ data }" title="Własne odnośniki">
    <p>
      Poniżej możesz dodać bądź edytować dodatkowe odnośniki, jakie mają pojawiać się w menu. Podaj albo samą ścieżkę w
      grze (np. „/miasto”), albo cały adres (np. „https://example.com”).
    </p>
    <DataTable
      label="Twoje odnośniki"
      :columns="columns"
      :rows="data.preferences.links"
      :row-key="(row) => row.url"
      empty="Nie masz jeszcze własnych odnośników."
    >
      <template #actions="{ row }">
        <div class="actions">
          <button type="button" class="btn quiet small" @click="edit(row)">Edytuj</button>
          <ActionButton :action="move" :input="{ url: row.url, by: -1 }" variant="quiet small">Wyżej</ActionButton>
          <ActionButton :action="move" :input="{ url: row.url, by: 1 }" variant="quiet small">Niżej</ActionButton>
          <ActionButton :action="remove" :input="{ url: row.url }" variant="danger small">Skasuj</ActionButton>
        </div>
      </template>
    </DataTable>
    <PageSection :title="editedUrl === null ? 'Nowy odnośnik' : 'Edycja odnośnika'">
      <ActionForm
        :action="save"
        :input="{ previousUrl: editedUrl, url, label }"
        :submit="editedUrl === null ? 'Dodaj odnośnik' : 'Zapisz odnośnik'"
      >
        <TextField v-model="url" name="url" label="Adres" :maxlength="200" autocomplete="off" />
        <TextField v-model="label" name="label" label="Nazwa" :maxlength="30" autocomplete="off" />
        <template v-if="editedUrl !== null" #extra>
          <button type="button" class="btn quiet" @click="edit(null)">Anuluj</button>
        </template>
      </ActionForm>
    </PageSection>
  </SettingsPage>
</template>
