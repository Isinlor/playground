<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  ActionForm,
  BBCodeField,
  DataTable,
  GamePage,
  PageSection,
  SelectField,
  TextField,
} from '@/ui'

type Section = Outputs['account']['sections'][number]
const { me } = useMe()
const sections = useGameQuery((api) => api.account.sections)
const save = useAction((api) => api.account.saveSection, { onSuccess: () => edit(null) })
const remove = useAction((api) => api.account.removeSection, { onSuccess: () => edit(null) })
const swap = useAction((api) => api.account.swapSections)

const id = ref<number | null>(null)
const title = ref('')
const content = ref('')
function edit(section: Section | null) {
  id.value = section?.id ?? null
  title.value = section?.title ?? ''
  content.value = section?.content ?? ''
}
const first = ref<number | null>(null)
const second = ref<number | null>(null)
const options = (list: Section[]) => list.map((section) => ({ value: section.id, label: section.title }))
const columns = [
  { key: 'title', label: 'Zakładka' },
  { key: 'actions', label: 'Akcja', value: () => null },
]
</script>

<template>
  <GamePage title="Edytuj profil" :query="sections">
    <template #head><RouterLink to="/konto">Wróć do opcji konta</RouterLink></template>
    <template #default="{ data }">
      <p>
        Dodaj, usuń lub modyfikuj zakładkę profilu.
        <RouterLink v-if="me" :to="`/gracz/${me.id}`">Zobacz swój profil</RouterLink>
      </p>
      <DataTable
        label="Zakładki profilu"
        :columns="columns"
        :rows="data"
        :row-key="(row) => row.id"
        empty="Twój profil jest jeszcze pusty."
      >
        <template #actions="{ row }">
          <div class="actions">
            <button type="button" class="btn quiet small" @click="edit(row)">Edytuj</button>
            <ActionButton
              :action="remove"
              :input="{ id: row.id }"
              variant="danger small"
              :confirm="`Usunąć zakładkę „${row.title}”?`"
            >
              Usuń
            </ActionButton>
          </div>
        </template>
      </DataTable>
      <PageSection :title="id === null ? 'Nowa zakładka' : 'Edycja zakładki'">
        <ActionForm :action="save" :input="{ id, title, content }" :submit="id === null ? 'Dodaj zakładkę' : 'Zapisz'">
          <TextField v-model="title" name="title" label="Nazwa zakładki" :maxlength="40" autocomplete="off" />
          <BBCodeField v-model="content" name="content" label="Treść" :rows="14" :maxlength="20000" />
          <template v-if="id !== null" #extra>
            <button type="button" class="btn quiet" @click="edit(null)">Anuluj</button>
          </template>
        </ActionForm>
      </PageSection>
      <PageSection v-if="data.length > 1" title="Zamień miejscami">
        <ActionForm :action="swap" :input="{ first, second }" submit="Zamień" inline>
          <SelectField v-model="first" name="first" label="Pierwsza zakładka" placeholder="(wybierz)" :options="options(data)" />
          <SelectField v-model="second" name="second" label="Druga zakładka" placeholder="(wybierz)" :options="options(data)" />
        </ActionForm>
      </PageSection>
    </template>
  </GamePage>
</template>
