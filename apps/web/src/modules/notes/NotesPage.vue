<script setup lang="ts">
import { ref } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, BBCodeField, GamePage, PageNav, PageSection, RichText } from '@/ui'

const page = ref(1)
const notes = useGameQuery(
  (api) => api.notes.list,
  () => ({ page: page.value }),
)
const add = useAction((api) => api.notes.add)
const edit = useAction((api) => api.notes.edit)
const remove = useAction((api) => api.notes.remove)

const fresh = ref('')
const editing = ref<{ id: number; body: string } | null>(null)
</script>

<template>
  <GamePage v-slot="{ data }" title="Notatnik" :query="notes">
    <p>Tutaj możesz zapisywać sobie różne przydatne informacje.</p>
    <ul v-if="data.notes.length" class="stack" aria-label="Notatki">
      <li v-for="note in data.notes" :key="note.id" class="card">
        <ActionForm v-if="editing?.id === note.id" :action="edit" :input="editing" submit="Zapisz" @done="editing = null">
          <BBCodeField v-model="editing.body" name="body" label="Treść notatki" :maxlength="10000" />
          <template #extra>
            <button type="button" class="btn quiet" @click="editing = null">Anuluj</button>
          </template>
        </ActionForm>
        <template v-else>
          <RichText :source="note.body" />
          <div class="actions">
            <time class="muted" :datetime="`${note.updatedAt}`">{{ formatDateTime(note.updatedAt) }}</time>
            <button type="button" class="btn quiet small" @click="editing = { id: note.id, body: note.body }">Edytuj wpis</button>
            <ActionButton :action="remove" :input="{ id: note.id }" variant="danger small" confirm="Na pewno chcesz skasować tę notatkę?">
              Skasuj wpis
            </ActionButton>
          </div>
        </template>
      </li>
    </ul>
    <p v-else class="empty">Notatnik jest jeszcze pusty.</p>
    <PageNav v-model="page" :pages="data.pages" />
    <PageSection title="Dodaj wpis">
      <ActionForm :action="add" :input="{ body: fresh }" submit="Dodaj wpis" @done="((fresh = ''), (page = 1))">
        <BBCodeField v-model="fresh" name="body" label="Notatka" :maxlength="10000" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>
