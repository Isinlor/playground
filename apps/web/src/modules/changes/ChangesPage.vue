<script setup lang="ts">
import { ref } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import { useVisited } from '@/lib/visited'
import {
  ActionButton,
  ActionForm,
  BBCodeField,
  GamePage,
  PageSection,
  PlayerLink,
  RichText,
  TextField,
} from '@/ui'

const list = useGameQuery((api) => api.changes.list)
const add = useAction((api) => api.changes.add)
const edit = useAction((api) => api.changes.edit)
const remove = useAction((api) => api.changes.remove)
useVisited('changes')

const fresh = ref({ place: '', body: '' })
const editing = ref<{ id: number; place: string; body: string } | null>(null)
</script>

<template>
  <GamePage v-slot="{ data }" title="Ostatnie zmiany" :query="list">
    <p>
      Poniżej znajdziesz ostatnie 15 zmian w grze. Spis nie obejmuje samej mechaniki: trafiają tu tylko zmiany widoczne
      i przydatne dla graczy, na przykład nowe możliwości, grafiki albo teksty.
    </p>
    <ul v-if="data.changes.length" class="stack" aria-label="Zmiany">
      <li v-for="change in data.changes" :key="change.id" class="card">
        <ActionForm v-if="editing?.id === change.id" :action="edit" :input="editing" submit="Zapisz" @done="editing = null">
          <TextField v-model="editing.place" name="place" label="Miejsce" :maxlength="100" />
          <BBCodeField v-model="editing.body" name="body" label="Opis zmiany" :maxlength="5000" />
          <template #extra>
            <button type="button" class="btn quiet" @click="editing = null">Anuluj</button>
          </template>
        </ActionForm>
        <template v-else>
          <h2>{{ change.place }}</h2>
          <RichText :source="change.body" />
          <div class="actions">
            <span class="muted">{{ formatDateTime(change.createdAt) }}, <PlayerLink :player="change.author" /></span>
            <template v-if="data.canMaintain">
              <button type="button" class="btn quiet small" @click="editing = { id: change.id, place: change.place, body: change.body }">
                Edytuj
              </button>
              <ActionButton :action="remove" :input="{ id: change.id }" variant="danger small" confirm="Czy na pewno chcesz usunąć ten wpis o zmianach?">
                Usuń
              </ActionButton>
            </template>
          </div>
        </template>
      </li>
    </ul>
    <p v-else class="empty">Brak wprowadzonych zmian.</p>
    <PageSection v-if="data.canMaintain" title="Dodaj wpis o zmianach">
      <ActionForm :action="add" :input="fresh" submit="Dodaj wpis" @done="fresh = { place: '', body: '' }">
        <TextField v-model="fresh.place" name="place" label="Lokacja" :maxlength="100" />
        <BBCodeField v-model="fresh.body" name="body" label="Zmiana" :maxlength="5000" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>
