<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, BBCodeField, GamePage, PageSection, PlayerLink, RichText } from '@/ui'
import CourtTextForm from './CourtTextForm.vue'
import { SHELVES, shelfOf } from './shelves'

const props = defineProps<{ id: string }>()
const text = useGameQuery((api) => api.court.text, { id: Number(props.id) })
const addStatement = useAction((api) => api.court.addStatement)
const removeStatement = useAction((api) => api.court.removeStatement)
const editing = ref(false)
const statement = ref('')
</script>

<template>
  <GamePage v-slot="{ data }" :title="text.data.value?.title ?? 'Gmach Sądu'" :query="text">
    <CourtTextForm v-if="editing" :text="data" @done="editing = false" />
    <template v-else>
      <RichText :source="data.body" />
      <p v-if="data.canJudge"><button type="button" class="btn quiet" @click="editing = true">Zmień tekst</button></p>
    </template>
    <PageSection v-if="data.kind === 'case'" title="Rozprawa">
      <ul v-if="data.statements.length" class="stack" aria-label="Wypowiedzi">
        <li v-for="entry in data.statements" :key="entry.id" class="card">
          <p class="actions">
            <strong><PlayerLink :player="entry.author" /></strong>
            <time class="muted" :datetime="`${entry.createdAt}`">{{ formatDateTime(entry.createdAt) }}</time>
            <ActionButton
              v-if="data.canJudge"
              :action="removeStatement"
              :input="{ id: entry.id }"
              variant="danger small"
              confirm="Na pewno skasować tę wypowiedź?"
            >
              Skasuj
            </ActionButton>
          </p>
          <RichText :source="entry.body" />
        </li>
      </ul>
      <p v-else class="empty">Nikt nie zabrał jeszcze głosu.</p>
      <ActionForm
        v-if="data.canJudge"
        :action="addStatement"
        :input="{ textId: data.id, body: statement }"
        submit="Dodaj wypowiedź"
        @done="statement = ''"
      >
        <BBCodeField v-model="statement" name="body" label="Wypowiedź" :rows="5" :maxlength="10000" />
      </ActionForm>
    </PageSection>
    <RouterLink :to="`/sad/${shelfOf(data.kind)}`">Wróć: {{ SHELVES[shelfOf(data.kind)].title }}</RouterLink>
  </GamePage>
</template>
