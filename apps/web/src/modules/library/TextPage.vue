<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { onMounted, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, GamePage, PageSection, PlayerField, RichText, SelectField } from '@/ui'
import CommentList from '../news/CommentList.vue'
import AuthorName from './AuthorName.vue'
import { KIND_LABELS, shelfPath } from './kinds'
import TextForm from './TextForm.vue'

const props = defineProps<{ id: string }>()
const id = Number(props.id)
const text = useGameQuery((api) => api.library.text, { id })
const read = useAction((api) => api.library.read, { silent: true })
const rate = useAction((api) => api.library.rate)
const accept = useAction((api) => api.library.accept)
const remove = useAction((api) => api.library.remove)
const withdraw = useAction((api) => api.library.withdraw)
const reassign = useAction((api) => api.library.reassign)

/** Czytelnik otwiera tylko przyjęte teksty; bibliotekarz przegląda też poczekalnię. */
onMounted(async () => {
  await text.refetch()
  if (text.data.value?.acceptedAt) void read.run({ id })
})
const score = ref<number | null>(null)
const heir = ref<number | null>(null)
const editing = ref(false)
const SCORES = Array.from({ length: 10 }, (_, index) => ({ value: index + 1, label: `${index + 1}` }))
const mark = (value: number | null) => (value === null ? 'brak' : formatDecimal(value))
</script>

<template>
  <GamePage v-slot="{ data }" :title="text.data.value?.title ?? 'Biblioteka'" :query="text">
    <p class="muted">
      {{ KIND_LABELS[data.kind] }}, autor: <AuthorName :id="data.authorId" :name="data.authorName" />, czytań: {{ data.views }}
    </p>
    <p v-if="data.seriesId">
      Ten utwór należy do serii: <RouterLink :to="`/biblioteka/seria/${data.seriesId}`">{{ data.series }}</RouterLink>
    </p>
    <TextForm v-if="editing" :text="data" @done="editing = false" />
    <RichText v-else :source="data.body" />

    <PageSection v-if="data.canManage" title="Bibliotekarz">
      <div class="actions">
        <ActionButton v-if="!data.acceptedAt" :action="accept" :input="{ id }">Zaakceptuj</ActionButton>
        <ActionButton v-else :action="withdraw" :input="{ id }" variant="quiet">Przesuń do oczekujących</ActionButton>
        <button type="button" class="btn quiet" @click="editing = true">Modyfikuj</button>
        <ActionButton :action="remove" :input="{ id }" variant="danger" confirm="Na pewno usunąć ten tekst?">Usuń</ActionButton>
      </div>
      <details>
        <summary>Zmień autora tekstów</summary>
        <p>Cały dorobek autora tego tekstu (opowiadania, wiersze i pozostałe) zostanie przypisany wskazanemu graczowi.</p>
        <ActionForm
          :action="reassign"
          :input="{ id, playerId: heir }"
          submit="Przypisz teksty"
          inline
          confirm="Czy na pewno zmienić autora tych tekstów?"
          @done="heir = null"
        >
          <PlayerField v-model="heir" name="playerId" label="Nowy autor" />
        </ActionForm>
      </details>
    </PageSection>

    <template v-if="data.acceptedAt">
      <PageSection title="Oceny">
        <p>
          Średnia czytelników: <strong>{{ mark(data.score) }}</strong>, bibliotekarzy:
          <strong>{{ mark(data.librariansScore) }}</strong>, Twoja ocena: <strong>{{ mark(data.myScore) }}</strong>
        </p>
        <ActionForm v-if="!data.isMine" :action="rate" :input="{ id, score }" submit="Oceń" inline>
          <SelectField v-model="score" name="score" label="Ocena od 1 do 10" :options="SCORES" placeholder="Wybierz" />
        </ActionForm>
        <p v-else class="muted">Własnych tekstów nie można oceniać.</p>
      </PageSection>
      <CommentList subject="text" :id="id" />
    </template>
    <RouterLink :to="shelfPath(data.kind)">Wróć do listy tekstów</RouterLink>
  </GamePage>
</template>
