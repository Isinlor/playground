<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage, PlayerLink, RichText } from '@/ui'
import EntryForm from './EntryForm.vue'

const props = defineProps<{ id: string }>()
const entry = useGameQuery((api) => api.chronicles.show, { id: Number(props.id) })
const edit = useAction((api) => api.chronicles.edit)
const remove = useAction((api) => api.chronicles.remove)
const editing = ref(false)
</script>

<template>
  <GamePage v-slot="{ data }" :title="entry.data.value?.title ?? 'Kroniki Orodlin'" :query="entry">
    <EntryForm v-if="editing" :id="data.id" :action="edit" :initial="data" submit="Zapisz" @done="editing = false">
      <template #extra><button type="button" class="btn quiet" @click="editing = false">Anuluj</button></template>
    </EntryForm>
    <template v-else>
      <p class="muted">Dzień {{ data.day }} ery {{ data.era }}, kronika spisana przez: <PlayerLink :player="data.author" /></p>
      <RichText :source="data.body" />
      <div v-if="data.canWrite" class="actions">
        <button type="button" class="btn quiet" @click="editing = true">Edytuj</button>
        <ActionButton :action="remove" :input="{ ids: [data.id] }" variant="danger" confirm="Na pewno usunąć?">Usuń</ActionButton>
      </div>
      <p><RouterLink to="/kroniki">Wróć do kronik</RouterLink></p>
    </template>
  </GamePage>
</template>
