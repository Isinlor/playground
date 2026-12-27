<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, BBCodeField, SelectField, TextField } from '@/ui'
import { kindOptions, type TextKind } from './kinds'

/** Poprawki bibliotekarza. */
const props = defineProps<{ text: { id: number; kind: TextKind; title: string; body: string } }>()
const emit = defineEmits<{ done: [] }>()
const edit = useAction((api) => api.library.edit)
const work = ref<{ id: number; kind: TextKind | null; title: string; body: string }>({
  id: props.text.id,
  kind: props.text.kind,
  title: props.text.title,
  body: props.text.body,
})
</script>

<template>
  <ActionForm :action="edit" :input="work" submit="Zapisz" @done="emit('done')">
    <SelectField v-model="work.kind" name="kind" label="Typ" :options="kindOptions" />
    <TextField v-model="work.title" name="title" label="Tytuł" :maxlength="150" />
    <BBCodeField v-model="work.body" name="body" label="Treść" :rows="16" :maxlength="500000" />
    <template #extra>
      <button type="button" class="btn quiet" @click="emit('done')">Anuluj</button>
    </template>
  </ActionForm>
</template>
