<script setup lang="ts">
import { ref } from 'vue'
import type { GameAction } from '@/lib/query'
import { ActionForm, BBCodeField, CheckField, TextField } from '@/ui'

interface Story {
  title: string
  body: string
  fable: boolean
}
/** Formularz plotki albo wieści; `id` podaje się przy poprawianiu istniejącego tekstu. */
const props = defineProps<{
  // biome-ignore lint/suspicious/noExplicitAny: formularz obsługuje akcje dodawania i edycji
  action: GameAction<any>
  submit: string
  id?: number
  initial?: Story
  /** Czy autor może oznaczyć tekst jako fabularny. */
  canFable: boolean
}>()
const emit = defineEmits<{ done: [] }>()
const story = ref<Story>({
  title: props.initial?.title ?? '',
  body: props.initial?.body ?? '',
  fable: props.initial?.fable ?? false,
})
</script>

<template>
  <ActionForm :action="action" :input="{ ...story, ...(id ? { id } : {}) }" :submit="submit" @done="emit('done')">
    <TextField v-model="story.title" name="title" label="Tytuł" :maxlength="100" />
    <BBCodeField v-model="story.body" name="body" label="Treść" :rows="12" :maxlength="20000" />
    <CheckField v-if="canFable" v-model="story.fable" label="Tekst fabularny" />
    <template #extra><slot name="extra" /></template>
  </ActionForm>
</template>
