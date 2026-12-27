<script setup lang="ts">
import { computed, ref } from 'vue'
import { useMe } from '@/lib/me'
import type { GameAction } from '@/lib/query'
import { ActionForm, BBCodeField, SelectField, TextField } from '@/ui'
import { SECTION_LABELS, type Section } from './sections'

interface Draft {
  section: Section | null
  title: string
  body: string
}
const props = defineProps<{
  // biome-ignore lint/suspicious/noExplicitAny: formularz obsługuje wysyłanie i poprawianie
  action: GameAction<any>
  submit: string
  id?: number
  initial?: Draft
}>()
const { can } = useMe()
const draft = ref<Draft>({
  section: props.initial?.section ?? null,
  title: props.initial?.title ?? '',
  body: props.initial?.body ?? '',
})
const sections = computed(() =>
  (Object.entries(SECTION_LABELS) as [Section, string][])
    // W serwisie władców piszą tylko władcy.
    .filter(([value]) => value !== 'rulers' || can('adminStuff') || props.initial?.section === 'rulers')
    .map(([value, label]) => ({ value, label })),
)
</script>

<template>
  <ActionForm :action="action" :input="{ ...draft, ...(id ? { id } : {}) }" :submit="submit">
    <SelectField v-model="draft.section" name="section" label="Dział" :options="sections" placeholder="Wybierz dział" />
    <TextField v-model="draft.title" name="title" label="Tytuł" :maxlength="200" />
    <BBCodeField v-model="draft.body" name="body" label="Treść" :rows="14" :maxlength="100000" />
  </ActionForm>
</template>
