<script setup lang="ts">
import { ref } from 'vue'
import type { GameAction } from '@/lib/query'
import { ActionForm, AmountField, BBCodeField, TextField } from '@/ui'

/** Formularz zapisu w kronikach: nowy, poprawiany (`id`) albo powstający z propozycji. */
const props = defineProps<{
  // biome-ignore lint/suspicious/noExplicitAny: formularz obsługuje trzy akcje o tych samych polach
  action: GameAction<any>
  submit: string
  id?: number
  initial: { era: number; day: number | null; title: string; body: string }
}>()
const emit = defineEmits<{ done: [] }>()
const era = ref<number | null>(props.initial.era)
const day = ref<number | null>(props.initial.day)
const title = ref(props.initial.title)
const body = ref(props.initial.body)
</script>

<template>
  <ActionForm :action="action" :input="{ era, day, title, body, ...(id ? { id } : {}) }" :submit="submit" @done="emit('done')">
    <div class="actions">
      <AmountField v-model="day" name="day" label="Dzień" />
      <AmountField v-model="era" name="era" label="Era" />
    </div>
    <TextField v-model="title" name="title" label="Tytuł" :maxlength="100" />
    <BBCodeField v-model="body" name="body" label="Treść" :rows="14" :maxlength="100000" />
    <template #extra><slot name="extra" /></template>
  </ActionForm>
</template>
