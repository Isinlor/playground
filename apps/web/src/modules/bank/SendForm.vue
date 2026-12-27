<script setup lang="ts">
import { computed, ref } from 'vue'
import type { GameAction } from '@/lib/query'
import { ActionForm, AmountField, PageSection, PlayerField, SelectField, TextField } from '@/ui'

/** Wspólny formularz darowizny: komu, co, ile i z jakim dopiskiem. */
const props = defineProps<{
  title: string
  // biome-ignore lint/suspicious/noExplicitAny: wejście zależy od rodzaju darowizny
  action: GameAction<any>
  what?: {
    field: string
    label: string
    options: { value: string | number; label: string; group?: string; max: number }[]
  }
  max?: number
}>()

const playerId = ref<number | null>(null)
const amount = ref<number | null>(null)
const note = ref('')
const chosen = ref<string | number | null>(null)
const max = computed(
  () => props.max ?? props.what?.options.find((option) => option.value === chosen.value)?.max,
)
const input = computed(() => ({
  playerId: playerId.value,
  amount: amount.value,
  note: note.value,
  ...(props.what ? { [props.what.field]: chosen.value } : {}),
}))
function reset() {
  amount.value = null
  note.value = ''
  if (!props.what?.options.some((option) => option.value === chosen.value)) chosen.value = null
}
</script>

<template>
  <PageSection :title="title">
    <p v-if="what && !what.options.length" class="empty">Nie masz nic do przekazania.</p>
    <ActionForm v-else :action="action" :input="input" submit="Przekaż" @done="reset">
      <SelectField v-if="what" v-model="chosen" :name="what.field" :label="what.label" :options="what.options" placeholder="Wybierz…" />
      <AmountField v-model="amount" name="amount" label="Ilość" :max="max" />
      <PlayerField v-model="playerId" name="playerId" label="Odbiorca" />
      <TextField v-model="note" name="note" label="Dopisek" :maxlength="50" />
    </ActionForm>
  </PageSection>
</template>
