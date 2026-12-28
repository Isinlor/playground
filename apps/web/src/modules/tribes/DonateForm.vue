<script setup lang="ts">
import { computed, ref } from 'vue'
import type { GameAction } from '@/lib/query'
import { ActionForm, AmountField, PageSection, SelectField } from '@/ui'

/** Darowizna rzeczy z plecaka dla klanu. */
const props = defineProps<{
  title: string
  label: string
  field: string
  // biome-ignore lint/suspicious/noExplicitAny: nazwa pola zależy od rodzaju darowizny
  action: GameAction<any>
  options: { value: number; label: string; max: number }[]
}>()
const chosen = ref<number | null>(null)
const amount = ref<number | null>(null)
const max = computed(() => props.options.find((option) => option.value === chosen.value)?.max)
function reset() {
  chosen.value = null
  amount.value = null
}
</script>

<template>
  <PageSection :title="title">
    <p v-if="!options.length" class="empty">Nie masz w plecaku nic, co mógłbyś tu oddać.</p>
    <ActionForm v-else :action="action" :input="{ [field]: chosen, amount }" submit="Dotuj" @done="reset">
      <SelectField v-model="chosen" :name="field" :label="label" :options="options" placeholder="Wybierz…" />
      <AmountField v-model="amount" name="amount" label="Ilość" :max="max" />
    </ActionForm>
  </PageSection>
</template>
