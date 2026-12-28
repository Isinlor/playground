<script setup lang="ts">
import { ref } from 'vue'
import type { GameAction } from '@/lib/query'
import { ActionForm, AmountField, SelectField } from '@/ui'

/** Wydanie rzeczy z magazynu wybranemu klanowiczowi; formularz rozwija się w wierszu tabeli. */
const props = defineProps<{
  title: string
  // biome-ignore lint/suspicious/noExplicitAny: identyfikator rzeczy zależy od magazynu
  action: GameAction<any>
  what: Record<string, number>
  max: number
  members: { id: number; name: string }[]
}>()
const open = ref(false)
const amount = ref<number | null>(1)
const playerId = ref<number | null>(null)
const options = () =>
  props.members.map((member) => ({ value: member.id, label: `${member.name} (${member.id})` }))
</script>

<template>
  <button v-if="!open" type="button" class="btn small" :aria-label="title" @click="open = true">Daj</button>
  <ActionForm v-else :action="action" :input="{ ...what, amount, playerId }" submit="Przekaż" variant="small" :aria-label="title" @done="open = false">
    <SelectField v-model="playerId" name="playerId" label="Klanowicz" :options="options()" placeholder="Wybierz…" />
    <AmountField v-model="amount" name="amount" label="Ilość" :max="max" />
    <template #extra>
      <button type="button" class="btn quiet small" @click="open = false">Anuluj</button>
    </template>
  </ActionForm>
</template>
