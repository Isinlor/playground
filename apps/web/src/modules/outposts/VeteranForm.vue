<script setup lang="ts">
import { type ItemType, VETERAN_SLOT_KEYS, VETERAN_SLOTS, type VeteranSlot } from '@orodlin/shared'
import { reactive, ref } from 'vue'
import type { GameAction } from '@/lib/query'
import { ActionForm, SelectField, TextField } from '@/ui'

type Choice = number | 'keep' | 'none'
const props = defineProps<{
  // biome-ignore lint/suspicious/noExplicitAny: ten sam formularz służy do werbunku i zmiany ekwipunku
  action: GameAction<any>
  submit: string
  backpack: { id: number; type: ItemType; name: string; amount: number; power: number }[]
  veteran?: { id: number; name: string; gear: Partial<Record<VeteranSlot, { name: string; power: number }>> }
}>()
const emit = defineEmits<{ done: [] }>()

const DEFAULT_NAME = 'Nowy Weteran'
const name = ref(props.veteran?.name ?? DEFAULT_NAME)
const initial = (slot: VeteranSlot): Choice => (props.veteran?.gear[slot] ? 'keep' : 'none')
const slots = VETERAN_SLOT_KEYS
const choice = reactive(
  Object.fromEntries(slots.map((slot) => [slot, initial(slot)])) as Record<VeteranSlot, Choice>,
)

function options(slot: VeteranSlot) {
  const worn = props.veteran?.gear[slot]
  return [
    ...(worn ? [{ value: 'keep' as Choice, label: `${worn.name} (+${worn.power}) - bez zmian` }] : []),
    { value: 'none' as Choice, label: worn ? 'Usuń (przepada bezpowrotnie)' : 'Brak' },
    ...props.backpack
      .filter((item) => item.type === VETERAN_SLOTS[slot].item)
      .map((item) => ({ value: item.id as Choice, label: `${item.name} (+${item.power}) × ${item.amount}` })),
  ]
}
function input() {
  const gear: Partial<Record<VeteranSlot, number | null>> = {}
  for (const slot of slots) {
    const chosen = choice[slot]
    if (chosen !== initial(slot)) gear[slot] = typeof chosen === 'number' ? chosen : null
  }
  return { ...(props.veteran ? { veteranId: props.veteran.id } : {}), name: name.value, gear }
}
function reset() {
  if (!props.veteran) {
    name.value = DEFAULT_NAME
    for (const slot of slots) choice[slot] = 'none'
  }
  emit('done')
}
</script>

<template>
  <ActionForm :action="action" :input="input()" :submit="submit" @done="reset">
    <TextField v-model="name" name="name" label="Imię" :maxlength="20" />
    <SelectField
      v-for="slot in slots"
      :key="slot"
      v-model="choice[slot]"
      :label="VETERAN_SLOTS[slot].label"
      :options="options(slot)"
    />
    <template #extra><slot /></template>
  </ActionForm>
</template>
