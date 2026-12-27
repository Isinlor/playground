<script setup lang="ts">
import { refDebounced } from '@vueuse/core'
import { computed, ref, useId, watch } from 'vue'
import { useGameQuery } from '@/lib/query'
import FieldShell from './FieldShell.vue'
import { type FieldProps, useField } from './form'

/** Wybór gracza po imieniu lub ID. Model to ID gracza. */
const props = defineProps<FieldProps>()
const model = defineModel<number | null>({ required: true })
const { id, error, attrs } = useField(props)
const listId = useId()

const text = ref(model.value?.toString() ?? '')
const search = refDebounced(text, 150)
const open = ref(false)
const active = ref(0)
const found = useGameQuery(
  (api) => api.shell.findPlayers,
  () => ({ query: search.value.trim() }),
  { enabled: () => open.value && search.value.trim() !== '' },
)
const matches = computed(() => (open.value && text.value.trim() ? (found.data.value ?? []) : []))
watch(matches, () => {
  active.value = 0
})
watch(model, (value) => {
  if (value === null && !open.value) text.value = ''
})

function type(value: string) {
  text.value = value
  open.value = true
  model.value = /^\d+$/.test(value.trim()) ? Number(value.trim()) : null
}
function pick(player: { id: number; name: string }) {
  model.value = player.id
  text.value = `${player.name} (${player.id})`
  open.value = false
}
function onKey(event: KeyboardEvent) {
  if (!matches.value.length) return
  if (event.key === 'ArrowDown') active.value = (active.value + 1) % matches.value.length
  else if (event.key === 'ArrowUp') {
    active.value = (active.value + matches.value.length - 1) % matches.value.length
  } else if (event.key === 'Enter') pick(matches.value[active.value]!)
  else if (event.key === 'Escape') open.value = false
  else return
  event.preventDefault()
}
</script>

<template>
  <FieldShell :id="id" class="picker" :label="label" :hint="hint ?? 'Imię lub ID gracza'" :error="error">
    <input
      v-bind="attrs"
      class="input"
      role="combobox"
      autocomplete="off"
      aria-autocomplete="list"
      :aria-expanded="matches.length > 0"
      :aria-controls="listId"
      :aria-activedescendant="matches.length ? `${listId}-${active}` : undefined"
      :value="text"
      @input="type(($event.target as HTMLInputElement).value)"
      @keydown="onKey"
      @blur="open = false"
    />
    <ul v-if="matches.length" :id="listId" role="listbox" :aria-label="`${label}: podpowiedzi`">
      <li
        v-for="(player, index) in matches"
        :id="`${listId}-${index}`"
        :key="player.id"
        role="option"
        :aria-selected="index === active"
        @mousedown.prevent="pick(player)"
      >
        {{ player.name }} ({{ player.id }})
      </li>
    </ul>
  </FieldShell>
</template>
