<script setup lang="ts">
import { nextTick, ref, useTemplateRef } from 'vue'
import FieldShell from './FieldShell.vue'
import { type FieldProps, useField } from './form'
import RichText from './RichText.vue'

const props = defineProps<FieldProps & { rows?: number; maxlength?: number }>()
const model = defineModel<string>({ required: true })
const { id, error, attrs } = useField(props)
const area = useTemplateRef<HTMLTextAreaElement>('area')
const preview = ref(false)

const TOOLS = [
  { icon: 'bold', label: 'Pogrubienie', open: '[b]', close: '[/b]' },
  { icon: 'italic', label: 'Kursywa', open: '[i]', close: '[/i]' },
  { icon: 'underline', label: 'Podkreślenie', open: '[u]', close: '[/u]' },
  { icon: 'center', label: 'Wyśrodkowanie', open: '[center]', close: '[/center]' },
  { icon: 'quote', label: 'Cytat', open: '[quote]', close: '[/quote]' },
  { icon: 'color', label: 'Kolor', open: '[color=red]', close: '[/color]' },
  { icon: 'hr', label: 'Linia', open: '[hr]', close: '' },
  { icon: 'url', label: 'Odnośnik', open: '[url=https://]', close: '[/url]' },
  { icon: 'player', label: 'Gracz (wpisz jego ID)', open: '[player=1]', close: '[/player]' },
  { icon: 'clan', label: 'Klan (wpisz jego ID)', open: '[clan=1]', close: '[/clan]' },
]
async function wrap(open: string, close: string) {
  const element = area.value
  if (!element) return
  const { selectionStart: from, selectionEnd: to } = element
  const text = model.value
  model.value = text.slice(0, from) + open + text.slice(from, to) + close + text.slice(to)
  await nextTick()
  element.focus()
  element.setSelectionRange(from + open.length, to + open.length)
}
</script>

<template>
  <div>
    <div class="bbcode-tools" role="toolbar" :aria-label="`${label}: formatowanie`">
      <button v-for="tool in TOOLS" :key="tool.icon" type="button" :title="tool.label" :aria-label="tool.label" @click="wrap(tool.open, tool.close)">
        <img :src="`/images/icons/bbcode/${tool.icon}.png`" alt="" />
      </button>
      <button type="button" :aria-pressed="preview" @click="preview = !preview">Podgląd</button>
    </div>
    <FieldShell :id="id" :label="label" :hint="hint" :error="error">
      <textarea v-bind="attrs" ref="area" v-model="model" class="input" :rows="rows ?? 8" :maxlength="maxlength" />
    </FieldShell>
    <RichText v-if="preview" class="card" :source="model" aria-label="Podgląd" />
  </div>
</template>
