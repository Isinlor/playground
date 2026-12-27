<script setup lang="ts">
import { formatNumber, parseAmount } from '@orodlin/shared'
import { ref, watch } from 'vue'
import FieldShell from './FieldShell.vue'
import { type FieldProps, useField } from './form'

/** Liczba całkowita. Rozumie skróty graczy („10k”, „1,5m”); `max` dodaje przycisk „Wszystko”. */
const props = defineProps<FieldProps & { max?: number }>()
const model = defineModel<number | null>({ required: true })
const { id, error, attrs } = useField(props)

const text = ref(model.value?.toString() ?? '')
watch(model, (value) => {
  if (value !== parseAmount(text.value)) text.value = value?.toString() ?? ''
})
function update(value: string) {
  text.value = value
  model.value = parseAmount(value)
}
</script>

<template>
  <FieldShell :id="id" :label="label" :hint="hint" :error="error">
    <input
      v-bind="attrs"
      class="input amount"
      type="text"
      inputmode="numeric"
      autocomplete="off"
      :value="text"
      @input="update(($event.target as HTMLInputElement).value)"
    />
    <button
      v-if="max !== undefined"
      type="button"
      class="btn quiet"
      :title="formatNumber(max)"
      :aria-label="`${label}: wszystko (${formatNumber(max)})`"
      @click="update(String(max))"
    >
      Wszystko
    </button>
  </FieldShell>
</template>
