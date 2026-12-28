<script setup lang="ts">
import { formatNumber, parseAmount } from '@orodlin/shared'
import { ref, watch } from 'vue'
import FieldShell from './FieldShell.vue'
import { type FieldProps, useField } from './form'

/**
 * Liczba całkowita. Rozumie skróty graczy („10k”, „1,5m”); `max` dodaje przycisk „Wszystko”,
 * a `step` pozwala na ułamki (np. 0.5 energii).
 */
const props = withDefaults(defineProps<FieldProps & { max?: number; step?: number }>(), { step: 1 })
const model = defineModel<number | null>({ required: true })
const { id, error, attrs } = useField(props)

const written = (value: number | null) => value?.toString().replace('.', ',') ?? ''
const text = ref(written(model.value))
watch(model, (value) => {
  if (value !== parseAmount(text.value, props.step)) text.value = written(value)
})
function update(value: string) {
  text.value = value
  model.value = parseAmount(value, props.step)
}
</script>

<template>
  <FieldShell :id="id" :label="label" :hint="hint" :error="error">
    <input
      v-bind="attrs"
      class="input amount"
      type="text"
      :inputmode="step < 1 ? 'decimal' : 'numeric'"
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
      @click="update(written(max))"
    >
      Wszystko
    </button>
  </FieldShell>
</template>
