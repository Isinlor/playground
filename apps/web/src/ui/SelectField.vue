<script setup lang="ts" generic="T extends string | number | boolean | null">
import { watch } from 'vue'
import FieldShell from './FieldShell.vue'
import { type FieldProps, useField } from './form'

const props = defineProps<
  FieldProps & {
    options: readonly { value: T; label: string; disabled?: boolean; group?: string }[]
    placeholder?: string
  }
>()
const model = defineModel<T | null>({ required: true })
// Wybrana pozycja mogła zniknąć, np. gracz właśnie wydał ostatnią sztukę.
watch(
  () => props.options.map((option) => option.value),
  (values, previous) => {
    const chosen = model.value
    if (chosen !== null && previous.includes(chosen) && !values.includes(chosen)) model.value = null
  },
)
const { id, error, attrs } = useField(props)
const groups = () => [...new Set(props.options.map((option) => option.group))]
</script>

<template>
  <FieldShell :id="id" :label="label" :hint="hint" :error="error">
    <select v-bind="attrs" v-model="model" class="input">
      <option v-if="placeholder" :value="null" disabled>{{ placeholder }}</option>
      <template v-for="group in groups()" :key="group ?? ''">
        <optgroup v-if="group" :label="group">
          <option
            v-for="option in options.filter((o) => o.group === group)"
            :key="String(option.value)"
            :value="option.value"
            :disabled="option.disabled"
          >
            {{ option.label }}
          </option>
        </optgroup>
        <template v-else>
          <option
            v-for="option in options.filter((o) => !o.group)"
            :key="String(option.value)"
            :value="option.value"
            :disabled="option.disabled"
          >
            {{ option.label }}
          </option>
        </template>
      </template>
    </select>
  </FieldShell>
</template>
