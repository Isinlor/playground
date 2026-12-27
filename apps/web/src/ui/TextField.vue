<script setup lang="ts">
import FieldShell from './FieldShell.vue'
import { type FieldProps, useField } from './form'

const props = withDefaults(
  defineProps<
    FieldProps & {
      type?: 'text' | 'email' | 'password' | 'search' | 'url' | 'date' | 'datetime-local'
      maxlength?: number
      autocomplete?: string
      placeholder?: string
      readonly?: boolean
    }
  >(),
  { type: 'text' },
)
const model = defineModel<string>({ required: true })
const { id, error, attrs } = useField(props)
</script>

<template>
  <FieldShell :id="id" :label="label" :hint="hint" :error="error">
    <input
      v-bind="attrs"
      v-model="model"
      class="input"
      :type="type"
      :maxlength="maxlength"
      :autocomplete="autocomplete"
      :placeholder="placeholder"
      :readonly="readonly"
    />
  </FieldShell>
</template>
