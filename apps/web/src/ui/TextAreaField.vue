<script setup lang="ts">
import FieldShell from './FieldShell.vue'
import { type FieldProps, useField } from './form'

const props = defineProps<FieldProps & { rows?: number; maxlength?: number }>()
const model = defineModel<string>({ required: true })
const { id, error, attrs } = useField(props)
</script>

<template>
  <FieldShell :id="id" :label="label" :hint="hint" :error="error">
    <textarea v-bind="attrs" v-model="model" class="input" :rows="rows ?? 6" :maxlength="maxlength" />
  </FieldShell>
</template>
