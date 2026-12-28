<script setup lang="ts">
import { useTemplateRef, watch } from 'vue'
import FieldShell from './FieldShell.vue'
import { type FieldProps, useField } from './form'

/** Wybór pliku z dysku. Model to `File` albo null. */
const props = withDefaults(defineProps<FieldProps & { accept?: string }>(), {
  accept: 'image/png,image/jpeg,image/gif,image/webp',
})
const model = defineModel<File | null>({ required: true })
const { id, error, attrs } = useField(props)
const field = useTemplateRef<HTMLInputElement>('field')
watch(model, (file) => {
  if (!file && field.value) field.value.value = ''
})
</script>

<template>
  <FieldShell :id="id" :label="label" :hint="hint" :error="error">
    <input
      v-bind="attrs"
      ref="field"
      class="input"
      type="file"
      :accept="accept"
      @change="model = ($event.target as HTMLInputElement).files?.[0] ?? null"
    />
  </FieldShell>
</template>
