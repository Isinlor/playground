<script setup lang="ts" generic="T = boolean">
import { type FieldProps, useField } from './form'

/** Pole wyboru. Z atrybutem `value` i modelem tablicowym zaznacza wiele pozycji. */
const props = defineProps<Omit<FieldProps, 'label'> & { label?: string; value?: T }>()
const model = defineModel<boolean | T[]>({ required: true })
const { id, error, attrs } = useField({ ...props, label: props.label ?? '' })
</script>

<template>
  <div class="field">
    <label class="check" :for="id">
      <input v-bind="attrs" v-model="model" type="checkbox" :value="value" />
      <span><slot>{{ label }}</slot></span>
    </label>
    <p v-if="error" :id="`${id}-error`" class="error">{{ error }}</p>
    <p v-else-if="hint" :id="`${id}-hint`" class="hint">{{ hint }}</p>
  </div>
</template>
