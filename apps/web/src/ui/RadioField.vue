<script setup lang="ts" generic="T extends string | number">
import { useId } from 'vue'

defineProps<{ label: string; options: readonly { value: T; label: string; disabled?: boolean }[] }>()
const model = defineModel<T | null>({ required: true })
const group = useId()
</script>

<template>
  <fieldset class="field">
    <legend>{{ label }}</legend>
    <label v-for="option in options" :key="option.value" class="check">
      <input v-model="model" type="radio" :name="group" :value="option.value" :disabled="option.disabled" />
      <span>{{ option.label }}</span>
    </label>
  </fieldset>
</template>
