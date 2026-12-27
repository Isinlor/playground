<script setup lang="ts" generic="T extends string">
import { computed, shallowRef } from 'vue'
import { RichText } from '@/ui'

/** Przegląd możliwości z opisami; wybrana opcja trafia do slotu z przyciskiem. */
const props = defineProps<{
  label: string
  options: readonly { value: T; label: string; text: string; image?: string }[]
}>()
const chosen = shallowRef<T | null>(null)
const current = computed(() => props.options.find((option) => option.value === chosen.value))
</script>

<template>
  <div class="actions" role="group" :aria-label="label">
    <button
      v-for="option in options"
      :key="option.value"
      type="button"
      class="btn quiet"
      :aria-pressed="option.value === chosen"
      @click="chosen = option.value"
    >
      {{ option.label }}
    </button>
  </div>
  <article v-if="current" class="card" style="margin-top: 1rem">
    <h3>{{ current.label }}</h3>
    <img v-if="current.image" :src="current.image" :alt="current.label" style="float: right; margin: 0 0 0.5rem 1rem; max-width: 40%" />
    <RichText :source="current.text" />
    <p style="clear: both"><slot :value="current.value" :label="current.label" /></p>
  </article>
</template>
