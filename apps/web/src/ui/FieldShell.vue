<script setup lang="ts">
defineProps<{ id: string; label: string; hint?: string; error?: string }>()
</script>

<template>
  <div class="field">
    <label :for="id">{{ label }}</label>
    <div class="control"><slot /></div>
    <p v-if="error" :id="`${id}-error`" class="error">{{ error }}</p>
    <p v-else-if="hint" :id="`${id}-hint`" class="hint">{{ hint }}</p>
  </div>
</template>
