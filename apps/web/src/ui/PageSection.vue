<script setup lang="ts">
/** Nazwana część strony; test może ją znaleźć przez `getByRole('region', { name })`. */
defineProps<{ title: string }>()
</script>

<template>
  <section class="section" :aria-label="title">
    <h2>{{ title }}</h2>
    <slot />
  </section>
</template>
