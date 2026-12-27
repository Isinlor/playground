<script setup lang="ts">
defineProps<{ title: string }>()
</script>

<template>
  <section class="panel" :aria-label="title">
    <header class="panel-head">
      <h2>{{ title }}</h2>
      <slot name="head" />
    </header>
    <div class="panel-body"><slot /></div>
  </section>
</template>
