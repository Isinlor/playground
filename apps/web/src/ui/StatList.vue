<script setup lang="ts">
/** Lista „nazwa: wartość”. Wartość można sformatować slotem o nazwie klucza. */
defineProps<{ label: string; items: readonly { key?: string; label: string; value: string | number }[] }>()
</script>

<template>
  <dl class="stats" :aria-label="label">
    <template v-for="item in items" :key="item.label">
      <dt>{{ item.label }}</dt>
      <dd><slot :name="item.key ?? item.label" :value="item.value">{{ item.value }}</slot></dd>
    </template>
  </dl>
</template>
