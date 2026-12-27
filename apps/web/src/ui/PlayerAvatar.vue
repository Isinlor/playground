<script setup lang="ts">
import { computed } from 'vue'

/** Awatar wgrany przez gracza (`/uploads/…`) albo jeden z obrazków gry. */
const props = withDefaults(defineProps<{ avatar: string; alt?: string }>(), { alt: 'Awatar' })
const source = computed(() =>
  props.avatar.startsWith('/') ? props.avatar : `/images/avatars/${props.avatar}`,
)
</script>

<template>
  <img class="avatar" :src="source" :alt="alt" />
</template>
