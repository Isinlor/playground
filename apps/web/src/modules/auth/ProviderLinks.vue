<script setup lang="ts">
import { useGameQuery } from '@/lib/query'

const options = useGameQuery((api) => api.auth.options)
const LABELS = { google: 'Google', facebook: 'Facebook' }
</script>

<template>
  <div v-if="options.data.value?.providers.length" class="actions">
    <a v-for="provider in options.data.value.providers" :key="provider" class="btn quiet" :href="`/api/oauth/${provider}/start`">
      Wejdź przez {{ LABELS[provider] }}
    </a>
  </div>
</template>
