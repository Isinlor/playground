<script setup lang="ts">
import { computed } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import { toApiError } from '@/lib/trpc'
import { PageSection, PlayerLink, RichText } from '@/ui'

const props = defineProps<{ id: number }>()
defineEmits<{ close: [] }>()
const thread = useGameQuery((api) => api.admin.investigation.mailThread, { id: props.id })
const error = computed(() => (thread.error.value ? toApiError(thread.error.value) : null))
</script>

<template>
  <p v-if="error" role="alert">{{ error.message }}</p>
  <PageSection v-else-if="thread.data.value" :title="`Rozmowa: ${thread.data.value.subject || 'Bez tematu'}`">
    <ol class="stack" aria-label="Listy">
      <li v-for="letter in thread.data.value.letters" :key="letter.id" class="card">
        <p><PlayerLink :player="letter.sender" /> <span class="muted">{{ formatDateTime(letter.createdAt) }}</span></p>
        <RichText :source="letter.body" />
      </li>
    </ol>
    <button type="button" class="btn quiet" @click="$emit('close')">Zamknij rozmowę</button>
  </PageSection>
</template>
