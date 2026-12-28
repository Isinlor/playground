<script setup lang="ts">
import { computed, ref } from 'vue'
import { useGameQuery } from '@/lib/query'
import { toApiError } from '@/lib/trpc'
import { PageSection, TextField } from '@/ui'
import DossierTable from './DossierTable.vue'

const ids = ref('')
const asked = ref('')
const compared = useGameQuery(
  (api) => api.admin.investigation.compare,
  () => ({ ids: asked.value }),
  { enabled: () => asked.value !== '' },
)
const error = computed(() => (compared.error.value ? toApiError(compared.error.value) : null))
</script>

<template>
  <PageSection title="Sprawdzanie informacji na podstawie ID">
    <form class="form inline" @submit.prevent="asked = ids.trim()">
      <TextField v-model="ids" label="ID graczy" hint="Oddzielone przecinkami, np. 1, 2, 123, 17" autocomplete="off" />
      <div class="actions"><button type="submit" class="btn">Sprawdź</button></div>
    </form>
    <template v-if="asked">
      <p v-if="error" role="alert">{{ error.fields?.ids?.[0] ?? error.message }}</p>
      <DossierTable v-else-if="compared.data.value" label="Porównanie kont" :accounts="compared.data.value" />
    </template>
  </PageSection>
</template>
