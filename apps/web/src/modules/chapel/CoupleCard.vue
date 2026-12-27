<script setup lang="ts">
import { computed, ref } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, ActionForm, PlayerLink, TextField } from '@/ui'

/** Narzeczeni na liście kapłana. */
const props = defineProps<{ couple: Outputs['chapel']['couples'][number] }>()
const setDate = useAction((api) => api.chapel.setDate)
const remove = useAction((api) => api.chapel.removeCouple)
const start = useAction((api) => api.chapel.startCeremony)
const when = ref('')
const input = computed(() => ({
  id: props.couple.id,
  weddingAt: when.value ? new Date(when.value).toISOString() : '',
}))
</script>

<template>
  <li class="card" :aria-label="`${couple.proposer.name} i ${couple.partner.name}`">
    <p>
      <PlayerLink :player="couple.proposer" /> i <PlayerLink :player="couple.partner" />
      <template v-if="couple.weddingAt">, data ślubu: <strong>{{ formatDateTime(couple.weddingAt) }}</strong></template>
    </p>
    <ActionForm :action="setDate" :input="input" submit="Ustal datę" inline variant="quiet" @done="when = ''">
      <TextField v-model="when" name="weddingAt" label="Dzień i godzina ślubu" type="datetime-local" />
    </ActionForm>
    <div class="actions">
      <ActionButton :action="start" :input="{ id: couple.id }" variant="small">Rozpocznij</ActionButton>
      <ActionButton :action="remove" :input="{ id: couple.id }" variant="danger small" confirm="Na pewno odwołać ten ślub?">Usuń</ActionButton>
    </div>
  </li>
</template>
