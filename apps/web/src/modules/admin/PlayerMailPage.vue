<script setup lang="ts">
import { computed, ref, watch } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import { type Outputs, toApiError } from '@/lib/trpc'
import { type Column, DataTable, PageNav, PageSection, PlayerField, PlayerLink } from '@/ui'
import MailThread from './MailThread.vue'
import StaffPage from './StaffPage.vue'

type Thread = Outputs['admin']['investigation']['playerMail']['threads'][number]
const playerId = ref<number | null>(null)
const page = ref(1)
const threadId = ref<number | null>(null)
watch(playerId, () => {
  page.value = 1
  threadId.value = null
})
const mail = useGameQuery(
  (api) => api.admin.investigation.playerMail,
  () => ({ playerId: playerId.value ?? 0, page: page.value }),
  { enabled: () => playerId.value !== null },
)
const error = computed(() => (mail.error.value ? toApiError(mail.error.value) : null))
const columns: Column<Thread>[] = [
  { key: 'lastAt', label: 'Ostatni list' },
  { key: 'subject', label: 'Temat' },
  { key: 'sender', label: 'Od' },
  { key: 'recipient', label: 'Do' },
  { key: 'letters', label: 'Listów', numeric: true },
]
</script>

<template>
  <StaffPage title="Poczta gracza" :can="['adminStuff']">
    <div class="form"><PlayerField v-model="playerId" label="Gracz" /></div>
    <template v-if="playerId !== null">
      <p v-if="error" role="alert">{{ error.message }}</p>
      <PageSection v-else-if="mail.data.value" :title="`Rozmowy: ${mail.data.value.player.name}`">
        <DataTable label="Rozmowy" :columns="columns" :rows="mail.data.value.threads" :row-key="(row) => row.id" empty="Ten gracz z nikim nie koresponduje.">
          <template #lastAt="{ row }">{{ formatDateTime(row.lastAt) }}</template>
          <template #subject="{ row }">
            <button type="button" class="btn link" @click="threadId = row.id">{{ row.subject || 'Bez tematu' }}</button>
          </template>
          <template #sender="{ row }"><PlayerLink :player="row.sender" /></template>
          <template #recipient="{ row }"><PlayerLink :player="row.recipient" /></template>
        </DataTable>
        <PageNav v-model="page" :pages="mail.data.value.pages" />
      </PageSection>
      <MailThread v-if="threadId !== null" :key="threadId" :id="threadId" @close="threadId = null" />
    </template>
  </StaffPage>
</template>
