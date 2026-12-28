<script setup lang="ts">
import { ref, watch } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import { PageNav, PageSection, PlayerLink, RichText, SelectField } from '@/ui'

const ROOMS = [
  { value: 'izba', label: 'Główna izba' },
  { value: 'piwnica', label: 'Piwnica' },
] as const
const room = ref<(typeof ROOMS)[number]['value']>('izba')
const page = ref(1)
watch(room, () => {
  page.value = 1
})
const archive = useGameQuery(
  (api) => api.admin.discipline.tavernArchive,
  () => ({ room: room.value, page: page.value }),
  { keepPrevious: true },
)
</script>

<template>
  <PageSection title="Archiwum karczmy">
    <SelectField v-model="room" label="Izba" :options="ROOMS" />
    <template v-if="archive.data.value">
      <ol v-if="archive.data.value.messages.length" class="plain stack" aria-label="Rozmowy">
        <li v-for="message in archive.data.value.messages" :key="message.id">
          <span class="muted">{{ formatDateTime(message.createdAt) }}</span>
          {{ ' ' }}
          <strong v-if="message.speaker">{{ message.speaker }}</strong>
          <template v-if="message.sender">
            <template v-if="message.speaker"> (</template><PlayerLink :player="message.sender" /><template v-if="message.speaker">)</template>
          </template>
          <template v-if="message.recipient"> szepcze do: <PlayerLink :player="message.recipient" /></template>:
          <RichText :source="message.body" />
        </li>
      </ol>
      <p v-else class="empty">W tej izbie nikt jeszcze nie rozmawiał.</p>
      <PageNav v-model="page" :pages="archive.data.value.pages" label="Strony archiwum" />
    </template>
  </PageSection>
</template>
