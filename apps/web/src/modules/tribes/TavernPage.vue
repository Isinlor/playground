<script setup lang="ts">
import { useIntervalFn } from '@vueuse/core'
import { ref } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import {
  ActionButton,
  ActionForm,
  AmountField,
  DataTable,
  PageSection,
  PlayerField,
  PlayerLink,
  RichText,
  TextField,
} from '@/ui'
import TribePage from './TribePage.vue'

const room = useGameQuery((api) => api.tribes.tavern.room, undefined, { refetchInterval: 15_000 })
const sitDown = useAction((api) => api.tribes.tavern.sitDown, { silent: true })
useIntervalFn(() => void sitDown.run(), 15_000, { immediateCallback: true })

const text = ref('')
const say = useAction((api) => api.tribes.tavern.say, { onSuccess: () => (text.value = '') })
const speaker = ref('Barnaba')
const announcement = ref('')
const announce = useAction((api) => api.tribes.tavern.announce, {
  onSuccess: () => (announcement.value = ''),
})
const clear = useAction((api) => api.tribes.tavern.clear)
const banned = ref<number | null>(null)
const resets = ref<number | null>(null)
const reason = ref('')
const ban = useAction((api) => api.tribes.tavern.ban, {
  onSuccess: () => {
    banned.value = null
    resets.value = null
    reason.value = ''
  },
})
const unban = useAction((api) => api.tribes.tavern.unban)
</script>

<template>
  <TribePage v-slot="{ data }" title="Karczma klanowa" :query="room">
    <p v-if="data.ban" role="alert">
      Nie możesz pisać w karczmie, ponieważ zostałeś z niej wyrzucony. Pozostało resetów: {{ data.ban.resetsLeft }}. Powód:
      {{ data.ban.reason }}
    </p>
    <ol class="messages" aria-label="Rozmowy" aria-live="polite">
      <li v-for="message in data.messages" :key="message.id">
        <time class="muted" :datetime="String(message.createdAt)">{{ formatDateTime(message.createdAt) }}</time>{{ ' ' }}
        <strong><PlayerLink v-if="message.author" :player="message.author" /><i v-else>{{ message.speaker }}</i>:</strong>{{ ' ' }}
        <RichText inline :source="message.body" />
      </li>
      <li v-if="!data.messages.length" class="empty">W karczmie panuje cisza.</li>
    </ol>
    <ActionForm v-if="!data.ban" class="speech" inline :action="say" :input="{ text }" submit="Wyślij">
      <TextField v-model="text" name="text" label="Wiadomość" :maxlength="500" autocomplete="off" />
    </ActionForm>
    <p v-if="data.present.length">
      W karczmie siedzą ({{ data.present.length }}):
      <template v-for="(player, index) in data.present" :key="player.id"
        ><template v-if="index">, </template><PlayerLink :player="player" /></template
      >. Wszystkich wiadomości: {{ data.total }}.
    </p>
    <PageSection v-if="data.canManage" title="Dla karczmarza">
      <div class="columns">
        <PageSection title="Wyrzuć z karczmy">
          <ActionForm :action="ban" :input="{ playerId: banned, resets, reason }" submit="Wyrzuć" variant="danger">
            <PlayerField v-model="banned" name="playerId" label="Kogo" />
            <AmountField v-model="resets" name="resets" label="Na ile resetów" />
            <TextField v-model="reason" name="reason" label="Powód" :maxlength="200" />
          </ActionForm>
        </PageSection>
        <PageSection title="Powiedz jako obsługa">
          <ActionForm :action="announce" :input="{ speaker, text: announcement }" submit="Powiedz">
            <TextField v-model="speaker" name="speaker" label="Kto mówi" :maxlength="30" />
            <TextField v-model="announcement" name="text" label="Co mówi" :maxlength="500" />
          </ActionForm>
        </PageSection>
      </div>
      <DataTable
        label="Wyrzuceni z karczmy"
        :columns="[
          { key: 'player', label: 'Gracz', value: (row) => row.player.name },
          { key: 'resetsLeft', label: 'Pozostało resetów', numeric: true },
          { key: 'reason', label: 'Powód' },
          { key: 'unban', label: '' },
        ]"
        :rows="data.bans"
        :row-key="(row) => row.player.id"
        empty="Nikt nie ma zakazu wchodzenia do karczmy."
      >
        <template #player="{ row }"><PlayerLink :player="row.player" /></template>
        <template #unban="{ row }">
          <ActionButton :action="unban" :input="{ playerId: row.player.id }" variant="small">Odblokuj</ActionButton>
        </template>
      </DataTable>
      <ActionButton :action="clear" :input="undefined" variant="danger" confirm="Usunąć wszystkie wiadomości z karczmy?">
        Posprzątaj karczmę
      </ActionButton>
    </PageSection>
  </TribePage>
</template>

<style scoped>
.messages {
  overflow-y: auto;
  max-height: 26rem;
  margin: 0 0 1rem;
  padding: 0.5rem;
  border: 1px solid var(--line-soft);
  background: var(--surface);
  list-style: none;

  li {
    padding: 0.15rem 0;
    overflow-wrap: anywhere;
  }
  time {
    margin-right: 0.4rem;
    font-size: 0.85em;
  }
}
.speech > :first-child {
  flex: 1;
}
</style>
