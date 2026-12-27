<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, ActionForm, PageSection, PlayerField, PlayerLink, RichText, TextAreaField } from '@/ui'

const props = defineProps<{
  room: Outputs['chapel']['ceremony']['rooms'][number]
  keeper: boolean
  /** Dlaczego gracz nie może tu mówić; pusty, gdy może. */
  refusal: string
}>()
const say = useAction((api) => api.chapel.say)
const clear = useAction((api) => api.chapel.clear)
const body = ref('')
const whisper = ref(false)
const recipientId = ref<number | null>(null)
const title = computed(() => (props.room.room === 'inside' ? 'Kaplica' : 'Przed kaplicą'))
function sent() {
  body.value = ''
}
</script>

<template>
  <PageSection :title="title">
    <ol class="talk" :aria-label="`Rozmowa: ${title}`">
      <li v-for="message in room.messages" :key="message.id" :class="{ whisper: message.recipient }">
        <time class="muted" :datetime="`${message.createdAt}`">{{ formatDateTime(message.createdAt) }}</time>
        <strong><PlayerLink :player="message.author" /></strong>
        <em v-if="message.recipient"> szepcze do <PlayerLink :player="message.recipient" /></em>:
        <RichText :source="message.body" inline />
      </li>
      <li v-if="!room.messages.length" class="muted">Panuje cisza.</li>
    </ol>
    <p class="muted">Wszystkich wypowiedzi: {{ formatNumber(room.total) }}</p>
    <p v-if="refusal">{{ refusal }}</p>
    <ActionForm
      v-else
      :action="say"
      :input="{ room: room.room, body, recipientId: whisper ? (recipientId ?? 0) : null }"
      submit="Powiedz"
      @done="sent"
    >
      <TextAreaField v-model="body" name="body" label="Wypowiedź" :rows="2" :maxlength="1000" />
      <label class="check"><input v-model="whisper" type="checkbox" /> <span>Szepnij jednej osobie</span></label>
      <PlayerField v-if="whisper" v-model="recipientId" name="recipientId" label="Komu szepczesz" />
    </ActionForm>
    <ActionButton v-if="keeper" :action="clear" :input="{ room: room.room }" variant="quiet small" confirm="Na pewno usunąć wszystkie wypowiedzi?">
      Uprzątnij
    </ActionButton>
  </PageSection>
</template>

<style scoped>
.talk {
  display: grid;
  align-content: start;
  gap: 0.35rem;
  max-height: 24rem;
  margin-bottom: 0.5rem;
  padding: 0;
  overflow-y: auto;
  list-style: none;
}
.whisper {
  font-style: italic;
}
</style>
