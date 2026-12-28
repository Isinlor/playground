<script setup lang="ts">
import { nextTick, reactive, ref, useTemplateRef, watch } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import {
  ActionButton,
  ActionForm,
  BBCodeField,
  GamePage,
  PageSection,
  PlayerLink,
  RichText,
  SelectField,
  TextAreaField,
} from '@/ui'
import MailTabs from './MailTabs.vue'

const props = defineProps<{ id: number }>()
const thread = useGameQuery(
  (api) => api.mail.thread,
  () => ({ id: props.id }),
)
const officers = useGameQuery((api) => api.mail.officers)
const markRead = useAction((api) => api.mail.markRead, { silent: true })
const reply = useAction((api) => api.mail.reply, { onSuccess: () => (body.value = '') })
const setSaved = useAction((api) => api.mail.setSaved)
const remove = useAction((api) => api.mail.deleteMessage)
const report = useAction((api) => api.mail.report, {
  onSuccess: () => {
    reported.value = null
    reason.value = ''
  },
})

const body = ref('')
const replyForm = useTemplateRef<HTMLElement>('replyForm')
const reported = ref<number | null>(null)
const officerId = ref<number | null>(null)
const reason = ref('')

// Listy, które były nowe przy otwarciu wątku, zostają rozwinięte także po odświeżeniu danych.
const fresh = reactive(new Set<number>())
watch(
  () => thread.data.value,
  (data) => {
    const unread = data?.messages.filter((message) => message.unread) ?? []
    for (const message of unread) fresh.add(message.id)
    if (unread.length) void markRead.run({ threadId: props.id })
  },
  { immediate: true },
)

async function quote(text: string) {
  body.value += `[quote]${text}[/quote]\n`
  await nextTick()
  replyForm.value?.querySelector('textarea')?.focus()
}
</script>

<template>
  <GamePage v-slot="{ data }" title="Wątek" :query="thread">
    <MailTabs />
    <h2><span v-if="data.official" class="badge">Urzędowe</span> {{ data.subject }}</h2>
    <p v-if="data.partner">Rozmówca: <PlayerLink :player="data.partner" /></p>
    <details
      v-for="(message, index) in data.messages"
      :key="message.id"
      class="card letter"
      :open="fresh.has(message.id) || index === data.messages.length - 1"
      :aria-label="`List ${index + 1}`"
    >
      <summary>
        <img v-if="message.saved" class="icon" src="/images/icons/star.png" alt="Zapisane" />
        {{ formatDateTime(message.createdAt) }}, <PlayerLink :player="message.sender" />
      </summary>
      <RichText :source="message.body" />
      <div class="actions">
        <button type="button" class="btn quiet small" @click="quote(message.body)">Cytuj</button>
        <ActionButton :action="setSaved" :input="{ messageId: message.id, saved: !message.saved }" variant="quiet small">
          {{ message.saved ? 'Nie zapisuj' : 'Zapisz' }}
        </ActionButton>
        <ActionButton :action="remove" :input="{ messageId: message.id }" variant="quiet small" confirm="Czy na pewno chcesz usunąć tę wiadomość?">
          Usuń
        </ActionButton>
        <button
          v-if="!message.mine && officers.data.value?.length"
          type="button"
          class="btn quiet small"
          :aria-expanded="reported === message.id"
          @click="reported = reported === message.id ? null : message.id"
        >
          Zgłoś złamanie prawa
        </button>
      </div>
      <ActionForm
        v-if="reported === message.id"
        :action="report"
        :input="{ messageId: message.id, officerId, reason }"
        submit="Wyślij zgłoszenie"
      >
        <TextAreaField v-model="reason" name="reason" label="Uzasadnienie" />
        <SelectField
          v-model="officerId"
          name="officerId"
          label="Zgłoś graczowi"
          placeholder="Wybierz przedstawiciela władz"
          :options="(officers.data.value ?? []).map((officer) => ({ value: officer.id, label: officer.name }))"
        />
      </ActionForm>
    </details>
    <div v-if="data.partner" ref="replyForm">
      <PageSection title="Odpowiedz">
        <ActionForm :action="reply" :input="{ threadId: data.id, body }" submit="Odpowiedz">
          <BBCodeField v-model="body" name="body" label="Treść odpowiedzi" />
        </ActionForm>
      </PageSection>
    </div>
    <p v-else class="muted">Na tę wiadomość nie można odpowiedzieć.</p>
  </GamePage>
</template>

<style scoped>
.letter {
  margin-bottom: 0.75rem;

  > summary {
    cursor: pointer;
    font-weight: 700;
  }
  &[open] > summary {
    margin-bottom: 0.6rem;
  }
}
</style>
