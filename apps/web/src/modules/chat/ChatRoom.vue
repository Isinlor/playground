<script setup lang="ts">
import { useQueryClient } from '@tanstack/vue-query'
import { nextTick, onScopeDispose, ref, useTemplateRef, watch } from 'vue'
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import { api, toApiError } from '@/lib/trpc'
import { ActionForm, PlayerLink, RichText, TextField } from '@/ui'

/** Pokój rozmów. Dopóki jest na ekranie, gracz figuruje na liście obecnych. */
const props = defineProps<{ room: string }>()
const { me, can } = useMe()
const client = useQueryClient()
const chat = useGameQuery(
  (api) => api.chat.room,
  () => ({ room: props.room }),
)
const text = ref('')
const say = useAction((api) => api.chat.say, { onSuccess: () => (text.value = '') })

// Samo unieważnienie dołączyłoby się do trwającego pierwszego pobrania, które mogło
// odczytać pokój jeszcze przed tym zdarzeniem; dlatego najpierw je przerywamy.
async function refresh() {
  await client.cancelQueries({ queryKey: ['chat', 'room'] })
  await client.invalidateQueries({ queryKey: ['chat'] })
}
const live = api.chat.live.subscribe({ room: props.room }, { onData: () => void refresh() })
onScopeDispose(() => live.unsubscribe())

const list = useTemplateRef<HTMLElement>('list')
watch(
  () => chat.data.value?.messages.at(-1)?.id,
  async () => {
    await nextTick()
    list.value?.scrollTo({ top: list.value.scrollHeight })
  },
)
const form = useTemplateRef<HTMLElement>('form')
async function whisper(playerId: number) {
  text.value = `!w ${playerId} `
  await nextTick()
  form.value?.querySelector('input')?.focus()
}
</script>

<template>
  <p v-if="chat.error.value" role="alert">{{ toApiError(chat.error.value).message }}</p>
  <section v-else-if="chat.data.value" class="room" :aria-label="chat.data.value.title">
    <h2>{{ chat.data.value.title }}</h2>
    <p v-if="chat.data.value.intro" class="muted">{{ chat.data.value.intro }}</p>
    <div class="talk">
      <ol ref="list" class="messages" role="log" aria-label="Rozmowa">
        <li v-for="message in chat.data.value.messages" :key="message.id" :class="{ whisper: message.recipient }">
          <time class="muted" :datetime="message.createdAt">{{ formatDateTime(message.createdAt) }}</time>{{ ' ' }}
          <strong v-if="message.speaker" class="npc">{{ message.speaker }}:</strong>
          <span v-else-if="message.recipient && message.sender.id === me?.id">
            {{ message.senderFemale ? 'Powiedziałaś' : 'Powiedziałeś' }} do <PlayerLink :player="message.recipient" />:
          </span>
          <span v-else-if="message.recipient">
            <PlayerLink :player="message.sender" />
            {{ message.senderFemale ? 'powiedziała' : 'powiedział' }} do Ciebie:
          </span>
          <strong v-else><PlayerLink :player="message.sender" />:</strong>
          {{ ' ' }}<RichText inline :source="message.body" />
        </li>
      </ol>
      <ul class="people" aria-label="Obecni">
        <li v-for="player in chat.data.value.players" :key="player.id">
          <PlayerLink :player="player" />
          <button
            v-if="player.id !== me?.id"
            type="button"
            class="btn link"
            :aria-label="`Prywatna wiadomość do: ${player.name}`"
            title="Prywatna wiadomość"
            @click="whisper(player.id)"
          >
            <img class="icon" src="/images/icons/email.png" alt="" />
          </button>
        </li>
      </ul>
    </div>
    <p v-if="chat.data.value.bannedFor" class="muted">
      Nie możesz tutaj pisać jeszcze przez {{ chat.data.value.bannedFor }} resetów.
    </p>
    <div ref="form">
      <ActionForm :action="say" :input="{ room, text }" submit="Wyślij" inline>
        <TextField v-model="text" class="message" name="text" label="Wiadomość" :maxlength="500" autocomplete="off" />
      </ActionForm>
    </div>
    <p class="muted">
      <span data-testid="chat-players">{{ chat.data.value.players.length }}</span> graczy w tym pomieszczeniu |
      <span data-testid="chat-messages">{{ chat.data.value.messageCount }}</span> napisanych wiadomości
      <template v-if="can('innkeeperStuff')"> | <RouterLink to="/panel/karczmarza">Archiwum</RouterLink></template>
    </p>
    <details>
      <summary>Komendy</summary>
      <ul>
        <li><code>!w ID wiadomość</code>: szepnij do wybranego gracza</li>
        <template v-if="!room.startsWith('klan-')">
          <li><code>Karczmarzu piwo dla ID</code>: postaw komuś kolejkę</li>
          <li><code>Karczmarzu piwo dla wszystkich!</code>: postaw kolejkę całej sali</li>
        </template>
        <template v-if="chat.data.value.canModerate">
          <li><code>!ban ID resety powód</code>: wyrzuć gracza z pokoju</li>
          <li><code>!unban ID</code>: wpuść gracza z powrotem</li>
          <li><code>!bot imię wiadomość</code>: przemów cudzym głosem</li>
          <li><code>!clear</code>: usuń wszystkie wiadomości</li>
        </template>
      </ul>
    </details>
  </section>
  <p v-else class="empty" role="status">Wczytywanie…</p>
</template>

<style scoped>
.talk {
  display: grid;
  grid-template-columns: minmax(0, 1fr) 11rem;
  gap: 0.75rem;
  margin-bottom: 0.75rem;
}
.messages,
.people {
  height: 24rem;
  margin: 0;
  padding: 0.6rem 0.8rem;
  overflow-y: auto;
  border: 1px solid var(--line-soft);
  border-radius: var(--radius);
  background: var(--surface);
  list-style: none;
}
.messages li {
  padding: 0.15rem 0;
  overflow-wrap: anywhere;
}
.messages time {
  margin-right: 0.35rem;
  font-size: 0.85em;
}
.people .btn {
  margin-left: 0.35rem;
}
.npc {
  color: var(--accent);
}
.whisper {
  font-style: italic;
}
.message {
  flex: 1 1 20rem;
}
@media (max-width: 48rem) {
  .talk {
    grid-template-columns: minmax(0, 1fr);
  }
  .people {
    height: auto;
    max-height: 10rem;
  }
}
</style>
