<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, CheckField, GamePage, PageSection, PlayerLink, RichText } from '@/ui'
import EntryForm from './EntryForm.vue'

const proposals = useGameQuery((api) => api.chronicles.proposals)
const world = useGameQuery((api) => api.shell.world)
const accept = useAction((api) => api.chronicles.accept)
const dismiss = useAction((api) => api.chronicles.dismiss)
const dismissAll = useAction((api) => api.chronicles.dismissAll)

const chosen = ref<number[]>([])
const accepting = ref<number | null>(null)
const firstDay = (days: string) => Number(/\d+/.exec(days)?.[0] ?? 0) || null
</script>

<template>
  <GamePage v-slot="{ data }" title="Nadesłane propozycje" :query="proposals">
    <PageSection v-for="proposal in data" :key="proposal.id" :title="proposal.title">
      <p class="muted">
        Dzień: {{ proposal.days }}. Nadesłano {{ formatDateTime(proposal.createdAt) }}, <PlayerLink :player="proposal.author" />
      </p>
      <EntryForm
        v-if="accepting === proposal.id && world.data.value"
        :id="proposal.id"
        :action="accept"
        :initial="{ era: world.data.value.era, day: firstDay(proposal.days), title: proposal.title, body: proposal.body }"
        submit="Zapisz w Kronikach"
        @done="accepting = null"
      >
        <template #extra><button type="button" class="btn quiet" @click="accepting = null">Anuluj</button></template>
      </EntryForm>
      <template v-else>
        <RichText :source="proposal.body" />
        <div class="actions">
          <button type="button" class="btn small" @click="accepting = proposal.id">Akceptuj</button>
          <ActionButton :action="dismiss" :input="{ ids: [proposal.id] }" variant="danger small" confirm="Na pewno odrzucić?">Odrzuć</ActionButton>
          <CheckField v-model="chosen" :value="proposal.id">Zaznacz „{{ proposal.title }}”</CheckField>
        </div>
      </template>
    </PageSection>
    <p v-if="!data.length" class="empty">Nikt nie nadesłał żadnej propozycji.</p>
    <div v-else class="actions">
      <ActionButton
        :action="dismiss"
        :input="{ ids: chosen }"
        variant="danger"
        :disabled="!chosen.length"
        confirm="Na pewno odrzucić zaznaczone propozycje?"
        @done="chosen = []"
      >
        Odrzuć zaznaczone
      </ActionButton>
      <ActionButton :action="dismissAll" variant="danger" confirm="Na pewno odrzucić wszystkie propozycje?">Odrzuć wszystkie</ActionButton>
    </div>
    <p><RouterLink to="/kroniki">Wróć do kronik</RouterLink></p>
  </GamePage>
</template>
