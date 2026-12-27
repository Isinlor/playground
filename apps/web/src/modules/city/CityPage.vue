<script setup lang="ts">
import { CITY_EXITS, CITY_MAP, formatNumber, LOCATION_LABELS, PLACES } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, GamePage, PageSection, RichText, TextAreaField, TextField } from '@/ui'
import content from './content.json'

const city = useGameQuery((api) => api.city.overview)
const leave = useAction((api) => api.city.leave)
const announce = useAction((api) => api.city.announce, {
  onSuccess: () => {
    title.value = ''
    body.value = ''
  },
})
const removeAnnouncement = useAction((api) => api.city.removeAnnouncement)
const ending = ref<'give' | 'keep' | null>(null)
const finishQuest = useAction((api) => api.city.finishStaffQuest, {
  onSuccess: (result) => (ending.value = result.choice),
})

const title = ref('')
const body = ref('')
const districtTexts: Record<string, Record<string, string>> = content.districts
</script>

<template>
  <GamePage v-slot="{ data }" title="Miasto" :query="city">
    <article v-if="data.staffQuest || ending" class="card" aria-label="Różdżka Nubii">
      <RichText v-if="ending" :source="content.staffQuest[ending]" />
      <template v-else>
        <RichText :source="content.staffQuest.intro" />
        <div class="actions">
          <ActionButton :action="finishQuest" :input="{ choice: 'give' }">Oddaj różdżkę</ActionButton>
          <ActionButton variant="quiet" :action="finishQuest" :input="{ choice: 'keep' }">Zatrzymaj ją dla siebie</ActionButton>
        </div>
      </template>
    </article>
    <h2>{{ LOCATION_LABELS[data.town] }}</h2>
    <RichText :source="content.intro[data.town]" />
    <ul class="cards">
      <li v-for="district in CITY_MAP[data.town]" :key="district.slug" class="card">
        <h3>{{ district.name }}</h3>
        <details v-if="districtTexts[data.town]?.[district.slug]">
          <summary>Rozejrzyj się</summary>
          <RichText :source="districtTexts[data.town]![district.slug]!" />
        </details>
        <ul>
          <li v-for="{ place, label } in district.places" :key="place">
            <RouterLink :to="PLACES[place].path">{{ label ?? PLACES[place].label }}</RouterLink>
            <span v-if="data.news.includes(place)" class="badge">nowe</span>
          </li>
          <li v-for="exit in CITY_EXITS[data.town].filter((e) => e.district === district.slug)" :key="exit.to">
            <ActionButton variant="link" :action="leave" :input="{ to: exit.to }" :confirm="content.exits[exit.to]">
              {{ exit.label }}
            </ActionButton>
          </li>
        </ul>
      </li>
    </ul>
    <PageSection title="Słup ogłoszeniowy">
      <p v-if="!data.announcements.length" class="muted">Nikt nie zostawił żadnego ogłoszenia.</p>
      <article v-for="item in data.announcements" :key="item.id" class="card">
        <h3>{{ item.title }}</h3>
        <p>{{ item.body }}</p>
        <ActionButton
          v-if="data.canRemoveAnnouncements"
          variant="danger small"
          :action="removeAnnouncement"
          :input="{ id: item.id }"
          confirm="Usunąć to ogłoszenie?"
        >
          Usuń
        </ActionButton>
      </article>
      <details v-if="data.town !== 'town3'">
        <summary>Dodaj ogłoszenie ({{ formatNumber(data.announcementPrice) }} sztuk złota)</summary>
        <ActionForm :action="announce" :input="{ title, body }" submit="Dodaj ogłoszenie">
          <TextField v-model="title" name="title" label="Tytuł" :maxlength="80" />
          <TextAreaField v-model="body" name="body" label="Tekst" :rows="3" :maxlength="255" />
        </ActionForm>
      </details>
    </PageSection>
  </GamePage>
</template>
