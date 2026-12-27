<script setup lang="ts">
import { CLASS_LABELS, DEITY_LABELS, GENDER_LABELS, RACE_LABELS } from '@orodlin/shared'
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection, RichText, StatList } from '@/ui'
import { avatarUrl } from './avatar'

const props = defineProps<{ id: string }>()
const profile = useGameQuery((api) => api.pages.profile, { id: Number(props.id) })
const facts = computed(() => {
  const player = profile.data.value
  if (!player) return []
  return [
    { label: 'ID', value: player.id },
    { label: 'Rasa', value: player.race ? RACE_LABELS[player.race] : 'nie wybrano' },
    { label: 'Klasa', value: player.class ? CLASS_LABELS[player.class] : 'nie wybrano' },
    { label: 'Płeć', value: player.gender ? GENDER_LABELS[player.gender] : 'nie wybrano' },
    { label: 'Wyznanie', value: player.deity ? DEITY_LABELS[player.deity] : 'brak' },
    { label: 'Poziom', value: player.level },
    { label: 'Wiek', value: player.age },
    { label: 'Klan', value: player.tribe?.name ?? 'brak' },
  ]
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Profil gracza" :query="profile">
    <div class="profile">
      <img v-if="data.avatar" :src="avatarUrl(data.avatar)" alt="Awatar" />
      <div>
        <h2>{{ data.tag }}{{ data.name }}{{ data.tagSuffix }}</h2>
        <p v-if="data.ranks.length" class="ranks">
          <span v-for="rank in data.ranks" :key="rank.name">
            <img v-if="rank.icon" class="icon" :src="`/images/icons/ranks/small/${rank.icon}`" alt="" /> {{ rank.name }}
          </span>
        </p>
        <StatList label="O graczu" :items="facts" />
      </div>
    </div>
    <PageSection v-if="data.description" title="Opis"><RichText :source="data.description" /></PageSection>
    <nav class="actions" aria-label="Sąsiedni gracze">
      <RouterLink v-if="data.previous" class="btn quiet small" :to="`/profil/${data.previous.id}`">Poprzedni gracz: {{ data.previous.name }}</RouterLink>
      <RouterLink v-if="data.next" class="btn quiet small" :to="`/profil/${data.next.id}`">Następny gracz: {{ data.next.name }}</RouterLink>
    </nav>
  </GamePage>
</template>

<style scoped>
.profile {
  display: flex;
  flex-wrap: wrap;
  gap: 1rem 1.5rem;
  align-items: start;
  margin-bottom: 1rem;
}
.ranks {
  display: flex;
  flex-wrap: wrap;
  gap: 0.25rem 1rem;
}
</style>
