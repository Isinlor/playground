<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection, PlayerLink } from '@/ui'
import LandProgress from './LandProgress.vue'

/** `name` to klucz osiągnięcia z adresu strony. */
const props = defineProps<{ name: string }>()
const { me } = useMe()
const achievement = useGameQuery(
  (api) => api.players.achievementOwners,
  () => ({ key: props.name }),
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Osiągnięcie" :query="achievement">
    <p>
      Przeglądasz statystyki krainy dla wybranego osiągnięcia. Możesz tutaj dowiedzieć się, ilu graczy odblokowało dane
      osiągnięcie.
    </p>
    <LandProgress :achievement="data" />
    <PageSection title="Gracze, którzy odblokowali osiągnięcie">
      <p v-if="!data.list.length" class="empty">Nikt jeszcze nie zdobył tego osiągnięcia.</p>
      <ol v-else>
        <li v-for="owner in data.list" :key="owner.player.id">
          <PlayerLink :player="owner.player" /> – {{ formatDateTime(owner.earnedAt) }}
        </li>
      </ol>
    </PageSection>
    <p>
      <RouterLink to="/osiagniecia/krainy">Wróć do statystyk globalnych</RouterLink>
      <template v-if="me">
        · <RouterLink :to="`/osiagniecia/gracz/${me.id}`">Wróć do swoich osiągnięć</RouterLink>
      </template>
    </p>
  </GamePage>
</template>
