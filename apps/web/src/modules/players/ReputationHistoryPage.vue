<script setup lang="ts">
import { formatNumber, plural } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { formatDate } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import { GamePage, PlayerLink, RichText } from '@/ui'

const props = defineProps<{ id: number }>()
const history = useGameQuery(
  (api) => api.players.reputationHistory,
  () => ({ id: props.id }),
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Lista zasług" :query="history">
    <p>
      Tutaj znajduje się lista wszystkich punktów reputacji, które otrzymał <PlayerLink :player="data.player" />, wraz z
      opisem zasług.
    </p>
    <p v-if="!data.entries.length" class="empty">Ta osoba nie otrzymała jeszcze żadnych punktów.</p>
    <ul v-else aria-label="Lista zasług">
      <li v-for="entry in data.entries" :key="entry.id">
        Przyznano {{ formatNumber(entry.points) }} {{ plural(entry.points, 'punkt', 'punkty', 'punktów') }} za:
        <RichText inline :source="entry.description" /> ({{ formatDate(entry.createdAt) }})
      </li>
    </ul>
    <p>
      <RouterLink to="/reputacja">Wróć do listy zasłużonych</RouterLink> ·
      <RouterLink :to="`/gracz/${id}`">Wróć do profilu</RouterLink>
    </p>
  </GamePage>
</template>
