<script setup lang="ts">
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { DataTable, GamePage } from '@/ui'

const ranking = useGameQuery((api) => api.pages.ranking)
const { me } = useMe()
const profile = (id: number) => (me.value ? `/gracz/${id}` : `/profil/${id}`)
const points = new Intl.NumberFormat('pl-PL', { minimumFractionDigits: 2, maximumFractionDigits: 2 })
/** Gracz spoza czołówki widzi swoje miejsce na końcu tabeli. */
const rows = computed(() => {
  const { top = [], mine } = ranking.data.value ?? {}
  return mine && me.value ? [...top, { ...mine, id: me.value.id, player: me.value.ref }] : top
})
</script>

<template>
  <GamePage title="Ranking graczy" :query="ranking">
    <p>
      Stoisz przed wielką tablicą zawierającą ranking najlepszych mieszkańców Królestwa. Przez długie miesiące
      rywalizują, aby być na jego szczycie lub chociaż znaleźć się w czołówce. Spoglądasz na ich imiona z uznaniem.
    </p>
    <DataTable
      label="Ranking"
      :columns="[
        { key: 'place', label: 'Lp.', numeric: true },
        { key: 'player', label: 'Gracz (ID)', value: (row) => row.player.name },
        { key: 'level', label: 'Poziom', numeric: true },
        { key: 'points', label: 'Punkty', numeric: true, value: (row) => points.format(row.points) },
      ]"
      :rows="rows"
      :row-key="(row) => row.id"
      empty="Tablica jest jeszcze pusta."
    >
      <template #player="{ row }">
        <RouterLink :to="profile(row.id)">{{ row.player.tag }}{{ row.player.name }}{{ row.player.tagSuffix }}</RouterLink> ({{ row.id }})
        <span v-if="row.id === me?.id" class="badge">Ty</span>
      </template>
    </DataTable>
  </GamePage>
</template>
