<script setup lang="ts">
import { formatNumber, LOCATION_LABELS } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import { DataTable, GamePage, PageSection } from '@/ui'

const events = useGameQuery((api) => api.chronicles.events)
const when = (at: string | Date | null) => (at ? formatDateTime(at) : 'nigdy')
</script>

<template>
  <GamePage v-slot="{ data }" title="Zdarzenia losowe" :query="events">
    <PageSection title="Aktywne">
      <DataTable
        label="Aktywne zdarzenia"
        :columns="[
          { key: 'title', label: 'Nazwa' },
          { key: 'startedAt', label: 'Data', value: (row) => when(row.startedAt) },
          { key: 'location', label: 'Miejsce', value: (row) => (row.location ? LOCATION_LABELS[row.location] : 'cała kraina') },
          { key: 'mainResets', label: 'Pozostało resetów', numeric: true },
          { key: 'afterResets', label: 'Reperkusje zdarzenia', numeric: true },
        ]"
        :rows="data.active"
        :row-key="(row) => row.name"
        empty="W krainie panuje spokój."
      />
    </PageSection>
    <PageSection title="Ostatnie">
      <DataTable
        label="Ostatnie zdarzenia"
        :columns="[
          { key: 'title', label: 'Nazwa' },
          { key: 'lastAt', label: 'Data', value: (row) => when(row.lastAt) },
          { key: 'lastPlayers', label: 'Objęło graczy', numeric: true },
        ]"
        :rows="data.recent"
        :row-key="(row) => row.name"
        empty="W ciągu ostatnich 30 dni nic się nie wydarzyło."
      />
    </PageSection>
    <PageSection title="Statystyki">
      <DataTable
        label="Statystyki zdarzeń"
        :columns="[
          { key: 'title', label: 'Nazwa', sortable: true },
          { key: 'times', label: 'Wystąpienia (era / suma)', numeric: true, value: (row) => `${row.timesInEra} / ${row.timesEver}` },
          {
            key: 'players',
            label: 'Objęło graczy (ostatnio / era / suma)',
            numeric: true,
            value: (row) => [row.lastPlayers, row.playersInEra, row.playersEver].map(formatNumber).join(' / '),
          },
        ]"
        :rows="data.stats"
        :row-key="(row) => row.name"
      />
    </PageSection>
    <RouterLink to="/kroniki">Wróć do kronik</RouterLink>
  </GamePage>
</template>
