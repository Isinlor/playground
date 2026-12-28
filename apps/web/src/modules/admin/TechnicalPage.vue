<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage, PageSection } from '@/ui'
import GameGate from './GameGate.vue'
import PanelMenu from './PanelMenu.vue'

const panel = useGameQuery(
  (api) => api.admin.panel,
  () => ({ name: 'technical' as const }),
)
const setGate = useAction((api) => api.admin.world.setTechGate)
const GROUPS = [
  {
    title: 'Dla budowniczych',
    links: [
      { to: '/wiadomosci', label: 'Zgłoszenia błędów w wiadomościach' },
      { to: '/zmiany', label: 'Dodaj wpis o zmianach w grze', can: ['maintainChanges'] as const },
      { to: '/wiesci/dodaj', label: 'Dodaj wieść' },
      { to: '/panel/role', label: 'Uprawnienia', can: ['viewGroups', 'editGroups'] as const },
    ],
  },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Panel techniczny" :query="panel">
    <p>Witaj w panelu administratora technicznego. Co chcesz zrobić?</p>
    <PanelMenu :groups="GROUPS" />
    <PageSection title="Zamknij/otwórz grę">
      <GameGate :action="setGate" :closed="data.closedByTech" insiders="grupy budowniczych" />
    </PageSection>
  </GamePage>
</template>
