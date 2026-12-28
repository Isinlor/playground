<script setup lang="ts">
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, DataTable, GamePage, PageSection, PlayerField, PlayerLink } from '@/ui'
import MailTabs from './MailTabs.vue'

const blocked = useGameQuery((api) => api.mail.blocked)
const playerId = ref<number | null>(null)
const block = useAction((api) => api.mail.block, { onSuccess: () => (playerId.value = null) })
const unblock = useAction((api) => api.mail.unblock)
</script>

<template>
  <GamePage v-slot="{ data }" title="Zbanowani" :query="blocked">
    <MailTabs />
    <p>Gracze z tej listy nie mogą wysyłać Ci wiadomości. Poczty od władz krainy nie da się zablokować.</p>
    <DataTable
      label="Lista zbanowanych"
      :columns="[
        { key: 'id', label: 'ID', numeric: true },
        { key: 'name', label: 'Gracz' },
        { key: 'action', label: 'Działanie' },
      ]"
      :rows="data"
      :row-key="(player) => player.id"
      empty="Nikogo nie zbanowałeś."
    >
      <template #name="{ row }"><PlayerLink :player="row" /></template>
      <template #action="{ row }">
        <ActionButton :action="unblock" :input="{ playerId: row.id }" variant="quiet small">Odbanuj</ActionButton>
      </template>
    </DataTable>
    <PageSection title="Zbanuj gracza">
      <ActionForm :action="block" :input="{ playerId }" submit="Zbanuj" inline>
        <PlayerField v-model="playerId" name="playerId" label="Gracz" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>
