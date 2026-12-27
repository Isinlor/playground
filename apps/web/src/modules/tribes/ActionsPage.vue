<script setup lang="ts">
import { ref } from 'vue'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, PageSection, SelectField } from '@/ui'
import TribePage from './TribePage.vue'

const info = useGameQuery((api) => api.tribes.info)
const { me } = useMe()
const leave = useAction((api) => api.tribes.leave)
const transfer = useAction((api) => api.tribes.transfer)
const heir = ref<number | null>(null)
</script>

<template>
  <TribePage v-slot="{ data }" title="Akcje" :query="info">
    <PageSection v-if="me?.id === data.owner.id" title="Przekaż przywództwo">
      <p>Oddasz klan wybranemu klanowiczowi i zostaniesz jego zwykłym członkiem.</p>
      <ActionForm :action="transfer" :input="{ playerId: heir }" submit="Przekaż przywództwo" confirm="Na pewno chcesz oddać przywództwo klanu?">
        <SelectField
          v-model="heir"
          name="playerId"
          label="Nowy przywódca"
          :options="data.members.filter(({ id }) => id !== me?.id).map(({ player }) => ({ value: player.id, label: player.name }))"
          placeholder="Wybierz…"
        />
      </ActionForm>
    </PageSection>
    <PageSection v-else title="Opuść klan">
      <p>Po odejściu stracisz dostęp do wszystkiego, co należy do klanu.</p>
      <ActionButton :action="leave" :input="undefined" variant="danger" confirm="Na pewno chcesz opuścić klan?">
        Opuść klan
      </ActionButton>
    </PageSection>
  </TribePage>
</template>
