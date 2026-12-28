<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, PageSection, PlayerField } from '@/ui'

const remove = useAction((api) => api.admin.accounts.remove)
const playerId = ref<number | null>(null)
</script>

<template>
  <PageSection title="Skasuj użytkownika">
    <ActionForm
      :action="remove"
      :input="{ playerId }"
      submit="Skasuj"
      variant="danger"
      confirm="Konto i cały dobytek tego gracza znikną na zawsze. Na pewno chcesz wykonać tę akcję?"
      @done="playerId = null"
    >
      <PlayerField v-model="playerId" name="playerId" label="Gracz" />
    </ActionForm>
  </PageSection>
</template>
