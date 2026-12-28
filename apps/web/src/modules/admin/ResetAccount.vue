<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, PageSection, PlayerField, SelectField } from '@/ui'

const reset = useAction((api) => api.admin.accounts.reset)
const playerId = ref<number | null>(null)
const hard = ref<boolean | null>(false)
const KINDS = [
  { value: false, label: 'Zwykły: gracz zachowa złoto, przedmioty i surowce' },
  { value: true, label: 'Karny: przepada także cały majątek' },
]
</script>

<template>
  <PageSection title="Reset gracza">
    <ActionForm
      :action="reset"
      :input="{ playerId, hard }"
      submit="Resetuj"
      variant="danger"
      confirm="Na pewno chcesz zresetować wybraną postać?"
      @done="playerId = null"
    >
      <PlayerField v-model="playerId" name="playerId" label="Gracz" />
      <SelectField v-model="hard" name="hard" label="Rodzaj resetu" :options="KINDS" />
    </ActionForm>
  </PageSection>
</template>
