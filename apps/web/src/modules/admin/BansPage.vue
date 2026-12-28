<script setup lang="ts">
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  ActionForm,
  type Column,
  DataTable,
  GamePage,
  PageSection,
  SelectField,
  TextField,
} from '@/ui'

type Ban = Outputs['admin']['accounts']['bans'][number]
const KINDS: { value: Ban['kind']; label: string }[] = [
  { value: 'ip', label: 'IP' },
  { value: 'email', label: 'Adres e-mail' },
  { value: 'name', label: 'Imię' },
  { value: 'id', label: 'ID' },
]
const kindLabel = (kind: Ban['kind']) => KINDS.find(({ value }) => value === kind)!.label

const bans = useGameQuery((api) => api.admin.accounts.bans)
const ban = useAction((api) => api.admin.accounts.ban)
const unban = useAction((api) => api.admin.accounts.unban)
const kind = ref<Ban['kind'] | null>('ip')
const value = ref('')
const columns: Column<Ban>[] = [
  { key: 'kind', label: 'Rodzaj', value: (row) => kindLabel(row.kind), sortable: true },
  { key: 'value', label: 'Wartość', sortable: true },
  { key: 'actions', label: 'Akcje' },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Blokady" :query="bans">
    <p>
      Możesz zablokować gracza, aby nie miał dostępu do gry poprzez IP, adres mailowy, nick lub ID. Możesz również
      odblokować gracza.
    </p>
    <ActionForm :action="ban" :input="{ kind: kind ?? 'ip', value }" submit="Zbanuj" variant="danger" @done="value = ''">
      <SelectField v-model="kind" name="kind" label="Zablokuj" :options="KINDS" />
      <TextField v-model="value" name="value" label="Wartość" :maxlength="100" autocomplete="off" />
    </ActionForm>
    <PageSection title="Lista zablokowanych">
      <DataTable label="Lista zablokowanych" :columns="columns" :rows="data" :row-key="(row) => row.id" empty="Nikt nie jest zablokowany.">
        <template #actions="{ row }">
          <ActionButton :action="unban" :input="{ id: row.id }" variant="quiet small">Odbanuj</ActionButton>
        </template>
      </DataTable>
    </PageSection>
  </GamePage>
</template>
