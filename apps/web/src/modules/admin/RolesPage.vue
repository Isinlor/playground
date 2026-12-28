<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionForm, type Column, DataTable, GamePage, PageSection, TextAreaField, TextField } from '@/ui'

type Role = Outputs['admin']['roles']['list'][number]
const { can } = useMe()
const roles = useGameQuery((api) => api.admin.roles.list)
const create = useAction((api) => api.admin.roles.create)
const form = ref({ maleName: '', femaleName: '', pluralName: '', description: '' })
const columns: Column<Role>[] = [
  { key: 'icon', label: 'Obrazek' },
  { key: 'pluralName', label: 'Ranga', sortable: true },
  { key: 'members', label: 'Członkowie', numeric: true, sortable: true },
  { key: 'sort', label: 'Kolejność', numeric: true, sortable: true },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Rangi i uprawnienia" :query="roles">
    <DataTable label="Rangi" :columns="columns" :rows="data" :row-key="(row) => row.id">
      <template #icon="{ row }"><img v-if="row.icon" :src="row.icon" alt="" /></template>
      <template #pluralName="{ row }">
        <RouterLink :to="`/panel/role/${row.id}`">{{ row.pluralName }}</RouterLink>
        <span v-if="row.isDefault" class="muted"> domyślna</span>
      </template>
    </DataTable>
    <PageSection v-if="can('editGroups')" title="Utwórz nową rangę">
      <p>Nowa ranga nie daje żadnych uprawnień, dopóki ktoś ich do niej nie doda.</p>
      <ActionForm :action="create" :input="form" submit="Utwórz">
        <TextField v-model="form.maleName" name="maleName" label="Nazwa męska" :maxlength="50" />
        <TextField v-model="form.femaleName" name="femaleName" label="Nazwa żeńska" :maxlength="50" />
        <TextField v-model="form.pluralName" name="pluralName" label="Nazwa w liczbie mnogiej" :maxlength="50" />
        <TextAreaField v-model="form.description" name="description" label="Opis" :rows="3" :maxlength="5000" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>
