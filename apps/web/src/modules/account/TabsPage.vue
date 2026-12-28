<script setup lang="ts">
import { NAV_TABS, type NavTab, PLACES } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionButton, ActionForm, DataTable, SelectField } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const add = useAction((api) => api.account.addTab, { onSuccess: () => (tab.value = null) })
const remove = useAction((api) => api.account.removeTab)
const move = useAction((api) => api.account.moveTab)
const restore = useAction((api) => api.account.restoreTabs)
const tab = ref<NavTab | null>(null)

const rows = (tabs: readonly NavTab[]) => tabs.map((key) => ({ key, name: PLACES[key].label }))
const available = (tabs: readonly NavTab[]) =>
  NAV_TABS.filter((key) => !tabs.includes(key)).map((key) => ({ value: key, label: PLACES[key].label }))
const columns = [
  { key: 'name', label: 'Nazwa zakładki' },
  { key: 'actions', label: 'Działanie', value: () => null },
]
</script>

<template>
  <SettingsPage v-slot="{ data }" title="Zakładki menu">
    <p>
      Tu możesz zdecydować, jakie zakładki chcesz widzieć w menu poziomym. <strong>Limit zakładek to 7</strong>, razem z
      pierwszą. Pierwszej zakładki, która prowadzi do miejsca, w którym aktualnie się znajdujesz, nie można ani usunąć,
      ani przesunąć.
    </p>
    <DataTable
      label="Twoje zakładki"
      :columns="columns"
      :rows="rows(data.preferences.tabs)"
      :row-key="(row) => row.key"
      empty="Nie masz żadnych własnych zakładek."
    >
      <template #actions="{ row }">
        <div class="actions">
          <ActionButton :action="move" :input="{ tab: row.key, by: -1 }" variant="quiet small">W lewo</ActionButton>
          <ActionButton :action="move" :input="{ tab: row.key, by: 1 }" variant="quiet small">W prawo</ActionButton>
          <ActionButton :action="remove" :input="{ tab: row.key }" variant="danger small">Usuń</ActionButton>
        </div>
      </template>
    </DataTable>
    <ActionForm :action="add" :input="{ tab }" submit="Dodaj zakładkę" inline>
      <SelectField
        v-model="tab"
        name="tab"
        label="Nowa zakładka"
        placeholder="(wybierz)"
        :options="available(data.preferences.tabs)"
      />
    </ActionForm>
    <div class="actions">
      <ActionButton :action="restore" :input="undefined" variant="quiet">Przywróć domyślne zakładki</ActionButton>
    </div>
  </SettingsPage>
</template>
