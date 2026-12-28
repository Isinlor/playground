<script setup lang="ts">
import type { Permission } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionButton, CheckField, type Column, DataTable, PageSection } from '@/ui'
import labels from './permissions.json'

const PERMISSION_LABELS: Record<Permission, string> = labels
const props = defineProps<{
  roleId: number
  entries: readonly { permission: Permission; allowed: boolean }[]
  editable: boolean
}>()
const set = useAction((api) => api.admin.roles.setPermissions)
const chosen = ref<Permission[]>([])

interface Row {
  permission: Permission
  label: string
  state: string
}
const rows = computed<Row[]>(() =>
  (Object.keys(PERMISSION_LABELS) as Permission[]).map((permission) => {
    const entry = props.entries.find((one) => one.permission === permission)
    const state = entry ? (entry.allowed ? 'Dozwolone' : 'Zabronione') : 'Nie ustawione'
    return { permission, label: PERMISSION_LABELS[permission], state }
  }),
)
const columns = computed<Column<Row>[]>(() => [
  ...(props.editable ? [{ key: 'check', label: '' }] : []),
  { key: 'label', label: 'Uprawnienie', sortable: true },
  { key: 'permission', label: 'Nazwa', sortable: true },
  { key: 'state', label: 'Stan', sortable: true },
])
const CHANGES = [
  { allowed: true, label: 'Dozwól' },
  { allowed: false, label: 'Zabroń' },
  { allowed: null, label: 'Nie precyzuj' },
]
</script>

<template>
  <PageSection title="Uprawnienia">
    <p>
      Gracz ma uprawnienie, jeśli daje mu je któraś z jego rang, a żadna inna go nie zabrania.
    </p>
    <DataTable foldable label="Uprawnienia" :columns="columns" :rows="rows" :row-key="(row) => row.permission">
      <template #check="{ row }">
        <CheckField v-model="chosen" :value="row.permission">
          <span class="visually-hidden">Zaznacz: {{ row.label }}</span>
        </CheckField>
      </template>
      <template #state="{ row }"><span class="nowrap">{{ row.state }}</span></template>
    </DataTable>
    <div v-if="editable" class="actions">
      <ActionButton
        v-for="change in CHANGES"
        :key="change.label"
        :action="set"
        :input="{ roleId, permissions: chosen, allowed: change.allowed }"
        :disabled="!chosen.length"
        variant="quiet"
        @done="chosen = []"
      >
        {{ change.label }}
      </ActionButton>
    </div>
  </PageSection>
</template>

<style scoped>
.nowrap {
  white-space: nowrap;
}
</style>
