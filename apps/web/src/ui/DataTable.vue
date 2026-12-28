<script setup lang="ts" generic="Row extends object">
import { computed } from 'vue'

export interface Column<R> {
  key: string
  label: string
  /** Wartość do wyświetlenia i sortowania; domyślnie pole o nazwie `key`. */
  value?: (row: R) => string | number | null
  sortable?: boolean
  numeric?: boolean
}
export interface TableSort {
  key: string
  descending: boolean
}
/**
 * Tabela. Zawartość komórki można podmienić slotem o nazwie kolumny. Wiersze sortuje sama,
 * chyba że `remote`: wtedy tylko zgłasza wybór przez `v-model:sort`, a porządkuje serwer.
 * Na telefonie szeroka tabela zmienia się w karty z podpisanymi wartościami.
 */
const props = defineProps<{
  label: string
  columns: readonly Column<Row>[]
  rows: readonly Row[]
  rowKey: (row: Row) => string | number
  empty?: string
  remote?: boolean
  /** Karty na telefonie także przy czterech kolumnach lub mniej. */
  foldable?: boolean
}>()
defineSlots<{ [column: string]: (props: { row: Row; value: string | number | null }) => unknown }>()

const sort = defineModel<TableSort | null>('sort', { default: null })
const cellValue = (column: Column<Row>, row: Row): string | number | null =>
  column.value ? column.value(row) : ((row as Record<string, string | number | null>)[column.key] ?? null)
const collator = new Intl.Collator('pl', { numeric: true })
const sorted = computed(() => {
  const column = props.columns.find((c) => c.key === sort.value?.key)
  if (!column || props.remote) return props.rows
  const direction = sort.value?.descending ? -1 : 1
  return [...props.rows].sort((a, b) => {
    const [x, y] = [cellValue(column, a), cellValue(column, b)]
    return (
      direction * (typeof x === 'number' && typeof y === 'number' ? x - y : collator.compare(`${x}`, `${y}`))
    )
  })
})
function toggle(key: string) {
  sort.value = { key, descending: sort.value?.key === key && !sort.value.descending }
}
const ariaSort = (key: string) =>
  sort.value?.key !== key ? undefined : sort.value.descending ? 'descending' : 'ascending'
</script>

<template>
  <p v-if="!rows.length" class="empty">{{ empty ?? 'Nic tu nie ma.' }}</p>
  <div v-else class="table-wrap">
    <table class="table" :class="{ foldable: foldable || columns.length > 4 }" :aria-label="label">
      <thead>
        <tr>
          <th v-for="column in columns" :key="column.key" scope="col" :class="{ num: column.numeric, sortable: column.sortable }" :aria-sort="ariaSort(column.key)">
            <button v-if="column.sortable" type="button" @click="toggle(column.key)">{{ column.label }}</button>
            <template v-else>{{ column.label }}</template>
          </th>
        </tr>
      </thead>
      <tbody>
        <tr v-for="row in sorted" :key="rowKey(row)">
          <td v-for="column in columns" :key="column.key" :class="{ num: column.numeric }" :data-label="column.label">
            <slot :name="column.key" :row="row" :value="cellValue(column, row)">{{ cellValue(column, row) }}</slot>
          </td>
        </tr>
      </tbody>
    </table>
  </div>
</template>
