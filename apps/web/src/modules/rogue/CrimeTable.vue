<script lang="ts">
export interface Crime {
  /** Wyróżnia wiersz; po nim strona rozpoznaje, którą akcję pokazać. */
  key: string
  label: string
  chance: string
  energy: number
  /** Dlaczego teraz się nie uda; null, gdy droga wolna. */
  refusal: string | null
}
</script>

<script setup lang="ts" generic="T extends Crime">
import { formatDecimal } from '@orodlin/shared'
import { type Column, DataTable, PageSection } from '@/ui'

/** Lista przestępstw z szansami; slot `act` dostarcza przyciski tych, których można się dopuścić. */
defineProps<{ crimes: T[] }>()
defineSlots<{ act(props: { crime: T }): unknown; default(): unknown }>()
const columns: Column<T>[] = [
  { key: 'label', label: 'Przestępstwo', value: ({ label }) => label },
  { key: 'chance', label: 'Szansa', value: ({ chance }) => chance },
  { key: 'energy', label: 'Energia', value: ({ energy }) => formatDecimal(energy), numeric: true },
  { key: 'act', label: 'Działanie', value: () => null },
]
</script>

<template>
  <PageSection v-if="crimes.length" title="Łotrzykowskie sztuczki">
    <DataTable label="Łotrzykowskie sztuczki" :columns="columns" :rows="crimes" :row-key="({ key }) => key">
      <template #act="{ row }">
        <span v-if="row.refusal" class="muted">{{ row.refusal }}</span>
        <div v-else class="stack"><slot name="act" :crime="row" /></div>
      </template>
    </DataTable>
    <slot />
  </PageSection>
</template>

<style scoped>
.stack {
  justify-items: start;
  margin: 0;
}
</style>
