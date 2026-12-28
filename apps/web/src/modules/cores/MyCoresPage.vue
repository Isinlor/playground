<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import {
  ActionButton,
  ActionForm,
  CheckField,
  type Column,
  DataTable,
  GamePage,
  PageSection,
  PlayerField,
} from '@/ui'
import CoreTabs from './CoreTabs.vue'
import content from './content.json'
import { ageLabel, type Core, coreLabel, GENDERS, statusLabel } from './labels'

const mine = useGameQuery((api) => api.cores.mine)
const selected = ref<number[]>([])
const recipient = ref<number | null>(null)
const onSuccess = () => {
  selected.value = []
}
const free = useAction((api) => api.cores.freeSelected, { onSuccess })
const movePen = useAction((api) => api.cores.movePen, { onSuccess })
const pass = useAction((api) => api.cores.pass, { onSuccess })

const pens = computed(() => {
  const cores = mine.data.value ?? []
  const main = cores.filter((core) => !core.separatePen)
  return [
    { title: 'Arena Zwykła', cores: main.filter((core) => core.arena === 'normal') },
    { title: 'Arena Magiczna', cores: main.filter((core) => core.arena === 'magic') },
    { title: 'Zagroda', cores: cores.filter((core) => core.separatePen) },
  ]
})
const columns: Column<Core>[] = [
  { key: 'select', label: '' },
  { key: 'name', label: 'Chowaniec', value: coreLabel, sortable: true },
  { key: 'status', label: 'Status', value: statusLabel, sortable: true },
  { key: 'gender', label: 'Płeć', value: (core) => GENDERS[core.gender], sortable: true },
  { key: 'attack', label: 'Atak', numeric: true, sortable: true },
  { key: 'defence', label: 'Obrona', numeric: true, sortable: true },
  { key: 'speed', label: 'Szybkość', numeric: true, sortable: true },
  { key: 'maxHp', label: 'Życie', numeric: true, sortable: true },
  { key: 'age', label: 'Wiek', value: ageLabel, sortable: true },
]
</script>

<template>
  <GamePage title="Moje chowańce" :query="mine">
    <CoreTabs />
    <p>{{ content.mine }}</p>
    <PageSection v-for="pen in pens" :key="pen.title" :title="pen.title">
      <DataTable :label="pen.title" :columns="columns" :rows="pen.cores" :row-key="(core) => core.id" empty="Nie ma tu żadnego chowańca.">
        <template #select="{ row }">
          <CheckField v-model="selected" :value="row.id"><span class="sr-only">Zaznacz: {{ coreLabel(row) }}</span></CheckField>
        </template>
        <template #name="{ row }"><RouterLink :to="`/chowance/moje/${row.id}`">{{ coreLabel(row) }}</RouterLink></template>
        <template #attack="{ row }">{{ formatDecimal(row.attack) }}</template>
        <template #defence="{ row }">{{ formatDecimal(row.defence) }}</template>
        <template #speed="{ row }">{{ formatDecimal(row.speed) }}</template>
        <template #maxHp="{ row }">{{ formatDecimal(row.maxHp) }}</template>
      </DataTable>
    </PageSection>
    <PageSection title="Zaznaczone chowańce">
      <p v-if="!selected.length" class="empty">Zaznacz chowańce na liście, żeby zrobić coś ze wszystkimi naraz.</p>
      <template v-else>
        <p>Zaznaczone: {{ selected.length }}</p>
        <div class="actions">
          <ActionButton variant="quiet" :action="movePen" :input="{ ids: selected, separate: true }">Przenieś do osobnej zagrody</ActionButton>
          <ActionButton variant="quiet" :action="movePen" :input="{ ids: selected, separate: false }">Przenieś do głównej zagrody</ActionButton>
          <ActionButton
            variant="danger"
            :action="free"
            :input="{ ids: selected }"
            confirm="Możesz uwolnić zaznaczone chowańce. Nie będziesz ich mógł potem odzyskać."
          >
            Uwolnij zaznaczone
          </ActionButton>
        </div>
        <ActionForm class="give" inline :action="pass" :input="{ ids: selected, playerId: recipient }" submit="Przekaż zaznaczone">
          <PlayerField v-model="recipient" name="playerId" label="Gracz" />
        </ActionForm>
      </template>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.give {
  margin-top: 1rem;
}
</style>
