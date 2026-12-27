<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  ActionForm,
  type Column,
  DataTable,
  GamePage,
  PageSection,
  PlayerLink,
  SelectField,
} from '@/ui'
import CoreTabs from './CoreTabs.vue'
import content from './content.json'
import FightReport from './FightReport.vue'
import { ARENAS, type Arena, coreOption } from './labels'

const props = defineProps<{ kind: Arena }>()
type ArenaData = Outputs['cores']['arena']
type Opponent = ArenaData['opponents'][number]
type Crimes = NonNullable<ArenaData['crimes']>[number]

const arena = useGameQuery(
  (api) => api.cores.arena,
  () => ({ arena: props.kind }),
)
const coreId = ref<number | null>(null)
const opponentId = ref<number | null>(null)
const report = ref<Outputs['cores']['fight']['report'] | null>(null)
const fight = useAction((api) => api.cores.fight, {
  onSuccess: (result) => (report.value = result.report),
})
const spy = useAction((api) => api.cores.spy)
const assassinate = useAction((api) => api.cores.assassinate)

const crimes = computed(
  () => new Map<number, Crimes>(arena.data.value?.crimes?.map((options) => [options.coreId, options])),
)
const affordable = (option?: { energy: number }) =>
  option !== undefined && option.energy <= (arena.data.value?.energy ?? 0)
const targets: Column<Opponent>[] = [
  { key: 'label', label: 'Chowaniec', sortable: true },
  { key: 'owner', label: 'Właściciel', value: (core) => core.owner.name, sortable: true },
  { key: 'spy', label: 'Wywiad' },
  { key: 'assassinate', label: 'Skrytobójstwo' },
]
</script>

<template>
  <GamePage v-slot="{ data }" :title="ARENAS[kind].label" :query="arena">
    <CoreTabs />
    <p>{{ content.arena[kind] }}</p>
    <FightReport v-if="report" :report="report" />
    <PageSection title="Walka">
      <p v-if="!data.mine.length" class="empty">Nie masz chowańców zapisanych na tę arenę.</p>
      <p v-else-if="!data.opponents.length" class="empty">Nie ma żadnych przeciwników na tej arenie.</p>
      <template v-else>
        <p>Każda walka kosztuje Cię {{ formatDecimal(data.fightEnergy) }} energii.</p>
        <ActionForm :action="fight" :input="{ coreId, opponentId }" submit="Walcz" :disabled="!coreId || !opponentId">
          <SelectField v-model="coreId" name="coreId" label="Wybierz swojego chowańca do walki" placeholder="Wybierz…" :options="data.mine.map(coreOption)" />
          <SelectField
            v-model="opponentId"
            name="opponentId"
            label="Wybierz przeciwnika"
            placeholder="Wybierz…"
            :options="data.opponents.map((core) => ({ value: core.id, label: `${core.label}, właściciel: ${core.owner.name} (${core.owner.id})` }))"
          />
        </ActionForm>
      </template>
    </PageSection>
    <PageSection v-if="data.crimes" title="Zakamarki areny">
      <p>Lista chowańców, które można szpiegować lub w skrytości pozbawić życia:</p>
      <DataTable label="Cele łotrzyka" :columns="targets" :rows="data.opponents" :row-key="(core) => core.id" empty="Nie ma tu żadnych celów.">
        <template #owner="{ row }"><PlayerLink :player="row.owner" /></template>
        <template #spy="{ row }">
          <ActionButton v-if="affordable(crimes.get(row.id)?.espionage)" variant="quiet small" :action="spy" :input="{ id: row.id }">
            Szpieguj ({{ crimes.get(row.id)?.espionage.chance }})
          </ActionButton>
        </template>
        <template #assassinate="{ row }">
          <ActionButton
            v-if="affordable(crimes.get(row.id)?.assassination)"
            variant="danger small"
            :action="assassinate"
            :input="{ id: row.id }"
            confirm="Czy na pewno chcesz dokonać skrytobójstwa?"
          >
            Zabij ({{ crimes.get(row.id)?.assassination.chance }})
          </ActionButton>
        </template>
      </DataTable>
    </PageSection>
  </GamePage>
</template>
