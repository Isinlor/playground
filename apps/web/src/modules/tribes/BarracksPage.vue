<script setup lang="ts">
import { CLASS_LABELS, formatNumber } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, CheckField, DataTable, PlayerLink } from '@/ui'
import TribePage from './TribePage.vue'

const barracks = useGameQuery((api) => api.tribes.barracks.overview)
const chosen = ref<number[]>([])
const add = useAction((api) => api.tribes.barracks.add, { onSuccess: () => (chosen.value = []) })
const remove = useAction((api) => api.tribes.barracks.remove, { onSuccess: () => (chosen.value = []) })
const ids = computed(() => (barracks.data.value?.members ?? []).map((member) => member.id))
const occupied = computed(
  () => (barracks.data.value?.members ?? []).filter((member) => member.inBarracks).length,
)
</script>

<template>
  <TribePage v-slot="{ data }" title="Koszary" :query="barracks">
    <p>
      Poniżej znajduje się lista członków Twojego klanu z uwzględnieniem ich przydatności w walce klanowej. Skoszarowany
      klanowicz bierze udział w obronie klanu i wspiera jego wyprawy wojenne.
    </p>
    <p>Zajęte miejsca: <strong>{{ occupied }}</strong> z {{ data.places }}.</p>
    <div v-if="data.canManage" class="actions">
      <button type="button" class="btn quiet small" @click="chosen = [...ids]">Zaznacz wszystkie</button>
      <button type="button" class="btn quiet small" @click="chosen = []">Odznacz wszystkie</button>
      <button type="button" class="btn quiet small" @click="chosen = ids.filter((id) => !chosen.includes(id))">
        Odwróć zaznaczenie
      </button>
    </div>
    <DataTable
      label="Klanowicze"
      :columns="[
        ...(data.canManage ? [{ key: 'chosen', label: '', value: () => null }] : []),
        { key: 'name', label: 'Imię', value: (row) => row.player.name, sortable: true },
        { key: 'inBarracks', label: 'Skoszarowany', value: (row) => (row.inBarracks ? 'tak' : 'nie'), sortable: true },
        { key: 'class', label: 'Klasa', value: (row) => (row.class ? CLASS_LABELS[row.class] : ''), sortable: true },
        { key: 'level', label: 'Poziom', numeric: true, sortable: true },
        { key: 'attack', label: 'Atak', numeric: true, sortable: true },
        { key: 'defence', label: 'Obrona', numeric: true, sortable: true },
      ]"
      :rows="data.members"
      :row-key="(row) => row.id"
    >
      <template #chosen="{ row }">
        <CheckField v-model="chosen" :value="row.id"><span class="sr-only">{{ row.player.name }}</span></CheckField>
      </template>
      <template #name="{ row }"><PlayerLink :player="row.player" /></template>
      <template #attack="{ row }">{{ formatNumber(row.attack) }}</template>
      <template #defence="{ row }">{{ formatNumber(row.defence) }}</template>
    </DataTable>
    <div v-if="data.canManage" class="actions">
      Zaznaczonych:
      <ActionButton :action="add" :input="{ playerIds: chosen }">Skoszaruj</ActionButton>
      <ActionButton :action="remove" :input="{ playerIds: chosen }" variant="quiet">Usuń z koszar</ActionButton>
    </div>
  </TribePage>
</template>
