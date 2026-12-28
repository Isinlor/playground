<script setup lang="ts">
import { ARMY_MISSIONS, ARMY_STATUS_LABELS, formatNumber } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, DataTable, StatList } from '@/ui'
import TribePage from './TribePage.vue'

const armies = useGameQuery((api) => api.tribes.headquarters.armies, undefined, { refetchInterval: 60_000 })
const attack = useAction((api) => api.tribes.headquarters.attack)
const retreat = useAction((api) => api.tribes.headquarters.retreat)
</script>

<template>
  <TribePage v-slot="{ data }" title="Operacje wojskowe" :query="armies">
    <p>
      Poniżej znajduje się spis wszystkich operujących armii Twojego klanu, jak również armii klanów, z którymi
      współpracuje Twój klan.
    </p>
    <p v-if="!data.length" class="empty">Nie ma żadnych aktualnie operujących armii.</p>
    <article v-for="army in data" :key="army.id" class="card" :aria-label="`Armia: ${army.name}`">
      <h2>{{ army.name }}</h2>
      <StatList
        :label="`Armia: ${army.name}`"
        :items="[
          { label: 'Status', value: ARMY_STATUS_LABELS[army.status] },
          ...(army.status === 'travelling' || army.status === 'returning'
            ? [{ label: 'Na miejscu', value: formatDateTime(army.arrivesAt) }]
            : []),
          { label: 'Typ misji', value: ARMY_MISSIONS[army.mission] },
          { key: 'target', label: 'Cel misji', value: army.target.name },
          { label: 'Hasło', value: army.password },
          { label: 'Najemnicy', value: `${formatNumber(army.mercenaries)} (${army.size})` },
          { label: 'Atak', value: formatNumber(army.attack) },
          { label: 'Obrona', value: formatNumber(army.defence) },
        ]"
      >
        <template #target><RouterLink :to="`/klany/${army.target.id}`">{{ army.target.name }}</RouterLink></template>
      </StatList>
      <template v-if="army.allies.length">
        <h3>Armie sprzymierzone</h3>
        <DataTable
          label="Armie sprzymierzone"
          :columns="[
            { key: 'name', label: 'Nazwa armii' },
            { key: 'status', label: 'Status', value: (ally) => ARMY_STATUS_LABELS[ally.status] },
            { key: 'size', label: 'Wielkość' },
            { key: 'attack', label: 'Atak', numeric: true },
            { key: 'defence', label: 'Obrona', numeric: true },
          ]"
          :rows="army.allies"
          :row-key="(ally) => ally.id"
        />
        <p>
          Razem na miejscu: {{ formatNumber(army.joined.mercenaries) }} najemników, atak
          {{ formatNumber(army.joined.attack) }}, obrona {{ formatNumber(army.joined.defence) }}.
        </p>
      </template>
      <div class="actions">
        <ActionButton
          v-if="army.canAttack"
          :action="attack"
          :input="{ armyId: army.id }"
          :confirm="`Zaatakować klan ${army.target.name}?`"
        >
          Zaatakuj
        </ActionButton>
        <ActionButton
          v-if="army.status !== 'returning'"
          :action="retreat"
          :input="{ armyId: army.id }"
          variant="quiet"
          confirm="Wycofać tę armię?"
        >
          Wycofaj
        </ActionButton>
      </div>
    </article>
  </TribePage>
</template>

<style scoped>
article {
  margin-bottom: 1rem;
}
</style>
