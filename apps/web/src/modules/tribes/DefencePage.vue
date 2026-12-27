<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { DataTable } from '@/ui'
import TribePage from './TribePage.vue'

type Defence = Outputs['tribes']['headquarters']['defence']
const defence = useGameQuery((api) => api.tribes.headquarters.defence)

const GEAR = [
  { type: 'weapon', label: 'Broń' },
  { type: 'shield', label: 'Tarcze' },
  { type: 'armor', label: 'Pancerze' },
  { type: 'legs', label: 'Nagolenniki' },
  { type: 'helmet', label: 'Hełmy' },
] as const
const pieces = (count: number) => `sztuk ${formatNumber(count)}`
const rows = (data: Defence) => [
  {
    group: 'Siły klanowe',
    name: `Skoszarowani klanowicze (${data.members.count})`,
    attack: formatNumber(data.members.attack),
    defence: formatNumber(data.members.defence),
  },
  {
    group: 'Siły klanowe',
    name: `Najemnicy zdolni do walki (${formatNumber(data.mercenaries.count)})`,
    attack: '',
    defence: '',
  },
  ...GEAR.map(({ type, label }) => {
    const { count, power } = data.mercenaries.equipment[type]
    return {
      group: 'Siły klanowe',
      name: `${label}, ${pieces(count)}`,
      attack: type === 'weapon' ? formatNumber(power) : '',
      defence: type === 'weapon' ? '' : formatNumber(power),
    }
  }),
  ...(data.allies.length
    ? data.allies.map((ally) => ({
        group: 'Siły sprzymierzone',
        name: `${ally.name} (${ally.tribe.name})`,
        attack: formatNumber(ally.attack),
        defence: formatNumber(ally.defence),
      }))
    : [{ group: 'Siły sprzymierzone', name: 'Brak stacjonujących armii', attack: '', defence: '' }]),
  ...[
    { name: 'Budynki obronne', percent: data.bonus.fort },
    { name: 'Obwarowania', percent: data.bonus.walls },
    { name: 'Wieże obronne', percent: data.bonus.towers },
    { name: 'Inne fortyfikacje', percent: data.bonus.moat },
  ].map(({ name, percent }) => ({ group: 'Budynki klanowe', name, attack: '', defence: `+${percent}%` })),
  {
    group: 'Suma',
    name: 'Razem',
    attack: formatNumber(data.total.attack),
    defence: formatNumber(data.total.defence),
  },
]
</script>

<template>
  <TribePage v-slot="{ data }" title="Obronność klanu" :query="defence">
    <p>
      Poniższa lista przedstawia obronność Twojego klanu, czyli wszystkie siły, jakie liczyłyby się, gdyby klan właśnie
      został zaatakowany. Działające armie nie są tu uwzględnione - szukaj ich na kolejnej zakładce.
    </p>
    <DataTable
      label="Obronność klanu"
      :columns="[
        { key: 'group', label: 'Rodzaj' },
        { key: 'name', label: 'Element' },
        { key: 'attack', label: 'Modyf. ataku', numeric: true },
        { key: 'defence', label: 'Modyf. obrony', numeric: true },
      ]"
      :rows="rows(data)"
      :row-key="(row) => row.group + row.name"
    />
  </TribePage>
</template>
