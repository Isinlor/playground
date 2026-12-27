<script setup lang="ts">
import { formatDecimal, formatNumber } from '@orodlin/shared'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, DataTable, GamePage, PageSection, RichText, TabBar } from '@/ui'
import content from './content.json'

withDefaults(defineProps<{ wares?: 'spells' | 'capes' | 'staffs' }>(), { wares: 'spells' })
type Tower = Outputs['magic']['tower']['overview']
type Spell = Tower['spells'][number]

const tower = useGameQuery((api) => api.magic.tower.overview)
const buySpell = useAction((api) => api.magic.tower.buySpell)
const buyItem = useAction((api) => api.magic.tower.buyItem)
const intros: Partial<Record<string, string>> = content.tower

const TABS = [
  { to: '/magiczna-wieza', label: 'Czary' },
  { to: '/magiczna-wieza/szaty', label: 'Szaty' },
  { to: '/magiczna-wieza/rozdzki', label: 'Różdżki' },
]
const effectOf = (spell: Spell): string =>
  spell.effect ?? `+${formatDecimal(spell.power)} x ${spell.kind === 'battle' ? 'Int obrażeń' : 'SW obrony'}`

const columns = (price: string, level: string) => [
  { key: 'name', label: 'Nazwa', sortable: true },
  { key: 'power', label: 'Siła' },
  { key: price, label: 'Cena', numeric: true, sortable: true },
  { key: level, label: 'Wymagany poziom', numeric: true, sortable: true },
  { key: 'buy', label: '' },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Magiczna wieża" :query="tower">
    <RichText :source="intros[data.town] ?? ''" />
    <TabBar label="Towary" :tabs="TABS" />
    <PageSection v-if="wares === 'spells'" title="Kup czary">
      <DataTable
        label="Czary"
        :columns="columns('price', 'level')"
        :rows="data.spells"
        :row-key="(row) => row.id"
      >
        <template #power="{ row }">{{ effectOf(row) }}</template>
        <template #price="{ row }">{{ formatNumber(row.price) }}</template>
        <template #buy="{ row }">
          <span v-if="row.known" class="badge">masz</span>
          <ActionButton v-else variant="small" :action="buySpell" :input="{ id: row.id }">Kup</ActionButton>
        </template>
      </DataTable>
    </PageSection>
    <PageSection v-else-if="wares === 'capes'" title="Kup szaty">
      <DataTable
        label="Szaty"
        :columns="columns('value', 'minLevel')"
        :rows="data.capes"
        :row-key="(row) => row.id"
      >
        <template #power="{ row }">+{{ row.power }}% many</template>
        <template #value="{ row }">{{ formatNumber(row.value) }}</template>
        <template #buy="{ row }">
          <ActionButton variant="small" :action="buyItem" :input="{ id: row.id }">Kup</ActionButton>
        </template>
      </DataTable>
    </PageSection>
    <PageSection v-else title="Kup różdżki">
      <DataTable
        label="Różdżki"
        :columns="columns('value', 'minLevel')"
        :rows="data.staffs"
        :row-key="(row) => row.id"
      >
        <template #power="{ row }">{{ formatNumber(row.minPower) }} - {{ formatNumber(row.maxPower) }}</template>
        <template #value="{ row }">{{ formatNumber(row.value) }}</template>
        <template #buy="{ row }">
          <ActionButton variant="small" :action="buyItem" :input="{ id: row.id }">Kup</ActionButton>
        </template>
      </DataTable>
    </PageSection>
  </GamePage>
</template>
