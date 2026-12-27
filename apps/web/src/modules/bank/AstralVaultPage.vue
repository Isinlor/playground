<script setup lang="ts">
import {
  ASTRAL,
  ASTRAL_COMPONENT_KINDS,
  ASTRAL_PLAN_KINDS,
  type AstralKind,
  type AstralPlanKind,
  astralLabel,
} from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import {
  ActionButton,
  ActionForm,
  AmountField,
  DataTable,
  GamePage,
  PageSection,
  PlayerField,
  SelectField,
} from '@/ui'
import BankTabs from './BankTabs.vue'

const vault = useGameQuery((api) => api.bank.astral)
const merge = useAction((api) => api.bank.mergeAstral)
const send = useAction((api) => api.bank.sendAstral, { onSuccess: () => (amount.value = null) })

const chosen = ref<string | null>(null)
const amount = ref<number | null>(null)
const playerId = ref<number | null>(null)

const pieces = computed(() => vault.data.value?.pieces ?? [])
const keyOf = (piece: { kind: AstralKind; tier: number; piece: number }) =>
  `${piece.kind}:${piece.tier}:${piece.piece}`
const options = computed(() =>
  pieces.value.map((piece) => ({
    value: keyOf(piece),
    label: `${astralLabel(piece.kind, piece.tier, piece.piece)} × ${piece.amount}`,
    group: ASTRAL[piece.kind].group,
  })),
)
const selected = computed(() => pieces.value.find((piece) => keyOf(piece) === chosen.value))
const input = computed(() => ({
  playerId: playerId.value,
  amount: amount.value,
  kind: selected.value?.kind ?? null,
  tier: selected.value?.tier ?? null,
  piece: selected.value?.piece ?? 0,
}))

interface PlanRow {
  kind: AstralPlanKind
  tier: number
  name: string
  found: number
  needed: number
  complete: number
}
const plans = computed<PlanRow[]>(() =>
  ASTRAL_PLAN_KINDS.flatMap((kind) =>
    ASTRAL[kind].names.map((_, tier) => ({
      kind,
      tier,
      name: astralLabel(kind, tier),
      found: pieces.value.filter((piece) => piece.kind === kind && piece.tier === tier).length,
      needed: ASTRAL[kind].pieces,
      complete: vault.data.value?.plans.find((plan) => plan.kind === kind && plan.tier === tier)?.amount ?? 0,
    })),
  ),
)
const components = computed(() =>
  pieces.value.filter((piece) => (ASTRAL_COMPONENT_KINDS as readonly string[]).includes(piece.kind)),
)
</script>

<template>
  <GamePage title="Astralny skarbiec" :query="vault">
    <BankTabs />
    <PageSection title="Plany, mapy i przepisy">
      <DataTable
        label="Plany, mapy i przepisy"
        :columns="[
          { key: 'name', label: 'Nazwa', sortable: true },
          { key: 'found', label: 'Fragmenty', numeric: true, sortable: true },
          { key: 'complete', label: 'Kompletne', numeric: true, sortable: true },
          { key: 'merge', label: '' },
        ]"
        :rows="plans"
        :row-key="(row) => `${row.kind}${row.tier}`"
      >
        <template #found="{ row }">{{ row.found }} / {{ row.needed }}</template>
        <template #merge="{ row }">
          <ActionButton v-if="row.found === row.needed" variant="small" :action="merge" :input="{ kind: row.kind, tier: row.tier }">
            Połącz
          </ActionButton>
        </template>
      </DataTable>
    </PageSection>
    <PageSection title="Komponenty">
      <DataTable
        label="Komponenty"
        :columns="[
          { key: 'name', label: 'Nazwa', value: (row) => astralLabel(row.kind, row.tier), sortable: true },
          { key: 'amount', label: 'Ilość', numeric: true, sortable: true },
        ]"
        :rows="components"
        :row-key="keyOf"
        empty="Nie masz żadnych komponentów."
      />
    </PageSection>
    <PageSection title="Przekaż element">
      <p v-if="!options.length" class="empty">Nie masz nic do przekazania.</p>
      <ActionForm v-else :action="send" :input="input" submit="Przekaż">
        <SelectField v-model="chosen" name="kind" label="Element" :options="options" placeholder="Wybierz…" />
        <AmountField v-model="amount" name="amount" label="Ilość" :max="selected?.amount" />
        <PlayerField v-model="playerId" name="playerId" label="Odbiorca" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>
