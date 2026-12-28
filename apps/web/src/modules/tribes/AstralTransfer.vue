<script setup lang="ts">
import { ASTRAL, type AstralKind, astralLabel } from '@orodlin/shared'
import { computed, ref } from 'vue'
import type { GameAction } from '@/lib/query'
import { ActionForm, AmountField, PlayerField, SelectField } from '@/ui'

/** Przekazanie fragmentu, komponentu albo kompletnego planu: do klanu lub (z `toPlayer`) graczowi. */
const props = defineProps<{
  owned: {
    pieces: { kind: AstralKind; tier: number; piece: number; amount: number }[]
    plans: { kind: AstralKind; tier: number; amount: number }[]
  }
  // biome-ignore lint/suspicious/noExplicitAny: ten sam formularz służy darowiźnie i wydaniu
  pieceAction: GameAction<any>
  // biome-ignore lint/suspicious/noExplicitAny: jak wyżej
  planAction: GameAction<any>
  submit: string
  toPlayer?: boolean
}>()
const chosen = ref<string | null>(null)
const amount = ref<number | null>(null)
const playerId = ref<number | null>(null)

const entries = computed(() => [
  ...props.owned.plans.map(({ amount, ...key }) => ({
    id: `plan:${key.kind}:${key.tier}`,
    label: `${astralLabel(key.kind, key.tier)} × ${amount}`,
    group: 'Kompletne plany',
    max: amount,
    plan: true,
    key,
  })),
  ...props.owned.pieces.map(({ amount, ...key }) => ({
    id: `${key.kind}:${key.tier}:${key.piece}`,
    label: `${astralLabel(key.kind, key.tier, key.piece)} × ${amount}`,
    group: ASTRAL[key.kind].group,
    max: amount,
    plan: false,
    key,
  })),
])
const selected = computed(() => entries.value.find((entry) => entry.id === chosen.value))
const input = computed(() => ({
  ...(selected.value?.key ?? { kind: null, tier: null }),
  amount: amount.value,
  ...(props.toPlayer ? { playerId: playerId.value } : {}),
}))
</script>

<template>
  <p v-if="!entries.length" class="empty">Nie ma nic do przekazania.</p>
  <ActionForm
    v-else
    :action="selected?.plan ? planAction : pieceAction"
    :input="input"
    :submit="submit"
    @done="amount = null"
  >
    <SelectField
      v-model="chosen"
      name="kind"
      label="Element"
      :options="entries.map(({ id, label, group }) => ({ value: id, label, group }))"
      placeholder="Wybierz…"
    />
    <AmountField v-model="amount" name="amount" label="Ilość" :max="selected?.max" />
    <PlayerField v-if="toPlayer" v-model="playerId" name="playerId" label="Odbiorca" />
  </ActionForm>
</template>
