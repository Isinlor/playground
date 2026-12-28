<script setup lang="ts">
import { RESOURCE_LABELS, RESOURCES, type Resource } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, AmountField, PageSection, PlayerField, SelectField, TextField } from '@/ui'
import StaffPage from './StaffPage.vue'

const addReputation = useAction((api) => api.admin.accounts.addReputation)
const donate = useAction((api) => api.admin.accounts.donate)

const noMerit = () => ({ playerId: null as number | null, points: '', reason: '' })
const merit = ref(noMerit())
/** Punkty mogą być ujemne, a tego `AmountField` nie przyjmuje. */
const signed = (text: string) => (/^-?\d+$/.test(text.trim()) ? Number(text) : null)

type Gift = Resource | 'gold' | 'bank' | 'mapPieces'
const GIFTS: { value: Gift; label: string; group: string }[] = [
  { value: 'gold', label: 'Złoto w sakiewce', group: 'Majątek' },
  { value: 'bank', label: 'Złoto w skarbcu', group: 'Majątek' },
  { value: 'mapPieces', label: 'Fragmenty mapy skarbu', group: 'Majątek' },
  ...RESOURCES.map((resource) => ({ value: resource, label: RESOURCE_LABELS[resource], group: 'Surowce' })),
]
const noGift = () => ({
  playerId: null as number | null,
  gift: 'gold' as Gift | null,
  amount: null as number | null,
})
const gift = ref(noGift())
</script>

<template>
  <StaffPage title="Reputacja i dotacje" :can="['adminStuff']">
    <div class="columns">
      <PageSection title="Przyznaj reputację">
        <ActionForm
          :action="addReputation"
          :input="{ ...merit, points: signed(merit.points) }"
          submit="Przyznaj"
          @done="merit = noMerit()"
        >
          <PlayerField v-model="merit.playerId" name="playerId" label="Gracz" />
          <TextField v-model="merit.points" name="points" label="Liczba punktów" hint="Liczba ujemna odbiera reputację" />
          <TextField v-model="merit.reason" name="reason" label="Rodzaj zasługi" :maxlength="250" />
        </ActionForm>
      </PageSection>
      <PageSection title="Dotuj użytkownika">
        <ActionForm :action="donate" :input="gift" submit="Dotuj" @done="gift = noGift()">
          <PlayerField v-model="gift.playerId" name="playerId" label="Gracz" />
          <SelectField v-model="gift.gift" name="gift" label="Co" :options="GIFTS" />
          <AmountField v-model="gift.amount" name="amount" label="Ilość" />
        </ActionForm>
      </PageSection>
    </div>
  </StaffPage>
</template>
