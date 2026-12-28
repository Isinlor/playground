<script setup lang="ts">
import {
  ARMY_GOLD_PER_MERCENARY,
  ARMY_MISSIONS,
  type ArmyMission,
  armySize,
  formatNumber,
} from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, RadioField, ResourceAmount, SelectField, StatList, TextField } from '@/ui'
import TribePage from './TribePage.vue'

const muster = useGameQuery((api) => api.tribes.headquarters.muster)
const mercenaries = ref<number | null>(null)
const name = ref('')
const password = ref('')
const targetTribeId = ref<number | null>(null)
const mission = ref<ArmyMission | null>('attack')
const create = useAction((api) => api.tribes.headquarters.createArmy, {
  onSuccess: () => {
    mercenaries.value = null
    name.value = ''
    password.value = ''
  },
})
const size = computed(() => armySize(mercenaries.value || 1))
const MISSIONS = Object.entries(ARMY_MISSIONS).map(([value, label]) => ({
  value: value as ArmyMission,
  label,
}))
</script>

<template>
  <TribePage v-slot="{ data }" title="Nowa armia" :query="muster">
    <StatList
      label="Wolne siły"
      :items="[
        { label: 'Wolni dowódcy', value: data.freeGenerals },
        { label: 'Wolni najemnicy', value: formatNumber(data.freeMercenaries) },
        { label: 'Broń w magazynie', value: formatNumber(data.weapons) },
      ]"
    />
    <ActionForm
      :action="create"
      :input="{ mercenaries, name, password, targetTribeId, mission }"
      submit="Wyślij armię"
    >
      <AmountField
        v-model="mercenaries"
        name="mercenaries"
        label="Ilość najemników"
        :max="Math.min(data.freeMercenaries, data.weapons)"
      />
      <TextField
        v-model="name"
        name="name"
        label="Nazwa armii"
        hint="Widoczna w podsumowaniach bitew."
        :maxlength="40"
      />
      <TextField
        v-model="password"
        name="password"
        label="Hasło"
        hint="Tylko jeśli chcesz zaatakować w sojuszu z jakimś klanem."
        :maxlength="60"
      />
      <SelectField
        v-model="targetTribeId"
        name="targetTribeId"
        label="Cel misji"
        :options="data.targets.map((tribe) => ({ value: tribe.id, label: tribe.name }))"
        placeholder="Wybierz…"
      />
      <RadioField v-model="mission" label="Typ misji" :options="MISSIONS" />
      <p class="actions">
        Koszt wyprawy:
        <ResourceAmount resource="gold" :amount="ARMY_GOLD_PER_MERCENARY * (mercenaries || 1)" />
        <ResourceAmount resource="mithril" :amount="size.mithril" />
      </p>
      <p class="muted">
        Możesz powiadomić przywódcę sojuszniczego klanu o nazwie i haśle, dzięki czemu jego armia będzie mogła wesprzeć
        działania Twojej armii.
      </p>
    </ActionForm>
  </TribePage>
</template>
