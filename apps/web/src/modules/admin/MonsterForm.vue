<script setup lang="ts">
import { LOCATION_LABELS } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { type GameAction, useAction } from '@/lib/query'
import type { Inputs, Outputs } from '@/lib/trpc'
import { ActionForm, AmountField, SelectField, TextAreaField, TextField } from '@/ui'

type Monster = Inputs['admin']['catalogue']['addMonster']
/** Bez `monster` formularz tworzy nowego potwora, a z nim zmienia istniejącego. */
const props = defineProps<{ monster?: Outputs['admin']['catalogue']['monster'] }>()

/** Wpisy potworów spoza okolic miast pojawiają się tylko w zdarzeniach. */
const NOWHERE = 'nowhere'
const HOMES = ['altara', 'ardulith', 'town3'] as const
type Home = (typeof HOMES)[number] | typeof NOWHERE
const HOME_OPTIONS: { value: Home; label: string }[] = [
  ...HOMES.map((home) => ({ value: home, label: LOCATION_LABELS[home] })),
  { value: NOWHERE, label: 'Nigdzie (tylko w zdarzeniach)' },
]
const NUMBERS = [
  { key: 'level', label: 'Poziom' },
  { key: 'hp', label: 'Punkty życia' },
  { key: 'agility', label: 'Zręczność', step: 0.5 },
  { key: 'strength', label: 'Siła', step: 0.5 },
  { key: 'speed', label: 'Szybkość', step: 0.5 },
  { key: 'endurance', label: 'Wytrzymałość', step: 0.5 },
  { key: 'goldMin', label: 'Minimum złota' },
  { key: 'goldMax', label: 'Maksimum złota' },
  { key: 'expMin', label: 'Minimum doświadczenia' },
  { key: 'expMax', label: 'Maksimum doświadczenia' },
] as const
type Trait = (typeof NUMBERS)[number]['key']

const add = useAction((api) => api.admin.catalogue.addMonster)
const edit = useAction((api) => api.admin.catalogue.editMonster)

const name = ref('')
const description = ref('')
const home = ref<Home | null>('altara')
const traits = ref({} as Record<Trait, number | null>)
function load() {
  const { monster } = props
  name.value = monster?.name ?? ''
  description.value = monster?.description ?? ''
  home.value = monster ? ((monster.location as Home | null) ?? NOWHERE) : 'altara'
  for (const { key } of NUMBERS) traits.value[key] = monster?.[key] ?? null
}
load()

const input = computed(() => ({
  ...traits.value,
  name: name.value,
  description: description.value,
  location: home.value === NOWHERE ? null : home.value,
}))
/** Dodawanie i edycja mają te same pola; różnią się tylko tym, dokąd trafiają. */
const save: GameAction<Monster> = {
  run: (monster) => (props.monster ? edit.run({ id: props.monster.id, ...monster }) : add.run(monster)),
  get pending() {
    return add.pending || edit.pending
  },
  get error() {
    return props.monster ? edit.error : add.error
  },
}
</script>

<template>
  <ActionForm
    :action="save"
    :input="input"
    :submit="monster ? 'Zapisz zmiany' : 'Dodaj potwora'"
    @done="monster || load()"
  >
    <TextField v-model="name" name="name" label="Nazwa" :maxlength="60" />
    <div class="traits">
      <AmountField v-for="{ key, label, ...field } in NUMBERS" :key="key" v-model="traits[key]" :name="key" :label="label" v-bind="field" />
    </div>
    <SelectField v-model="home" name="location" label="Okolica" :options="HOME_OPTIONS" />
    <TextAreaField v-model="description" name="description" label="Opis" :rows="4" :maxlength="10000" />
  </ActionForm>
</template>

<style scoped>
.traits {
  display: grid;
  grid-template-columns: repeat(auto-fill, minmax(11rem, 1fr));
  gap: 0.75rem;
}
</style>
