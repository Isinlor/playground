<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionForm, AmountField, CheckField, PageSection, SelectField, TextField } from '@/ui'

type Settings = Outputs['quests']['settings']
const props = defineProps<{ quest: Settings['quests'][number]; places: Settings['places'] }>()
const emit = defineEmits<{ close: [] }>()

const save = useAction((api) => api.quests.saveSettings)
const enabled = ref(props.quest.enabled)
const place = ref<typeof props.quest.place | null>(props.quest.place)
const chance = ref<number | null>(props.quest.chance)
const day = ref(props.quest.day ?? '')
</script>

<template>
  <PageSection :title="quest.title">
    <ActionForm
      :action="save"
      :input="{ quest: quest.id, enabled, place, chance, day: day || null }"
      submit="Zapisz"
      @done="emit('close')"
    >
      <CheckField v-model="enabled" label="Zadanie jest włączone" />
      <SelectField v-model="place" name="place" label="Gdzie się zaczyna" :options="places" />
      <AmountField v-model="chance" name="chance" label="Szansa w procentach" />
      <TextField
        v-model="day"
        name="day"
        label="Tylko tego dnia roku"
        hint="Miesiąc i dzień, np. 12-06. Puste pole oznacza każdy dzień."
        :maxlength="5"
      />
      <template #extra><button type="button" class="btn quiet" @click="emit('close')">Anuluj</button></template>
    </ActionForm>
  </PageSection>
</template>
