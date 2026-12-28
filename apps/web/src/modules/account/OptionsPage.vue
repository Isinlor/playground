<script setup lang="ts">
import { reactive } from 'vue'
import { useMe } from '@/lib/me'
import { useAction } from '@/lib/query'
import { ActionForm, CheckField, PageSection } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const { me } = useMe()
const { logAttacks, logDefences, graphBars, tooltips, notifyLog, notifyMail, showDescription } =
  me.value!.preferences
const options = reactive({
  logAttacks,
  logDefences,
  graphBars,
  tooltips,
  notifyLog,
  notifyMail,
  showDescription,
})
const save = useAction((api) => api.account.saveOptions)

const GROUPS = [
  {
    title: 'Walki',
    items: [
      { key: 'logAttacks', label: 'Wysyłanie przebiegu walki na pocztę, jeśli atakujesz' },
      { key: 'logDefences', label: 'Wysyłanie przebiegu walki na pocztę, jeśli jesteś atakowany' },
    ],
  },
  {
    title: 'Wygląd',
    items: [
      { key: 'graphBars', label: 'Wyświetlanie graficznych pasków życia, many i doświadczenia' },
      { key: 'tooltips', label: 'Wyświetlanie dymków po wskazaniu myszką osoby na liście graczy' },
      { key: 'showDescription', label: 'Opis ekwipunku postaci pod awatarem' },
    ],
  },
  {
    title: 'Powiadomienia',
    items: [
      { key: 'notifyLog', label: 'Wyskakujące powiadomienia o wpisach do dziennika' },
      { key: 'notifyMail', label: 'Wyskakujące powiadomienia o poczcie' },
    ],
  },
] as const
</script>

<template>
  <SettingsPage title="Dodatkowe opcje">
    <p>Tutaj możesz ustawić dodatkowe opcje Twojego konta.</p>
    <ActionForm :action="save" :input="options" submit="Zapisz opcje">
      <PageSection v-for="group in GROUPS" :key="group.title" :title="group.title">
        <CheckField v-for="item in group.items" :key="item.key" v-model="options[item.key]" :label="item.label" />
      </PageSection>
    </ActionForm>
  </SettingsPage>
</template>
