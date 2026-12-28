<script setup lang="ts">
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, BBCodeField, GamePage, PageSection, SelectField, TextAreaField, TextField } from '@/ui'

const recipients = useGameQuery((api) => api.admin.world.recipients)
const write = useAction((api) => api.admin.world.writeToGroup)
const email = useAction((api) => api.admin.world.emailEveryone)

/** Rangi mają numery od 1, więc zero może oznaczać wszystkich. */
const EVERYONE = 0
const audience = ref<number | null>(EVERYONE)
const options = computed(() => [
  { value: EVERYONE, label: `Wszyscy gracze (${recipients.data.value?.everyone ?? 0})` },
  ...(recipients.data.value?.groups ?? []).map(({ id, name, members }) => ({
    value: id,
    label: `${name} (${members})`,
  })),
])
const letter = ref({ subject: '', body: '' })
const mail = ref({ subject: '', body: '' })
</script>

<template>
  <GamePage v-slot="{ data }" title="Listy do graczy" :query="recipients">
    <PageSection title="Wiadomość w grze">
      <ActionForm
        :action="write"
        :input="{ roleId: audience || null, ...letter }"
        submit="Wyślij wiadomość"
        confirm="Wiadomość trafi do wszystkich wybranych graczy naraz. Na pewno ją wysłać?"
        @done="letter = { subject: '', body: '' }"
      >
        <SelectField v-model="audience" name="roleId" label="Do" :options="options" />
        <TextField v-model="letter.subject" name="subject" label="Temat" :maxlength="100" />
        <BBCodeField v-model="letter.body" name="body" label="Treść" :rows="8" :maxlength="20000" />
      </ActionForm>
    </PageSection>
    <PageSection title="E-mail do wszystkich graczy">
      <p>List dostanie każdy gracz na adres, który podał przy rejestracji. Rozsyłka trwa w tle.</p>
      <ActionForm
        :action="email"
        :input="mail"
        submit="Wyślij e-maile"
        :confirm="`Na pewno wysłać e-mail do wszystkich graczy (${data.everyone})?`"
        @done="mail = { subject: '', body: '' }"
      >
        <TextField v-model="mail.subject" name="subject" label="Temat e-maila" :maxlength="100" />
        <TextAreaField v-model="mail.body" name="body" label="Treść e-maila" :rows="8" :maxlength="20000" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>
