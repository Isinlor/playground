<script setup lang="ts">
import { CONTACT_KINDS, CONTACT_LABELS, type ContactKind } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionButton, ActionForm, PageSection, SelectField, TextField } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const changeEmail = useAction((api) => api.account.requestEmailChange, {
  onSuccess: () => {
    email.value = ''
    password.value = ''
  },
})
const email = ref('')
const password = ref('')

const setContact = useAction((api) => api.account.setContact, { onSuccess: () => (value.value = '') })
const removeContact = useAction((api) => api.account.removeContact)
const kind = ref<ContactKind>('gg')
const value = ref('')
const options = CONTACT_KINDS.map((key) => ({ value: key, label: CONTACT_LABELS[key] }))
</script>

<template>
  <SettingsPage v-slot="{ data }" title="Informacje kontaktowe">
    <PageSection title="Adres e-mail">
      <p>Twój obecny adres to <strong>{{ data.email }}</strong>. Nie widzą go inni mieszkańcy.</p>
      <ActionForm :action="changeEmail" :input="{ email, password }" submit="Zmień adres">
        <TextField v-model="email" name="email" label="Nowy adres e-mail" type="email" autocomplete="email" />
        <TextField
          v-model="password"
          name="password"
          label="Hasło do gry"
          type="password"
          autocomplete="current-password"
        />
      </ActionForm>
    </PageSection>
    <PageSection title="Komunikatory">
      <p>Podane tu identyfikatory pojawią się na Twoim profilu.</p>
      <ul v-if="Object.keys(data.contacts).length">
        <li v-for="key in CONTACT_KINDS.filter((item) => data.contacts[item])" :key="key">
          {{ CONTACT_LABELS[key] }}: <strong>{{ data.contacts[key] }}</strong>{{ ' ' }}
          <ActionButton :action="removeContact" :input="{ kind: key }" variant="quiet small">
            Usuń {{ CONTACT_LABELS[key] }}
          </ActionButton>
        </li>
      </ul>
      <ActionForm :action="setContact" :input="{ kind, value }" submit="Zapisz identyfikator" inline>
        <SelectField v-model="kind" name="kind" label="Komunikator" :options="options" />
        <TextField v-model="value" name="value" label="Identyfikator" :maxlength="50" autocomplete="off" />
      </ActionForm>
    </PageSection>
  </SettingsPage>
</template>
