<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, TextField } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const remove = useAction((api) => api.account.remove)
const password = ref('')
</script>

<template>
  <SettingsPage v-slot="{ data }" title="Usunięcie konta">
    <p>
      Postać <strong>{{ data.name }}</strong> zniknie z Orodlinu na zawsze, razem z całym majątkiem, domem, chowańcami
      i pocztą. Jeśli dowodzisz klanem, przejmie go członek z najdłuższym stażem. Listów i wpisów pozostawionych u
      innych mieszkańców nie da się już z Tobą powiązać.
    </p>
    <p>Jeżeli chcesz tylko odpocząć od gry, możesz zamrozić konto.</p>
    <ActionForm
      :action="remove"
      :input="{ password }"
      submit="Usuń konto"
      variant="danger"
      confirm="Tej decyzji nie da się cofnąć. Czy na pewno usunąć konto?"
    >
      <TextField
        v-model="password"
        name="password"
        label="Hasło do gry"
        type="password"
        autocomplete="current-password"
      />
    </ActionForm>
  </SettingsPage>
</template>
