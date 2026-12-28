<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, PageSection, TextField } from '@/ui'

const create = useAction((api) => api.admin.accounts.create)
const empty = () => ({ name: '', email: '', password: '' })
const form = ref(empty())
</script>

<template>
  <PageSection title="Stwórz nowego gracza">
    <ActionForm :action="create" :input="form" submit="Stwórz" @done="form = empty()">
      <TextField v-model="form.name" name="name" label="Imię" :maxlength="25" autocomplete="off" />
      <TextField v-model="form.email" name="email" label="E-mail" type="email" autocomplete="off" />
      <TextField v-model="form.password" name="password" label="Hasło" type="password" autocomplete="new-password" />
    </ActionForm>
  </PageSection>
</template>
