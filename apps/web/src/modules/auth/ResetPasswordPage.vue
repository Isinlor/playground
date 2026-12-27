<script setup lang="ts">
import { computed, ref } from 'vue'
import { useRoute } from 'vue-router'
import { useAction } from '@/lib/query'
import { ActionForm, GamePage, TextField } from '@/ui'

const route = useRoute()
const token = computed(() => String(route.query.token ?? ''))
const reset = useAction((api) => api.auth.resetPassword)
const password = ref('')
</script>

<template>
  <GamePage title="Nowe hasło">
    <ActionForm :action="reset" :input="{ token, password }" submit="Zmień hasło">
      <TextField
        v-model="password"
        name="password"
        label="Nowe hasło"
        type="password"
        autocomplete="new-password"
        hint="Minimum 5 znaków, w tym przynajmniej jedna cyfra."
      />
    </ActionForm>
  </GamePage>
</template>
