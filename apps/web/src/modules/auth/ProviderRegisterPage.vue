<script setup lang="ts">
import { computed, ref } from 'vue'
import { useRoute } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, CheckField, GamePage, TextField } from '@/ui'
import ShortRules from './ShortRules.vue'

const route = useRoute()
const token = computed(() => String(route.query.token ?? ''))
const pending = useGameQuery(
  (api) => api.auth.pendingProvider,
  () => ({ token: token.value }),
)
const register = useAction((api) => api.auth.registerWithProvider, {
  onSuccess: () => window.location.assign('/kreator-postaci'),
})
const name = ref('')
const rules = ref(false)
</script>

<template>
  <GamePage v-slot="{ data }" title="Dokończ rejestrację" :query="pending">
    <template v-if="data">
      <p>
        Wchodzisz przez {{ data.provider }} jako <strong>{{ data.email }}</strong>. Zanim się zalogujesz, musisz wybrać
        imię postaci.
      </p>
      <ActionForm :action="register" :input="{ token, name, rules: rules as true }" submit="Rejestracja">
        <TextField v-model="name" name="name" label="Imię postaci" :maxlength="25" autocomplete="off" />
        <CheckField v-model="rules" name="rules" label="Zapoznałem/zapoznałam się z zasadami gry" />
      </ActionForm>
      <ShortRules />
    </template>
    <p v-else role="alert">Odnośnik wygasł. Zacznij logowanie od nowa.</p>
  </GamePage>
</template>
