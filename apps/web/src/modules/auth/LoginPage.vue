<script setup lang="ts">
import { computed, ref } from 'vue'
import { RouterLink, useRoute, useRouter } from 'vue-router'
import { useFlash } from '@/lib/flash'
import { useAction } from '@/lib/query'
import { ActionForm, CheckField, GamePage, TextField } from '@/ui'
import ProviderLinks from './ProviderLinks.vue'

const route = useRoute()
const router = useRouter()
const flash = useFlash()

const email = ref('')
const password = ref('')
const remember = ref(false)
const login = useAction((api) => api.auth.login, {
  onSuccess: () => {
    const back = typeof route.query.powrot === 'string' ? route.query.powrot : ''
    flash.keepForNextPage()
    // Pełne przeładowanie: sesja jest nowa, więc żadne dane gościa nie mogą zostać w pamięci.
    window.location.assign(router.resolve(/^\/(?!\/)/.test(back) ? back : '/miasto').href)
  },
})

const ERRORS: Record<string, string> = {
  dostawca: 'Logowanie przez tego dostawcę jest teraz niedostępne.',
  anulowano: 'Logowanie zostało przerwane.',
  'brak-emaila': 'Dostawca nie przekazał adresu e-mail, a bez niego nie można założyć konta.',
}
const notice = computed(
  () => ERRORS[String(route.query.blad)] ?? (route.query.komunikat as string | undefined),
)
</script>

<template>
  <GamePage title="Logowanie">
    <p v-if="notice" role="alert"><strong>{{ notice }}</strong></p>
    <ActionForm :action="login" :input="{ email, password, remember }" submit="Zaloguj się">
      <TextField v-model="email" name="email" label="E-mail" type="email" autocomplete="username" />
      <TextField v-model="password" name="password" label="Hasło" type="password" autocomplete="current-password" />
      <CheckField v-model="remember" label="Zapamiętaj mnie na 28 dni" />
    </ActionForm>
    <ProviderLinks />
    <p>
      <RouterLink to="/zapomniane-haslo">Zapomniałem hasła</RouterLink> ·
      <RouterLink to="/rejestracja">Nie mam jeszcze konta</RouterLink>
    </p>
  </GamePage>
</template>
