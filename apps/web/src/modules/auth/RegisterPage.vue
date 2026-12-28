<script setup lang="ts">
import { computed, ref } from 'vue'
import { RouterLink, useRoute } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, CheckField, GamePage, TextField } from '@/ui'
import CaptchaBox from './CaptchaBox.vue'
import ProviderLinks from './ProviderLinks.vue'
import ShortRules from './ShortRules.vue'

const options = useGameQuery((api) => api.auth.options)
const register = useAction((api) => api.auth.register)

const name = ref('')
const email = ref('')
const password = ref('')
const repeated = ref('')
const rules = ref(false)
const captcha = ref<string>()
const mismatch = computed(() => repeated.value !== '' && repeated.value !== password.value)
/** ID osoby, z której polecenia przychodzi nowy gracz (odnośnik ze strony „Reputacja”). */
const referrerId = Number(useRoute().query.polecil) || undefined
const input = computed(() => ({
  name: name.value,
  email: email.value,
  password: password.value,
  rules: rules.value as true,
  captcha: captcha.value,
  referrerId,
}))
</script>

<template>
  <GamePage v-slot="{ data }" title="Rejestracja" :query="options">
    <p>
      Przed Tobą znajdują się Wrota Orodlinu – magiczny portal, który przeniesie Cię w świat magii i miecza, w którym
      rządzą inne prawa natury, gdzie czuć obecność bóstw często wpływających na życie mieszkańców Orodlinu.
    </p>
    <p>
      Widzisz uzbrojonych strażników pilnujących wejścia do portalu. Gdy już przekroczysz jego próg, nie będzie odwrotu.
      Pamiętaj – to od Twoich czynów będzie zależeć, jaką drogą będziesz podążać.
    </p>
    <p v-if="!data.registrationOpen" role="alert">
      <strong>Rejestracja jest wyłączona. {{ data.registrationClosedReason }}</strong>
    </p>
    <template v-else>
      <ActionForm :action="register" :input="input" submit="Rejestracja" :disabled="mismatch">
        <TextField
          v-model="name"
          name="name"
          label="Imię postaci"
          :maxlength="25"
          autocomplete="off"
          hint="Od 3 do 25 znaków. Każdy wyraz zaczyna się wielką literą; dozwolone są litery (także polskie) i apostrof."
        />
        <TextField
          v-model="email"
          name="email"
          label="E-mail"
          type="email"
          autocomplete="email"
          hint="Bez prawidłowego adresu nie odzyskasz zapomnianego hasła."
        />
        <TextField
          v-model="password"
          name="password"
          label="Hasło"
          type="password"
          autocomplete="new-password"
          hint="Minimum 5 znaków, w tym przynajmniej jedna cyfra."
        />
        <TextField v-model="repeated" label="Potwierdź hasło" type="password" autocomplete="new-password" />
        <p v-if="mismatch" class="error" role="alert">Wpisane hasła się nie zgadzają</p>
        <CaptchaBox v-if="data.captchaKey" v-model="captcha" :site-key="data.captchaKey" />
        <CheckField v-model="rules" name="rules" label="Zapoznałem/zapoznałam się z zasadami gry" />
      </ActionForm>
      <ProviderLinks />
    </template>
    <p><RouterLink to="/logowanie">Mam już konto</RouterLink></p>
    <ShortRules />
  </GamePage>
</template>
