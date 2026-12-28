<script setup lang="ts">
import { ref } from 'vue'
import { useRoute, useRouter } from 'vue-router'
import { useFlash } from '@/lib/flash'
import { useAction } from '@/lib/query'
import { ActionForm, BBCodeField, CheckField, GamePage, PlayerField, TextField } from '@/ui'
import MailTabs from './MailTabs.vue'

const route = useRoute()
const router = useRouter()
const flash = useFlash()
/** Odbiorca może być podany w adresie, np. przez odnośnik z profilu: ?do=12 */
const to = ref<number | null>(Number(route.query.do) || null)
const subject = ref('')
const body = ref('')
const official = ref(false)
const send = useAction((api) => api.mail.send, {
  onSuccess: () => {
    flash.keepForNextPage()
    void router.push('/wiadomosci')
  },
})
</script>

<template>
  <GamePage title="Napisz wiadomość">
    <MailTabs />
    <ActionForm :action="send" :input="{ to, subject, body, official }" submit="Napisz">
      <PlayerField v-model="to" name="to" label="Odbiorca" />
      <TextField v-model="subject" name="subject" label="Temat" :maxlength="50" hint="Pusty temat zastąpi początek listu." />
      <BBCodeField v-model="body" name="body" label="Treść" :rows="13" />
      <CheckField v-model="official" name="official">
        To jest poczta oficjalna: dociera mimo blokady, ale odbiorca musi mieć rangę Karczmarza, Księcia, Władcy lub
        Technicznego
      </CheckField>
    </ActionForm>
  </GamePage>
</template>
