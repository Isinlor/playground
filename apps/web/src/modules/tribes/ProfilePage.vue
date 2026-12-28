<script setup lang="ts">
import { TRIBE_LOGO, TRIBE_TAG_LENGTH } from '@orodlin/shared'
import { reactive, ref, watch } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { useUpload } from '@/lib/upload'
import { ActionButton, ActionForm, BBCodeField, FileField, PageSection, TextField } from '@/ui'
import TribePage from './TribePage.vue'

const profile = useGameQuery((api) => api.tribes.profile.form)
const form = reactive({ tag: '', website: '', publicMessage: '', privateMessage: '' })
// Tylko pierwsze wczytanie wypełnia pola; kolejne odświeżenia nie mogą zgubić pisanego tekstu.
const stop = watch(
  profile.data,
  (data) => {
    if (!data) return
    const { tag, website, publicMessage, privateMessage } = data
    Object.assign(form, { tag, website, publicMessage, privateMessage })
    queueMicrotask(() => stop())
  },
  { immediate: true },
)
const file = ref<File | null>(null)
const upload = useUpload('/api/klan/herb')
const save = useAction((api) => api.tribes.profile.save)
const removeLogo = useAction((api) => api.tribes.profile.removeLogo)
</script>

<template>
  <TribePage v-slot="{ data }" title="Profil klanu" :query="profile">
    <PageSection title="Herb klanu">
      <p v-if="data.logo"><img :src="data.logo" :alt="`Herb klanu ${data.name}`" /></p>
      <ActionForm :action="upload" :input="{ file }" submit="Wyślij" @done="file = null">
        <FileField
          v-model="file"
          label="Nowy herb"
          :hint="`Plik png, jpg, gif lub webp, najwyżej ${TRIBE_LOGO.maxWidth}x${TRIBE_LOGO.maxHeight} px i ${TRIBE_LOGO.maxBytes / 1024} kB.`"
        />
      </ActionForm>
      <ActionButton v-if="data.logo" :action="removeLogo" :input="undefined" variant="danger" confirm="Usunąć herb klanu?">
        Usuń herb
      </ActionButton>
    </PageSection>
    <PageSection title="Dane klanu">
      <ActionForm :action="save" :input="form" submit="Zapisz">
        <TextField v-model="form.tag" name="tag" label="Tag klanowy" :maxlength="TRIBE_TAG_LENGTH" />
        <TextField v-model="form.website" name="website" label="Strona klanowa" type="url" placeholder="https://" :maxlength="200" />
        <BBCodeField v-model="form.publicMessage" name="publicMessage" label="Profil zewnętrzny" hint="Widzą go wszyscy." :maxlength="10000" />
        <BBCodeField v-model="form.privateMessage" name="privateMessage" label="Profil wewnętrzny" hint="Widzą go tylko klanowicze, na placu klanowym." :maxlength="10000" />
      </ActionForm>
    </PageSection>
  </TribePage>
</template>
