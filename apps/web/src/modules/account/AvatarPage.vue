<script setup lang="ts">
import { computed, ref } from 'vue'
import { useMe } from '@/lib/me'
import { useAction } from '@/lib/query'
import { useUpload } from '@/lib/upload'
import { ActionButton, ActionForm, FileField, PlayerAvatar } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const { me } = useMe()
const upload = useUpload('/api/konto/awatar')
const remove = useAction((api) => api.account.removeAvatar)
const file = ref<File | null>(null)
const own = computed(() => me.value?.avatar?.startsWith('/uploads/') ?? false)
</script>

<template>
  <SettingsPage title="Awatar">
    <p>
      Tutaj możesz zmienić swój awatar. <strong>Uwaga!</strong> Jeżeli już masz awatar, stary zostanie skasowany. Plik
      może mieć najwyżej <strong>30 kB</strong> i rozszerzenie <strong>jpg</strong>, <strong>jpeg</strong>,
      <strong>gif</strong> lub <strong>png</strong>.
    </p>
    <div v-if="me?.avatar" class="current">
      <PlayerAvatar :avatar="me.avatar" alt="Obecny awatar" />
      <ActionButton v-if="own" :action="remove" :input="undefined" variant="danger" confirm="Usunąć awatar?">
        Usuń awatar
      </ActionButton>
    </div>
    <ActionForm :action="upload" :input="{ file }" submit="Wyślij" @done="file = null">
      <FileField v-model="file" label="Obraz z dysku" />
    </ActionForm>
  </SettingsPage>
</template>

<style scoped>
.current {
  display: grid;
  justify-items: center;
  gap: 0.75rem;
  margin-bottom: 1rem;
}
</style>
