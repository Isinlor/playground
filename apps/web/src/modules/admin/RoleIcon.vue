<script setup lang="ts">
import { computed, ref } from 'vue'
import { useAction } from '@/lib/query'
import { useUpload } from '@/lib/upload'
import { ActionButton, ActionForm, FileField } from '@/ui'

const props = defineProps<{ roleId: number; gender: 'male' | 'female'; label: string; icon: string | null }>()
const upload = useUpload(`/api/panel/role/${props.roleId}/obrazek/${props.gender}`)
const remove = useAction((api) => api.admin.roles.removeIcon)
const file = ref<File | null>(null)
const own = computed(() => props.icon?.startsWith('/uploads/') ?? false)
</script>

<template>
  <div role="group" :aria-label="label">
    <p v-if="icon"><img :src="icon" :alt="label" /></p>
    <ActionForm :action="upload" :input="{ file }" submit="Wyślij" @done="file = null">
      <FileField v-model="file" :label="label" />
      <template #extra>
        <ActionButton v-if="own" :action="remove" :input="{ roleId, gender }" variant="quiet" confirm="Usunąć ten obrazek?">
          Usuń obrazek
        </ActionButton>
      </template>
    </ActionForm>
  </div>
</template>
