<script setup lang="ts">
import { computed, ref, watch } from 'vue'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionForm,
  BBCodeField,
  PageSection,
  PlayerAvatar,
  PlayerLink,
  SelectField,
  TextAreaField,
  TextField,
} from '@/ui'
import reasons from './reasons.json'

const props = defineProps<{ person: Outputs['admin']['profiles']['person'] }>()
const rename = useAction((api) => api.admin.profiles.rename)
const editSection = useAction((api) => api.admin.profiles.editSection)
const resetAvatar = useAction((api) => api.admin.profiles.resetAvatar)

const name = ref(props.person.name)
const nameReason = ref(reasons.name)
const avatarReason = ref(reasons.avatar)

const sectionId = ref<number | null>(props.person.sections[0]?.id ?? null)
const section = ref({ title: '', content: '' })
const profileReason = ref(reasons.profile[0]!)
const sections = computed(() => props.person.sections.map(({ id, title }) => ({ value: id, label: title })))
watch(
  sectionId,
  (id) => {
    const { title = '', content = '' } = props.person.sections.find((one) => one.id === id) ?? {}
    section.value = { title, content }
  },
  { immediate: true },
)
</script>

<template>
  <p>Wybrana postać: <PlayerLink :player="person" /></p>

  <PageSection title="Imię">
    <ActionForm :action="rename" :input="{ playerId: person.id, name, reason: nameReason }" submit="Zmień imię">
      <TextField v-model="name" name="name" label="Nowe imię" :maxlength="25" />
      <TextAreaField v-model="nameReason" name="reason" label="Powód ingerencji" :maxlength="500" />
    </ActionForm>
  </PageSection>

  <PageSection title="Profil">
    <ActionForm
      v-if="sections.length"
      :action="editSection"
      :input="{ playerId: person.id, sectionId, ...section, reason: profileReason }"
      submit="Zmień profil"
    >
      <SelectField v-model="sectionId" name="sectionId" label="Zakładka" :options="sections" />
      <TextField v-model="section.title" name="title" label="Tytuł" :maxlength="40" />
      <BBCodeField v-model="section.content" name="content" label="Treść" :rows="12" :maxlength="20000" />
      <TextAreaField
        v-model="profileReason"
        name="reason"
        label="Powód ingerencji"
        :maxlength="500"
        hint="Trafi do dziennika gracza"
      />
      <template #extra>
        <button
          v-for="(reason, index) in reasons.profile"
          :key="reason"
          type="button"
          class="btn quiet small"
          :title="reason"
          @click="profileReason = reason"
        >
          Powód {{ index + 1 }}
        </button>
      </template>
    </ActionForm>
    <p v-else class="empty">Ten gracz nie ma jeszcze profilu.</p>
  </PageSection>

  <PageSection title="Wizerunek">
    <PlayerAvatar v-if="person.avatar" :avatar="person.avatar" :alt="`Wizerunek gracza ${person.name}`" />
    <ActionForm
      v-if="person.ownAvatar"
      :action="resetAvatar"
      :input="{ playerId: person.id, reason: avatarReason }"
      submit="Przywróć domyślny wizerunek"
      variant="danger"
      confirm="Obrazek gracza zostanie skasowany. Na pewno chcesz wykonać tę akcję?"
    >
      <TextAreaField v-model="avatarReason" name="reason" label="Powód ingerencji" :maxlength="500" />
    </ActionForm>
    <p v-else class="empty">Ten gracz nie ma własnego wizerunku.</p>
  </PageSection>
</template>
