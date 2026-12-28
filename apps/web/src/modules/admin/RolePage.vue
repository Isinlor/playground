<script setup lang="ts">
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage, PageSection } from '@/ui'
import RoleIcons from './RoleIcons.vue'
import RoleMembers from './RoleMembers.vue'
import RolePermissions from './RolePermissions.vue'
import RoleSettings from './RoleSettings.vue'

const props = defineProps<{ id: string }>()
const { can } = useMe()
const roleId = computed(() => Number(props.id))
const role = useGameQuery(
  (api) => api.admin.roles.show,
  () => ({ roleId: roleId.value }),
)
const remove = useAction((api) => api.admin.roles.remove)
</script>

<template>
  <GamePage v-slot="{ data }" :title="role.data.value?.pluralName ?? 'Ranga'" :query="role">
    <p><RouterLink to="/panel/role">Wszystkie rangi</RouterLink></p>
    <p v-if="data.description" class="description">{{ data.description }}</p>
    <p v-if="can('editGroups') && !data.mastered" class="muted">
      Ta ranga daje uprawnienia, których sam nie masz, więc nie możesz jej zmieniać ani nadawać.
    </p>
    <RoleMembers :key="`members-${data.id}`" :role="data" />
    <RolePermissions v-if="data.permissions" :key="`permissions-${data.id}`" :role-id="data.id" :entries="data.permissions" :editable="can('grantPerms') && data.mastered" />
    <template v-if="data.mastered">
      <RoleSettings :key="`settings-${data.id}`" :role="data" />
      <RoleIcons :role="data" />
      <PageSection v-if="!data.isDefault" title="Usuń rangę">
        <p>Członkowie, dla których jest to jedyna ranga, dostaną domyślną.</p>
        <ActionButton :action="remove" :input="{ roleId: data.id }" variant="danger" confirm="Na pewno chcesz skasować tę rangę?">
          Skasuj rangę
        </ActionButton>
      </PageSection>
    </template>
  </GamePage>
</template>

<style scoped>
.description {
  white-space: pre-line;
}
</style>
