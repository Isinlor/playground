<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, ActionForm, CheckField, PageSection, PlayerField, PlayerLink } from '@/ui'

const props = defineProps<{ role: Outputs['admin']['roles']['show'] }>()
const add = useAction((api) => api.admin.roles.addMember)
const removeMembers = useAction((api) => api.admin.roles.removeMembers)
const addEveryone = useAction((api) => api.admin.roles.addEveryone)
const playerId = ref<number | null>(null)
const chosen = ref<number[]>([])
</script>

<template>
  <PageSection :title="`Członkowie (${role.memberCount})`">
    <ul v-if="role.members.length" class="plain columns" aria-label="Członkowie">
      <li v-for="member in role.members" :key="member.id">
        <CheckField v-if="props.role.mastered" v-model="chosen" :value="member.id">
          <span class="visually-hidden">Zaznacz: {{ member.name }}</span>
        </CheckField>
        <PlayerLink :player="member" />
      </li>
    </ul>
    <p v-else class="empty">Nikt nie nosi tej rangi.</p>
    <p v-if="role.memberCount > role.members.length" class="muted">Widać pierwszych {{ role.members.length }}.</p>
    <template v-if="role.mastered">
      <ActionButton
        v-if="role.members.length"
        :action="removeMembers"
        :input="{ roleId: role.id, playerIds: chosen }"
        :disabled="!chosen.length"
        variant="quiet"
        @done="chosen = []"
      >
        Odbierz zaznaczonym
      </ActionButton>
      <ActionForm :action="add" :input="{ roleId: role.id, playerId }" submit="Nadaj rangę" inline @done="playerId = null">
        <PlayerField v-model="playerId" name="playerId" label="Gracz" />
        <template #extra>
          <ActionButton
            v-if="role.permissions?.length === 0"
            :action="addEveryone"
            :input="{ roleId: role.id }"
            variant="quiet"
            confirm="Na pewno nadać tę rangę wszystkim graczom?"
          >
            Nadaj wszystkim graczom
          </ActionButton>
        </template>
      </ActionForm>
    </template>
  </PageSection>
</template>
