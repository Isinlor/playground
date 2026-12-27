<script setup lang="ts">
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, GamePage, PageSection } from '@/ui'
import { avatarUrl } from './avatar'
import TeamMemberForm from './TeamMemberForm.vue'
import { TEAM_ROLES } from './team'

type Member = Outputs['pages']['team'][number]
const team = useGameQuery((api) => api.pages.team)
const add = useAction((api) => api.pages.addTeamMember)
const edit = useAction((api) => api.pages.editTeamMember)
const remove = useAction((api) => api.pages.removeTeamMember)
const { can } = useMe()
const editing = ref<number | null>(null)
/** Po dodaniu członka formularz zaczyna się od nowa. */
const added = ref(0)

const groups = computed(() =>
  TEAM_ROLES.map((role) => ({
    ...role,
    members: (team.data.value ?? []).filter((member: Member) => member.role === role.value),
  })).filter((group) => group.members.length),
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Zespół" :query="team">
    <p>
      Oto ludzie, którzy poświęcając swój wolny czas, zarywając noce, zaniedbując rodzinę i dom, pracują, by gra ta
      stawała się jak najlepsza. Doceńmy ich.
    </p>
    <PageSection v-for="group in groups" :key="group.value" :title="`Zajmują się ${group.label}`">
      <ul class="cards">
        <li v-for="member in group.members" :key="member.id" class="card" :aria-label="member.name">
          <TeamMemberForm v-if="editing === member.id" :action="edit" :member="member" submit="Zapisz" @done="editing = null">
            <template #extra><button type="button" class="btn quiet" @click="editing = null">Anuluj</button></template>
          </TeamMemberForm>
          <template v-else>
            <img v-if="member.avatar" class="avatar" :src="avatarUrl(member.avatar)" alt="" />
            <h3>
              <RouterLink v-if="member.playerId" :to="`/profil/${member.playerId}`">{{ member.name }}</RouterLink>
              <template v-else>{{ member.name }}</template>
            </h3>
            <p>Odpowiedzialny za: {{ member.duties }}</p>
            <p v-if="member.contact">Kontakt: {{ member.contact }}</p>
            <div v-if="can('princeStuff')" class="actions">
              <button type="button" class="btn quiet small" @click="editing = member.id">Edytuj dane</button>
              <ActionButton
                :action="remove"
                :input="{ id: member.id }"
                variant="danger small"
                confirm="Na pewno chcesz usunąć tego członka Orodlin Team?"
              >
                Usuń
              </ActionButton>
            </div>
          </template>
        </li>
      </ul>
    </PageSection>
    <p v-if="!data.length" class="empty">Nie ma aktualnie członków Orodlin Team.</p>
    <PageSection v-if="can('princeStuff')" title="Dodaj członka">
      <TeamMemberForm :key="added" :action="add" submit="Dodaj członka" @done="added++" />
    </PageSection>
  </GamePage>
</template>

<style scoped>
.avatar {
  float: right;
  max-width: 5rem;
  max-height: 6rem;
  margin-left: 0.5rem;
}
</style>
