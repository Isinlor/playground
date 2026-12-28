<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { GamePage, PageSection, PlayerLink, RichText } from '@/ui'
import content from './content.json'

type Group = Outputs['players']['staff'][number]
const staff = useGameQuery((api) => api.players.staff)
const kinds = (groups: Group[]) => [
  { id: 'funkcyjne', title: 'Rangi funkcyjne', groups: groups.filter((group) => group.functional) },
  { id: 'honorowe', title: 'Rangi honorowe', groups: groups.filter((group) => !group.functional) },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Sala audiencyjna" :query="staff">
    <RichText :source="content.staff" />
    <p>
      Przejdź do:
      <template v-for="(kind, index) in kinds(data)" :key="kind.id">
        <template v-if="index"> · </template><RouterLink :to="`#${kind.id}`">{{ kind.title }}</RouterLink>
      </template>
    </p>
    <PageSection v-for="kind in kinds(data)" :id="kind.id" :key="kind.id" :title="kind.title">
      <article v-for="group in kind.groups" :key="group.id" class="card group" :aria-label="group.name">
        <h3><img v-for="icon in group.icons" :key="icon" class="icon" :src="icon" alt="" /> {{ group.name }}</h3>
        <RichText :source="group.description" />
        <p v-if="!group.members.length" class="muted">Brak osób w grupie.</p>
        <template v-else>
          <p>Do tej grupy należą:</p>
          <ul class="plain">
            <li v-for="member in group.members" :key="member.id">
              <img class="icon" :src="member.icon" alt="" /> <PlayerLink :player="member" />
            </li>
          </ul>
        </template>
      </article>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.group {
  margin-bottom: 0.75rem;

  h3 .icon {
    width: 1.6em;
    height: 1.6em;
  }
}
</style>
