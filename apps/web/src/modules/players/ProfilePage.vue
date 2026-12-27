<script setup lang="ts">
import {
  CONTACT_KINDS,
  CONTACT_LABELS,
  contactHref,
  DEITY_LABELS,
  formatDecimal,
  formatNumber,
  GENDER_LABELS,
  PLACES,
  RACE_LABELS,
} from '@orodlin/shared'
import { computed, watch } from 'vue'
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import { api, type Outputs } from '@/lib/trpc'
import { ActionButton, GamePage, PageSection, PlayerAvatar, PlayerLink, RichText, StatList } from '@/ui'
import { classLabel, locationLabel, NONE, rankPointsLabel } from './labels'
import { attackAtArena, profileActions } from './slots'
import VerificationForm from './VerificationForm.vue'

type Profile = Outputs['players']['profile']
const props = defineProps<{ id: number }>()
const profile = useGameQuery(
  (api) => api.players.profile,
  () => ({ id: props.id }),
)
const requestVerification = useAction((api) => api.players.requestVerification)
// Wizytę zgłaszamy raz na otwarcie profilu, po cichu: nie zmienia niczego, co widać na stronie.
watch(
  () => props.id,
  (id) => void api.players.visit.mutate({ id }).catch(() => undefined),
  { immediate: true },
)

const MARITAL = {
  male: { single: 'Kawaler', engaged: 'Zaręczony z', married: 'Żonaty z', widowed: 'Wdowiec po' },
  female: { single: 'Panna', engaged: 'Zaręczona z', married: 'Zamężna z', widowed: 'Wdowa po' },
}
const maritalLabel = ({ gender, marital }: Profile) => MARITAL[gender ?? 'male'][marital.status]
const winRatio = ({ wins, losses }: Profile) =>
  wins ? ` (${formatDecimal((wins / (wins + losses)) * 100)}%)` : ''
const contacts = (data: Profile) =>
  CONTACT_KINDS.flatMap((kind) => {
    const value = data.contacts[kind]
    return value ? [{ kind, value, label: CONTACT_LABELS[kind], href: contactHref(kind, value) }] : []
  })

const details = computed(() => {
  const data = profile.data.value
  if (!data) return []
  return [
    { label: 'Miejsce zamieszkania', value: locationLabel(data.homeland) },
    { label: 'Miejsce pobytu', value: locationLabel(data.location) },
    { label: 'Ostatnio widziany', value: data.lastPage || NONE },
    { label: 'Wiek', value: formatNumber(data.age) },
    { label: 'Rasa', value: data.race ? RACE_LABELS[data.race] : NONE },
    { label: 'Klasa', value: classLabel(data.class) },
    { label: 'Płeć', value: data.gender ? GENDER_LABELS[data.gender] : NONE },
    { key: 'marital', label: 'Stan cywilny', value: maritalLabel(data) },
    { label: 'Wyznanie', value: data.deity ? DEITY_LABELS[data.deity] : NONE },
    { label: 'Poziom', value: formatNumber(data.level) },
    { label: 'Status', value: data.alive ? 'Żywy' : 'Martwy' },
    { key: 'tribe', label: 'Klan', value: data.tribe?.name ?? NONE },
    ...(data.tribe?.rank ? [{ label: 'Ranga w klanie', value: data.tribe.rank }] : []),
    { label: 'Maksymalne PŻ', value: formatNumber(data.maxHp) },
    { key: 'rankPoints', label: 'Punkty rankingowe', value: rankPointsLabel(data.rankPoints) },
    {
      key: 'achievements',
      label: 'Osiągnięcia',
      value: `${data.achievements.done}/${data.achievements.all}`,
    },
    { key: 'fights', label: 'Wyniki', value: `${data.wins}/${data.losses}` },
    { key: 'lastKilled', label: 'Ostatnio zabity', value: data.lastKilled?.name ?? NONE },
    { key: 'lastKilledBy', label: 'Ostatnio zabity przez', value: data.lastKilledBy?.name ?? NONE },
    { key: 'reputation', label: 'Reputacja', value: formatNumber(data.reputation) },
    {
      key: 'valars',
      label: 'Valary (aktualna era / wszystkie ery)',
      value: `${formatNumber(data.valars.era)}/${formatNumber(data.valars.total)}`,
    },
  ]
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Profil mieszkańca" :query="profile">
    <div class="profile">
      <div class="portrait">
        <h2>{{ data.ref.tag }}{{ data.ref.name }}{{ data.ref.tagSuffix }} <small>({{ id }})</small></h2>
        <PlayerAvatar v-if="data.avatar" :avatar="data.avatar" :alt="data.ref.name" />
        <p v-if="data.frozen" class="flash danger">Konto zablokowane</p>
        <p v-if="data.immune" class="flash info">Posiada immunitet</p>
        <p class="muted">
          Czas ostatniej aktywności: {{ data.lastSeenAt ? formatDateTime(data.lastSeenAt) : 'nigdy' }}
        </p>
        <p v-if="data.ip">
          IP gracza:
          <RouterLink :to="{ path: PLACES.residents.path, query: { ip: data.ip } }">{{ data.ip }}</RouterLink>
        </p>
        <PageSection title="Rangi">
          <ul class="plain">
            <li v-for="role in data.roles" :key="role.id">
              <img class="icon" :src="role.icon" alt="" />
              {{ ' ' }}<component :is="role.isMain ? 'strong' : 'span'">{{ role.name }}</component>
            </li>
          </ul>
        </PageSection>
        <PageSection v-if="contacts(data).length" title="Kontakt">
          <ul class="plain">
            <li v-for="contact in contacts(data)" :key="contact.kind">
              {{ contact.label }}: <a v-if="contact.href" :href="contact.href">{{ contact.value }}</a>
              <template v-else>{{ contact.value }}</template>
            </li>
          </ul>
        </PageSection>
        <PageSection v-if="!data.isMe" title="Opcje">
          <ul class="plain">
            <li v-if="data.canAttack && attackAtArena">
              <RouterLink :to="PLACES.arena.path">Atak</RouterLink>
            </li>
            <li><RouterLink :to="`/wiadomosci/nowa?do=${id}`">Napisz wiadomość</RouterLink></li>
          </ul>
          <component :is="actions" v-for="(actions, path) in profileActions" :key="path" :profile="data" />
        </PageSection>
      </div>
      <div>
        <RichText v-if="data.outfit" :source="data.outfit" />
        <StatList label="Dane mieszkańca" :items="details">
          <template #marital="{ value }">
            {{ value }} <PlayerLink v-if="data.marital.partner" :player="data.marital.partner" />
          </template>
          <template #tribe="{ value }">
            <RouterLink v-if="data.tribe" :to="`/klany/${data.tribe.id}`">{{ value }}</RouterLink>
            <template v-else>{{ value }}</template>
          </template>
          <template #rankPoints="{ value }">
            <RouterLink :to="PLACES.ranking.path">{{ value }}</RouterLink>
          </template>
          <template #achievements="{ value }">
            <RouterLink :to="`${PLACES.achievements.path}/gracz/${id}`">{{ value }}</RouterLink>
          </template>
          <template #fights="{ value }">
            <RouterLink :to="`${PLACES.fightLogs.path}/${id}`">{{ value }}</RouterLink>{{ winRatio(data) }}
          </template>
          <template #lastKilled="{ value }">
            <PlayerLink v-if="data.lastKilled" :player="data.lastKilled" />
            <template v-else>{{ value }}</template>
          </template>
          <template #lastKilledBy="{ value }">
            <PlayerLink v-if="data.lastKilledBy" :player="data.lastKilledBy" />
            <template v-else>{{ value }}</template>
          </template>
          <template #reputation="{ value }">
            <RouterLink :to="`${PLACES.reputation.path}/${id}`">{{ value }}</RouterLink>
          </template>
          <template #valars="{ value }">
            <RouterLink :to="PLACES.vote.path">{{ value }}</RouterLink>
          </template>
        </StatList>
      </div>
    </div>
    <PageSection v-if="data.verification.canDecide" title="Weryfikacja postaci">
      <p v-if="data.verification.requested">Ta postać czeka na weryfikację fabularną.</p>
      <VerificationForm
        :key="`${id}-${data.verification.adventurer}`"
        :player-id="id"
        :adventurer="data.verification.adventurer"
      />
    </PageSection>
    <PageSection v-if="data.verification.canRequest" title="Weryfikacja postaci">
      <p>Postać uznana przez Mistrzów Gry za fabularną dołącza do grona Awanturników.</p>
      <ActionButton
        :action="requestVerification"
        :input="undefined"
        confirm="Na pewno chcesz wysłać zgłoszenie?"
      >
        Wyślij zgłoszenie o weryfikację
      </ActionButton>
    </PageSection>
    <p v-else-if="data.isMe && data.verification.requested" class="muted">
      Twoje zgłoszenie o weryfikację fabularną czeka na rozpatrzenie.
    </p>
    <PageSection v-for="section in data.sections" :key="section.id" :title="section.title">
      <RichText :source="section.content" />
    </PageSection>
    <p class="muted"><i>Liczba odwiedzin: {{ formatNumber(data.visits) }}</i></p>
  </GamePage>
</template>

<style scoped>
.profile {
  display: grid;
  grid-template-columns: minmax(0, 2fr) minmax(0, 3fr);
  gap: 0 1.5rem;
}
.portrait > .avatar {
  display: block;
  max-width: min(100%, 25rem);
  margin: 0 auto 0.75rem;
}
@media (max-width: 48rem) {
  .profile {
    grid-template-columns: minmax(0, 1fr);
  }
}
</style>
