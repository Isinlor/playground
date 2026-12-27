<script setup lang="ts">
import {
  type Blessing,
  CONTACT_KINDS,
  CONTACT_LABELS,
  DEITY_LABELS,
  formatDecimal,
  formatNumber,
  GENDER_LABELS,
  PLACES,
  RACE_LABELS,
  SKILL_LABELS,
  SKILLS,
  type Skill,
  STAT_GENITIVE,
  STAT_LABELS,
  STATS,
  type Stat,
} from '@orodlin/shared'
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection, PlayerAvatar, PlayerLink, StatList } from '@/ui'
import { classLabel, locationLabel, NONE, rankPointsLabel } from './labels'

const stats = useGameQuery((api) => api.players.stats)

/** Tyle dni może poczekać z rozdaniem punktów nowy mieszkaniec. */
const NEWCOMER_DAYS = 4
const PRAYER_COST = 100
const MAGIC_FACTOR = 2
const GENITIVE: Record<Exclude<Blessing, Stat>, string> = {
  hp: 'punktów życia',
  attack: 'walki bronią',
  shooting: 'strzelectwa',
  dodge: 'uników',
  magic: 'rzucania czarów',
  smithing: 'kowalstwa',
  fletching: 'stolarstwa',
  jewelling: 'jubilerstwa',
  alchemy: 'alchemii',
  smelting: 'hutnictwa',
  mining: 'górnictwa',
  lumberjacking: 'drwalnictwa',
  herbalism: 'zielarstwa',
  breeding: 'hodowli',
}
const blessingTo = (blessing: Blessing) => ({ ...STAT_GENITIVE, ...GENITIVE })[blessing]

const optional = (shown: unknown, item: { key?: string; label: string; value: string | number }) =>
  shown ? [item] : []

const character = computed(() => {
  const data = stats.data.value
  if (!data) return []
  return [
    { key: 'ap', label: 'AP', value: formatNumber(data.ap) },
    { label: 'Rasa', value: data.race ? RACE_LABELS[data.race] : NONE },
    { label: 'Klasa', value: classLabel(data.class) },
    ...optional(data.disguise, {
      key: 'disguise',
      label: 'Fałszywa klasa',
      value: classLabel(data.disguise),
    }),
    { key: 'deity', label: 'Wyznanie', value: data.deity ? DEITY_LABELS[data.deity] : '' },
    { label: 'Płeć', value: data.gender ? GENDER_LABELS[data.gender] : NONE },
    ...STATS.map((stat) => ({
      label: STAT_LABELS[stat],
      value:
        formatDecimal(data[stat]) +
        (data.effective[stat] === data[stat] ? '' : ` (${formatDecimal(data.effective[stat])})`),
    })),
    { key: 'mana', label: 'Punkty Magii', value: formatNumber(data.mana) },
    { key: 'faith', label: 'Punkty Wiary', value: formatNumber(data.faith) },
    ...optional(data.antidoteDynallca, { label: 'Anty dynallca', value: `${data.antidoteDynallca}%` }),
    ...optional(data.antidoteNutari, { label: 'Anty nutari', value: `${data.antidoteNutari}%` }),
    ...optional(data.antidoteIllani, { label: 'Anty illani', value: `${data.antidoteIllani}%` }),
    ...optional(data.resurrectionCharm, { label: 'Wskrzeszenie', value: data.resurrectionCharm }),
    ...(data.blessing
      ? [{ label: `Błogosławieństwo do ${blessingTo(data.blessing)}`, value: `+${data.blessingValue}` }]
      : []),
    {
      key: 'fights',
      label: 'Wyniki (wygrane/przegrane/wszystkie)',
      value: `${data.wins}/${data.losses}/${data.wins + data.losses}`,
    },
    { key: 'lastKilled', label: 'Ostatnio zabity', value: data.lastKilled?.name ?? NONE },
    { key: 'lastKilledBy', label: 'Ostatnio zabity przez', value: data.lastKilledBy?.name ?? NONE },
    { key: 'rankPoints', label: 'Punkty rankingowe', value: rankPointsLabel(data.rankPoints) },
  ]
})
const skills = computed(() => {
  const data = stats.data.value
  if (!data) return []
  const row = (skill: Skill) => ({ label: SKILL_LABELS[skill], value: formatDecimal(data[skill]) })
  return SKILLS.flatMap((skill) => {
    if (skill !== 'magic' || !data.magicEvent) return [row(skill)]
    const strong = data.magicEvent === 'breakthrough'
    return [
      row(skill),
      {
        label: strong ? 'Przesilenie magiczne' : 'Pole antymagiczne',
        value: formatDecimal(strong ? data.magic * MAGIC_FACTOR : data.magic / MAGIC_FACTOR),
      },
    ]
  })
})
const information = computed(() => {
  const data = stats.data.value
  if (!data) return []
  return [
    { key: 'role', label: 'Ranga główna', value: data.role?.name ?? NONE },
    { label: 'Miejsce zamieszkania', value: locationLabel(data.homeland) },
    { label: 'Miejsce pobytu', value: locationLabel(data.location) },
    { label: 'Wiek', value: formatNumber(data.age) },
    { label: 'Logowań', value: formatNumber(data.logins) },
    { label: 'IP', value: data.lastIp || NONE },
    { label: 'E-mail', value: data.email },
    ...CONTACT_KINDS.flatMap((kind) =>
      data.contacts[kind] ? [{ label: CONTACT_LABELS[kind], value: data.contacts[kind] }] : [],
    ),
    { key: 'tribe', label: 'Klan', value: data.tribe?.name ?? NONE },
    ...(data.tribe?.rank ? [{ label: 'Ranga w klanie', value: data.tribe.rank }] : []),
    { key: 'reputation', label: 'Reputacja', value: formatNumber(data.reputation) },
    {
      key: 'valars',
      label: 'Valary (niewymienione / aktualna era / wszystkie ery)',
      value: [data.valars.balance, data.valars.era, data.valars.total].map(formatNumber).join('/'),
    },
  ]
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Statystyki" :query="stats">
    <p>Witaj w twoich statystykach. Możesz tutaj zobaczyć informacje na temat twojej postaci w grze.</p>
    <p><RouterLink :to="PLACES.creator.path">Przejdź do kreatora postaci</RouterLink></p>
    <p v-if="data.avatar" class="portrait"><PlayerAvatar :avatar="data.avatar" :alt="data.name" /></p>
    <div class="columns">
      <PageSection title="Statystyki w grze">
        <StatList label="Statystyki w grze" :items="character">
          <template #ap="{ value }">
            {{ value }}
            <RouterLink v-if="data.ap > 0 || data.age < NEWCOMER_DAYS" :to="PLACES.astralPoints.path">Użyj</RouterLink>
          </template>
          <template #disguise="{ value }">{{ value }} <RouterLink to="/przebranie">Zmień</RouterLink></template>
          <template #deity="{ value }">
            {{ value }} <RouterLink to="/wyznanie">{{ data.deity ? 'Zmień' : 'Wybierz' }}</RouterLink>
          </template>
          <template #mana="{ value }">
            {{ value }} <RouterLink v-if="data.mana < data.maxMana" :to="PLACES.rest.path">Odpocznij</RouterLink>
          </template>
          <template #faith="{ value }">
            {{ value }} <RouterLink v-if="data.faith >= PRAYER_COST" :to="PLACES.temple.path">Pomódl się</RouterLink>
          </template>
          <template #fights="{ value }"><RouterLink :to="PLACES.fightLogs.path">{{ value }}</RouterLink></template>
          <template #lastKilled="{ value }">
            <PlayerLink v-if="data.lastKilled" :player="data.lastKilled" />
            <template v-else>{{ value }}</template>
          </template>
          <template #lastKilledBy="{ value }">
            <PlayerLink v-if="data.lastKilledBy" :player="data.lastKilledBy" />
            <template v-else>{{ value }}</template>
          </template>
          <template #rankPoints="{ value }"><RouterLink :to="PLACES.ranking.path">{{ value }}</RouterLink></template>
        </StatList>
      </PageSection>
      <PageSection title="Umiejętności"><StatList label="Umiejętności" :items="skills" /></PageSection>
    </div>
    <PageSection title="Informacje">
      <StatList label="Informacje" :items="information">
        <template #role="{ value }">
          <RouterLink to="/konto/rangi" title="Kliknij, by zmienić">{{ value }}</RouterLink>
        </template>
        <template #tribe="{ value }">
          <RouterLink v-if="data.tribe" to="/moj-klan">{{ value }}</RouterLink>
          <template v-else>{{ value }}</template>
        </template>
        <template #reputation="{ value }">
          <RouterLink :to="`${PLACES.reputation.path}/${data.id}`">{{ value }}</RouterLink>
        </template>
        <template #valars="{ value }">
          <RouterLink :to="PLACES.vote.path">{{ value }}</RouterLink>{{ ' ' }}
          <RouterLink :to="PLACES.premium.path">Wymień</RouterLink>
        </template>
      </StatList>
    </PageSection>
    <PageSection title="Sygnatura">
      <p>Oto Twoja osobista sygnatura, którą możesz wkleić na stronę, forum czy gdziekolwiek indziej!</p>
      <p>
        <RouterLink to="/konto/sygnatury">
          <img :src="`/podpis/${data.id}?styl=1`" width="300" height="100" alt="Kliknij po więcej sygnatur" />
        </RouterLink>
      </p>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.portrait {
  text-align: center;

  .avatar {
    max-width: min(100%, 25rem);
  }
}
</style>
