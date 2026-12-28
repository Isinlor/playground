<script setup lang="ts">
import { formatDecimal, formatNumber, PLACES, plural } from '@orodlin/shared'
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  type Column,
  DataTable,
  GamePage,
  PageSection,
  PlayerLink,
  RichText,
  StatList,
} from '@/ui'
import content from './content.json'

type Jail = Outputs['jail']['overview']
type Prisoner = Jail['prisoners'][number]

const jail = useGameQuery((api) => api.jail.overview)
const payBail = useAction((api) => api.jail.payBail)
const breakOut = useAction((api) => api.jail.escape)

const timeLeft = ({ resets, days }: { resets: number; days: number }) =>
  `${days} ${plural(days, 'dzień', 'dni', 'dni')} (${resets} ${plural(resets, 'reset', 'resety', 'resetów')})`
const gold = (amount: number) => `${formatNumber(amount)} sztuk złota`

const mine = computed(() => jail.data.value?.mine ?? null)
const myId = computed(() => jail.data.value?.myId ?? 0)
const facts = computed(() =>
  mine.value
    ? [
        { label: 'Przyczyna skazania', value: mine.value.verdict },
        { label: 'Data wtrącenia do lochu', value: formatDateTime(mine.value.since) },
        { label: 'Pozostało do odsiadki', value: timeLeft(mine.value) },
        { label: 'Koniec wyroku', value: formatDateTime(mine.value.releaseAt) },
        { label: 'Wysokość kaucji', value: gold(mine.value.bail) },
      ]
    : [],
)
const columns: Column<Prisoner>[] = [
  { key: 'player', label: 'Skazaniec', value: (row) => row.player.name },
  { key: 'since', label: 'Wtrącony' },
  { key: 'verdict', label: 'Przyczyna' },
  { key: 'resets', label: 'Pozostało' },
  { key: 'bail', label: 'Kaucja' },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Lochy" :query="jail">
    <PageSection v-if="data.mine" title="Twój wyrok">
      <p>Obecnie przebywasz w lochu.</p>
      <StatList label="Twój wyrok" :items="facts" />
      <p v-if="data.mine.escape" class="muted">
        Ucieczka: {{ data.mine.escape.chance }}. Próba kosztuje {{ formatDecimal(data.mine.escape.energy) }} energii,
        a pozostało Ci ich {{ data.mine.escape.attemptsLeft }}.
      </p>
      <div v-if="data.mine.ownBail !== null || data.mine.escape" class="actions">
        <ActionButton
          v-if="data.mine.ownBail !== null"
          :action="payBail"
          :input="{ playerId: myId }"
          :confirm="`Naprawdę chcesz zapłacić kaucję za siebie (${gold(data.mine.ownBail)})?`"
        >
          Wykup się ({{ gold(data.mine.ownBail) }})
        </ActionButton>
        <ActionButton v-if="data.mine.escape" variant="danger" :action="breakOut">Spróbuj uciec</ActionButton>
      </div>
    </PageSection>
    <PageSection v-if="data.mine" title="Co może więzień">
      <ul>
        <li v-for="right in content.rights" :key="right">{{ right }}</li>
        <template v-if="data.mine.ownBail !== null">
          <li v-for="right in content.rogueRights" :key="right">{{ right }}</li>
        </template>
      </ul>
    </PageSection>
    <RichText v-if="!data.mine" :source="content.intro" />
    <p><RouterLink :to="PLACES.court.path">Spis praw rządzących krainą</RouterLink></p>
    <PageSection title="Skazańcy">
      <DataTable label="Skazańcy" :columns="columns" :rows="data.prisoners" :row-key="(row) => row.player.id" empty="Nie ma więźniów w lochach!">
        <template #player="{ row }"><PlayerLink :player="row.player" /></template>
        <template #since="{ row }">{{ formatDateTime(row.since) }}</template>
        <template #resets="{ row }">{{ timeLeft(row) }}</template>
        <template #bail="{ row }">
          <template v-if="row.player.id === data.myId">{{ gold(row.bail) }}</template>
          <ActionButton
            v-else
            variant="quiet small"
            :action="payBail"
            :input="{ playerId: row.player.id }"
            :confirm="`Naprawdę chcesz zapłacić kaucję za ${row.player.name} (${gold(row.bail)})?`"
          >
            Zapłać {{ gold(row.bail) }}
          </ActionButton>
        </template>
      </DataTable>
    </PageSection>
  </GamePage>
</template>
