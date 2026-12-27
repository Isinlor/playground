<script setup lang="ts">
import { formatNumber, GENDER_LABELS, RACE_LABELS } from '@orodlin/shared'
import { computed, useId } from 'vue'
import { useMe } from '@/lib/me'
import type { Outputs } from '@/lib/trpc'
import { NONE, placeLabel } from '@/modules/players/labels'
import { PlayerAvatar, PlayerLink, RichText } from '@/ui'

/** Obecny gracz w prawej kolumnie; po wskazaniu pokazuje dymek z podstawowymi danymi. */
const props = defineProps<{
  player: Outputs['shell']['online']['players'][number]
  /** Pokaż opis pod imieniem. */
  described: boolean
}>()
const { me } = useMe()
const tooltips = computed(() => me.value?.preferences.tooltips ?? false)
const tooltipId = useId()
const facts = computed(() => {
  const { role, race, gender, alive, reputation, place } = props.player
  return [
    ['Ranga', role ?? NONE],
    ['Rasa', race ? RACE_LABELS[race] : NONE],
    ['Płeć', gender ? GENDER_LABELS[gender] : NONE],
    ['Status', alive ? 'Żywy' : 'Martwy'],
    ['Reputacja', formatNumber(reputation)],
    ['Miejsce', placeLabel(place)],
  ] as const
})
</script>

<template>
  <div class="online-player">
    <img
      v-if="player.icon"
      class="icon"
      :src="player.icon"
      :alt="player.role ?? ''"
      :title="tooltips ? undefined : (player.role ?? '')"
    />
    {{ ' ' }}
    <PlayerLink :player="player" :aria-describedby="tooltips ? tooltipId : undefined" />
    <div v-if="tooltips" :id="tooltipId" role="tooltip" class="tooltip">
      <PlayerAvatar v-if="player.avatar" :avatar="player.avatar" alt="" />
      <div>
        <strong>{{ player.name }}</strong>
        <div v-for="[label, value] in facts" :key="label">{{ label }}: {{ value }}</div>
      </div>
    </div>
    <RichText v-if="described && player.description" class="muted" :source="player.description" />
  </div>
</template>

<style scoped>
.online-player {
  position: relative;

  .rich {
    margin-bottom: 0.3rem;
    font-size: 0.95rem;
  }
}
.tooltip {
  position: absolute;
  z-index: 20;
  top: 100%;
  right: 0;
  display: none;
  gap: 0.7rem;
  width: max-content;
  max-width: 20rem;
  padding: 0.6rem 0.8rem;
  border: 1px solid var(--line);
  border-radius: var(--radius);
  background: var(--panel);
  box-shadow: var(--shadow);
  pointer-events: none;

  .online-player:hover > &,
  .online-player:focus-within > & {
    display: flex;
  }
  .avatar {
    max-width: 5rem;
    max-height: 7rem;
    margin: 0;
  }
}
</style>
