<script setup lang="ts">
import { formatDecimal, formatNumber, plural } from '@orodlin/shared'
import type { Outputs } from '@/lib/trpc'

/** Pytanie i rozkład głosów. */
const props = defineProps<{ poll: Outputs['polls']['recent'][number]; myVote?: number | null }>()
const votes = (count: number) => `${formatNumber(count)} ${plural(count, 'głos', 'głosy', 'głosów')}`
const isMine = (option: { id: number }) => props.myVote === option.id
</script>

<template>
  <ul class="results" :aria-label="`Wyniki: ${poll.question}`">
    <li v-for="option in poll.options" :key="option.id">
      <span>{{ option.label }}<strong v-if="isMine(option)"> (Twój głos)</strong></span>
      <span class="count">{{ votes(option.votes) }} ({{ option.percent }}%)</span>
      <span class="track" aria-hidden="true"><span class="bar" :style="{ width: `${option.percent}%` }" /></span>
    </li>
  </ul>
  <p>
    Głosowało <strong>{{ formatNumber(poll.votes) }}</strong> mieszkańców, frekwencja
    <strong>{{ formatDecimal(poll.turnout) }}%</strong>.
    <template v-if="poll.daysLeft">
      Ankieta potrwa jeszcze <strong>{{ poll.daysLeft }}</strong> {{ plural(poll.daysLeft, 'dzień', 'dni', 'dni') }}.
    </template>
    <template v-else>Ankieta zakończona.</template>
  </p>
</template>

<style scoped>
.results {
  display: grid;
  gap: 0.6rem;
  padding: 0;
  list-style: none;

  > li {
    display: grid;
    grid-template-columns: 1fr auto;
    gap: 0.15rem 1rem;
  }
}
.count {
  color: var(--muted);
  font-variant-numeric: tabular-nums;
}
.track {
  grid-column: 1 / -1;
  height: 0.55rem;
  border-radius: 1rem;
  background: var(--surface-2);
}
.bar {
  display: block;
  height: 100%;
  border-radius: inherit;
  background: var(--accent);
}
</style>
