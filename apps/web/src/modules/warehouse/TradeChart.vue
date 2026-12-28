<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { computed } from 'vue'

/** Słupki skupu i sprzedaży w kolejnych dniach, od najdawniejszego do dzisiejszego. */
const props = defineProps<{ days: readonly { label: string; sold: number; bought: number }[] }>()

const SERIES = [
  { key: 'sold', label: 'Skup' },
  { key: 'bought', label: 'Sprzedaż' },
] as const
const TICKS = 4
const compact = new Intl.NumberFormat('pl-PL', { notation: 'compact' })

/** Najmniejszy „okrągły” krok osi (1, 2 lub 5 razy potęga dziesięciu), przy którym zmieści się każdy słupek. */
const step = computed(() => {
  const highest = Math.max(1, ...props.days.flatMap((day) => [day.sold, day.bought]))
  const rough = highest / TICKS
  const magnitude = 10 ** Math.floor(Math.log10(rough))
  return Math.max(1, [1, 2, 5, 10].find((factor) => factor * magnitude >= rough)! * magnitude)
})
const ticks = computed(() => Array.from({ length: TICKS + 1 }, (_, index) => index * step.value))
const share = (value: number) => `${(value / (step.value * TICKS)) * 100}%`
const tickLabel = (value: number) => (value < 10_000 ? formatNumber(value) : compact.format(value))
</script>

<template>
  <figure class="chart" aria-label="Wykres skupu i sprzedaży">
    <ul class="legend">
      <li v-for="{ key, label } in SERIES" :key="key"><i class="key" :class="key" /> {{ label }}</li>
    </ul>
    <div class="plot">
      <span v-for="tick in ticks" :key="tick" class="tick" :style="{ bottom: share(tick) }" aria-hidden="true">
        {{ tickLabel(tick) }}
      </span>
      <ol>
        <li
          v-for="(day, index) in days"
          :key="day.label"
          tabindex="0"
          :class="{ late: index >= days.length / 2 }"
          :aria-label="`${day.label}: skup ${formatNumber(day.sold)}, sprzedaż ${formatNumber(day.bought)}`"
        >
          <span v-for="{ key } in SERIES" :key="key" class="bar" :class="key" :style="{ height: share(day[key]) }" />
          <span class="day" aria-hidden="true">{{ day.label }}</span>
          <span class="tip" aria-hidden="true">
            <span v-for="{ key, label } in SERIES" :key="key">
              <i class="line" :class="key" /> <strong>{{ formatNumber(day[key]) }}</strong> {{ label }}
            </span>
          </span>
        </li>
      </ol>
    </div>
  </figure>
</template>

<style scoped>
/* Barwy serii sprawdzone na tle panelu w obu motywach (kontrast i ślepota barw). */
.chart {
  --sold: #1d5c9c;
  --bought: #9c3f00;

  margin: 1rem 0;
  padding-bottom: 1.75rem;
}
:root[data-theme="dark"] .chart {
  --sold: #338ced;
  --bought: #e76624;
}
.sold {
  background: var(--sold);
}
.bought {
  background: var(--bought);
}
.legend {
  display: flex;
  gap: 1.25rem;
  margin: 0 0 1rem;
  padding: 0;
  list-style: none;
}
.key {
  display: inline-block;
  width: 0.75rem;
  height: 0.75rem;
  border-radius: 2px;
}
.plot {
  position: relative;
  height: 14rem;
  margin-inline-start: 3.5rem;
}
.tick {
  position: absolute;
  inset-inline: 0;
  height: 0;
  border-top: 1px solid var(--line-soft);
  color: var(--muted);
  font-size: 0.8rem;
  line-height: 0;
  text-indent: -3.5rem;
  font-variant-numeric: tabular-nums;
}
ol {
  position: absolute;
  inset: 0;
  display: flex;
  margin: 0;
  padding: 0;
  list-style: none;
}
.plot li {
  position: relative;
  display: flex;
  flex: 1;
  gap: 2px;
  align-items: flex-end;
  justify-content: center;
  height: 100%;
  padding-inline: 0.2rem;
  border-radius: 4px;

  &:hover,
  &:focus-visible {
    background: var(--line-soft);
  }
}
.bar {
  flex: 0 1 1.25rem;
  border-radius: 4px 4px 0 0;
}
.day {
  position: absolute;
  top: calc(100% + 0.25rem);
  color: var(--muted);
  font-size: 0.85rem;
}
.tip {
  position: absolute;
  z-index: 1;
  top: 0;
  left: 100%;
  display: none;
  padding: 0.35rem 0.6rem;
  border: 1px solid var(--line);
  border-radius: var(--radius);
  background: var(--field);
  color: var(--text);
  white-space: nowrap;
  pointer-events: none;

  > span {
    display: block;
  }
  .late & {
    right: 100%;
    left: auto;
  }
  li:hover &,
  li:focus-visible & {
    display: block;
  }
}
.line {
  display: inline-block;
  width: 0.9rem;
  height: 3px;
  vertical-align: middle;
}
</style>
