<script setup lang="ts">
/** Karty na stole; `null` to karta zakryta. */
defineProps<{ label: string; cards: (string | null)[] }>()

const RANKS: Record<string, string> = {
  two: 'Dwójka',
  three: 'Trójka',
  four: 'Czwórka',
  five: 'Piątka',
  six: 'Szóstka',
  seven: 'Siódemka',
  eight: 'Ósemka',
  nine: 'Dziewiątka',
  ten: 'Dziesiątka',
  jack: 'Walet',
  queen: 'Dama',
  king: 'Król',
  ace: 'As',
}
const SUITS: Record<string, string> = { clubs: 'trefl', diamonds: 'karo', hearts: 'kier', spades: 'pik' }
function nameOf(card: string | null): string {
  if (card === null) return 'Zakryta karta'
  const [rank, suit] = card.split('_') as [string, string]
  return `${RANKS[rank]} ${SUITS[suit]}`
}
</script>

<template>
  <ul class="cards-row" :aria-label="label">
    <li v-for="(card, index) in cards" :key="index">
      <img :src="`/images/cards/${card ?? 'back_card'}.png`" :alt="nameOf(card)" :title="nameOf(card)" width="72" height="96" />
    </li>
  </ul>
</template>

<style scoped>
.cards-row {
  display: flex;
  flex-wrap: wrap;
  gap: 0.5rem;
  min-height: 6rem;
  padding: 0;
  list-style: none;
}
</style>
