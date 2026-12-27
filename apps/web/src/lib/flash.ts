import { defineStore } from 'pinia'
import { ref } from 'vue'

export type FlashTone = 'success' | 'info' | 'danger'

/** Komunikat o wyniku ostatniej akcji. Naraz widoczny jest tylko jeden. */
export const useFlash = defineStore('flash', () => {
  const current = ref<{ id: number; text: string; tone: FlashTone } | null>(null)
  let nextId = 1
  let keep = false

  function show(text: string, tone: FlashTone = 'success') {
    current.value = text ? { id: nextId++, text, tone } : null
  }
  /** Komunikat przetrwa najbliższą zmianę strony. */
  function keepForNextPage() {
    keep = true
  }
  function pageChanged() {
    if (!keep) current.value = null
    keep = false
  }
  return { current, show, keepForNextPage, pageChanged }
})
