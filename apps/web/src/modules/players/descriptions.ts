import { useLocalStorage } from '@vueuse/core'

/** Czy listy obecnych pokazują opisy graczy; wybór pamięta przeglądarka. */
export const useDescriptions = () => useLocalStorage('orodlin.opisy', false)
