import type { Component } from 'vue'

/**
 * Działania na stronie klanu, które należą do innych modułów. Moduł dokłada je, tworząc
 * `TribeActions.vue` z właściwością `tribe` (tak łotrzykowie włamują się do skarbca).
 */
export const tribeActions = import.meta.glob<Component>('../*/TribeActions.vue', {
  eager: true,
  import: 'default',
})
