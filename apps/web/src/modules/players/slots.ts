import type { Component } from 'vue'

/**
 * Działania na profilu, które należą do innych modułów. Moduł dokłada je, tworząc
 * `ProfileActions.vue` z właściwością `profile`: walka atak, a łotrzykowie swoje sztuczki.
 */
export const profileActions = import.meta.glob<Component>('../{combat,rogue}/ProfileActions.vue', {
  eager: true,
  import: 'default',
})
/** Dopóki moduł walki nie daje własnego przycisku, atak prowadzi na arenę. */
export const attackAtArena = !('../combat/ProfileActions.vue' in profileActions)
