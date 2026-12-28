<script setup lang="ts">
import { formatNumber, isTown, PLACES, type PlaceKey } from '@orodlin/shared'
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, GamePanel, PlayerAvatar } from '@/ui'
import QuickBank from './QuickBank.vue'

const props = defineProps<{ me: NonNullable<Outputs['shell']['me']> }>()
const logout = useAction((api) => api.auth.logout, { onSuccess: () => window.location.assign('/') })
const setTheme = useAction((api) => api.shell.setTheme)

const inTown = computed(() => isTown(props.me.location))
const character: PlaceKey[] = [
  'stats',
  'equipment',
  'riches',
  'spellbook',
  'fightLogs',
  'achievements',
  'notes',
  'account',
]
const land: PlaceKey[] = [
  'map',
  'residents',
  'ranking',
  'landStats',
  'bestiary',
  'encyclopedia',
  'help',
  'changes',
  'vote',
]
const panels = computed(() =>
  [
    { to: '/panel/administracja', label: 'Panel administracyjny', can: 'adminStuff' as const },
    { to: '/panel/ksiecia', label: 'Panel księcia', can: 'princeStuff' as const },
    { to: '/panel/sedziego', label: 'Panel sędziego', can: 'judgeStuff' as const },
    { to: '/panel/karczmarza', label: 'Panel karczmarza', can: 'innkeeperStuff' as const },
    { to: '/panel/mistrza-gry', label: 'Panel Mistrza Gry', can: 'gamemasterStuff' as const },
    { to: '/panel/techniczny', label: 'Panel techniczny', can: 'techStuff' as const },
    { to: '/panel/role', label: 'Rangi i uprawnienia', can: 'viewGroups' as const },
  ].filter((panel) => props.me.permissions.includes(panel.can)),
)
</script>

<template>
  <GamePanel :title="me.name" class="side">
    <PlayerAvatar v-if="me.avatar" :avatar="me.avatar" />
    <ul>
      <li><RouterLink to="/start">Start</RouterLink></li>
      <li><RouterLink to="/wiadomosci">Wiadomości</RouterLink> <span v-if="me.unreadMail" class="badge" data-testid="unread-mail">{{ me.unreadMail }}</span></li>
      <li><RouterLink to="/dziennik">Dziennik</RouterLink> <span v-if="me.unreadLog" class="badge" data-testid="unread-log">{{ me.unreadLog }}</span></li>
      <li v-for="place in character" :key="place"><RouterLink :to="PLACES[place].path">{{ PLACES[place].label }}</RouterLink><template v-if="place === 'achievements'"> ({{ me.achievements.done }}/{{ me.achievements.all }})</template></li>
      <li v-if="me.class === 'rogue'"><RouterLink to="/przebranie">Zmień przebranie</RouterLink></li>
      <li v-if="me.healingCost"><RouterLink to="/uzdrowiciel">Uzdrowiciel</RouterLink> ({{ formatNumber(me.healingCost) }} zł)</li>
      <li><RouterLink to="/odpoczynek">Odpoczynek</RouterLink></li>
    </ul>
  </GamePanel>
  <GamePanel v-if="inTown" title="Szybki skarbiec" class="side">
    <QuickBank :gold="me.gold" :bank="me.bank" />
  </GamePanel>
  <GamePanel v-if="me.tribe" title="Klan" class="side">
    <ul><li><RouterLink to="/moj-klan">{{ me.tribe.name }}</RouterLink></li><li><RouterLink to="/moj-klan/forum">Forum klanu</RouterLink></li></ul>
  </GamePanel>
  <GamePanel v-if="me.preferences.links.length" title="Własne odnośniki" class="side">
    <ul>
      <li v-for="link in me.preferences.links" :key="link.url">
        <RouterLink v-if="link.url.startsWith('/')" :to="link.url">{{ link.label }}</RouterLink>
        <a v-else :href="link.url" target="_blank" rel="noopener noreferrer">{{ link.label }}</a>
      </li>
    </ul>
  </GamePanel>
  <GamePanel title="Kraina" class="side">
    <ul>
      <li v-for="place in land" :key="place"><RouterLink :to="PLACES[place].path">{{ PLACES[place].label }}</RouterLink></li>
      <li v-for="panel in panels" :key="panel.to"><RouterLink :to="panel.to">{{ panel.label }}</RouterLink></li>
    </ul>
  </GamePanel>
  <div class="actions">
    <ActionButton :action="logout" variant="quiet small" :input="undefined">Wyloguj</ActionButton>
    <ActionButton :action="setTheme" variant="quiet small" :input="{ theme: me.preferences.theme === 'dark' ? 'light' : 'dark' }">
      {{ me.preferences.theme === 'dark' ? 'Jasne kolory' : 'Ciemne kolory' }}
    </ActionButton>
  </div>
</template>
