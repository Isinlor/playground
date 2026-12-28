import { rules } from '@orodlin/shared'
import { z } from 'zod'
import { action, page, router } from '../../core/trpc.ts'
import { findOutpost } from '../outposts/service.ts'
import {
  assassinate,
  assassinationChance,
  assassinationEnergy,
  assassinationRefusal,
} from './assassination.ts'
import { chanceLabel } from './common.ts'
import {
  assassinateBeast,
  beastAssassinationChance,
  beastAssassinationEnergy,
  beastRefusal,
  knownBeasts,
  outpostEspionageChance,
  outpostEspionageEnergy,
  spyOnOutpost,
} from './outposts.ts'
import {
  canChooseTopic,
  ESPIONAGE_TOPICS,
  espionageRefusal,
  playerEspionageChance,
  playerEspionageEnergy,
  spyOnPlayer,
} from './player-espionage.ts'
import { BURGLARY_GOODS } from './player-loot.ts'
import {
  burglaryChance,
  burglaryEnergy,
  burglaryRefusal,
  burgle,
  canChooseLoot,
  pickpocket,
  pickpocketChance,
  pickpocketEnergy,
  pickpocketRefusal,
} from './player-theft.ts'
import { observe } from './scene.ts'
import {
  spyOnTribe,
  tribeEspionageChance,
  tribeEspionageEnergy,
  tribeEspionageRefusal,
} from './tribe-espionage.ts'
import { observeTribe } from './tribe-scene.ts'
import {
  canChooseStore,
  robStore,
  robTreasury,
  storeChance,
  TRIBE_STORES,
  treasuryChance,
  tribeTheftEnergy,
  tribeTheftRefusal,
} from './tribe-theft.ts'

const tribe = z.object({ tribeId: rules.id })
const player = z.object({ playerId: rules.id })
/** Czyn przeciwko graczowi blokuje obu od razu, w stałej kolejności. */
const againstPlayer = action.meta({ locks: 'playerId' })
/** Siedziby klanów stoją w obu miastach, ale nie w Pirackiej Przystani. */
const againstTribe = action.meta({ at: ['altara', 'ardulith'] })

export const rogueRouter = router({
  /** Co łotrzyk może zrobić temu graczowi; null dla innych klas i dla niego samego. */
  playerCrimes: page.input(player).query(async ({ ctx: { db, me }, input: { playerId } }) => {
    if (me.class !== 'rogue' || playerId === me.id) return null
    const scene = await observe(db, me, playerId)
    const { victim } = scene
    const espionageEnergy = playerEspionageEnergy(victim.level)
    const outpost = await findOutpost(db, playerId)
    const beasts = await knownBeasts(db, me.id, playerId)
    return {
      pickpocket: {
        energy: pickpocketEnergy(victim.level),
        chance: chanceLabel(pickpocketChance(scene)),
        refusal: pickpocketRefusal(scene),
      },
      burglary: {
        energy: burglaryEnergy(victim.level),
        chance: chanceLabel(burglaryChance(scene)),
        refusal: burglaryRefusal(scene),
        choice: canChooseLoot(scene),
      },
      espionage: {
        energy: espionageEnergy,
        chance: chanceLabel(playerEspionageChance(scene)),
        refusal: espionageRefusal(scene, espionageEnergy),
        choice: canChooseTopic(scene),
      },
      assassination: {
        energy: assassinationEnergy(victim),
        chance: chanceLabel(assassinationChance(scene)),
        refusal: assassinationRefusal(scene),
      },
      outpost: outpost && {
        energy: outpostEspionageEnergy(outpost.size),
        chance: chanceLabel(outpostEspionageChance(scene, outpost.warriors + outpost.archers)),
        refusal: espionageRefusal(scene, outpostEspionageEnergy(outpost.size)),
      },
      beasts: beasts.map((beast) => ({
        id: beast.id,
        name: beast.name,
        energy: beastAssassinationEnergy(beast),
        chance: chanceLabel(beastAssassinationChance(scene, beast)),
        refusal: beastRefusal(scene, beast),
      })),
    }
  }),
  /** Co łotrzyk może zrobić temu klanowi; null dla innych klas i dla klanowiczów. */
  tribeCrimes: page.input(tribe).query(async ({ ctx: { db, me }, input: { tribeId } }) => {
    if (me.class !== 'rogue') return null
    const scene = await observeTribe(db, me, tribeId)
    if (scene.isOwn) return null
    const theft = { energy: tribeTheftEnergy(scene), refusal: tribeTheftRefusal(scene) }
    return {
      treasury: { ...theft, chance: chanceLabel(treasuryChance(scene)) },
      store: { ...theft, chance: chanceLabel(storeChance(scene)), choice: canChooseStore(scene) },
      espionage: {
        energy: tribeEspionageEnergy(scene),
        chance: chanceLabel(tribeEspionageChance(scene)),
        refusal: tribeEspionageRefusal(scene),
      },
    }
  }),

  pickpocket: againstPlayer
    .input(player)
    .mutation(({ ctx: { actor }, input: { playerId } }) => pickpocket(actor, playerId)),
  burgle: againstPlayer
    .input(player.extend({ goods: z.enum(BURGLARY_GOODS).nullable() }))
    .mutation(({ ctx: { actor }, input: { playerId, goods } }) => burgle(actor, playerId, goods)),
  spyOnPlayer: againstPlayer
    .input(player.extend({ topic: z.enum(ESPIONAGE_TOPICS).nullable() }))
    .mutation(({ ctx: { actor }, input: { playerId, topic } }) => spyOnPlayer(actor, playerId, topic)),
  assassinate: againstPlayer
    .input(player)
    .mutation(({ ctx: { actor }, input: { playerId } }) => assassinate(actor, playerId)),
  spyOnOutpost: againstPlayer
    .input(player)
    .mutation(({ ctx: { actor }, input: { playerId } }) => spyOnOutpost(actor, playerId)),
  assassinateBeast: againstPlayer
    .input(player.extend({ beastId: rules.id }))
    .mutation(({ ctx: { actor }, input: { playerId, beastId } }) =>
      assassinateBeast(actor, playerId, beastId),
    ),

  robTreasury: againstTribe
    .input(tribe)
    .mutation(({ ctx: { actor }, input: { tribeId } }) => robTreasury(actor, tribeId)),
  robStore: againstTribe
    .input(tribe.extend({ store: z.enum(TRIBE_STORES).nullable() }))
    .mutation(({ ctx: { actor }, input: { tribeId, store } }) => robStore(actor, tribeId, store)),
  spyOnTribe: againstTribe
    .input(tribe)
    .mutation(({ ctx: { actor }, input: { tribeId } }) => spyOnTribe(actor, tribeId)),
})
