import { rules } from '@orodlin/shared'
import { z } from 'zod'
import { action, page, router } from '../../core/trpc.ts'
import {
  assassinate,
  assassinationChance,
  assassinationEnergy,
  assassinationRefusal,
} from './assassination.ts'
import { chanceLabel } from './common.ts'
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

const player = z.object({ playerId: rules.id })
/** Czyn przeciwko graczowi blokuje obu od razu, w stałej kolejności. */
const againstPlayer = action.meta({ locks: 'playerId' })

export const rogueRouter = router({
  /** Co łotrzyk może zrobić temu graczowi; null dla innych klas i dla niego samego. */
  playerCrimes: page.input(player).query(async ({ ctx: { db, me }, input: { playerId } }) => {
    if (me.class !== 'rogue' || playerId === me.id) return null
    const scene = await observe(db, me, playerId)
    const { victim } = scene
    const espionageEnergy = playerEspionageEnergy(victim.level)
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
})
