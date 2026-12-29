import type { Quest } from './dsl.ts'
import { adventurersHall } from './quests/adventurers-hall.ts'
import { beautyContest } from './quests/beauty-contest.ts'
import { crumblingWall } from './quests/crumbling-wall.ts'
import { fireAudienceHall } from './quests/fire-audience-hall.ts'
import { fireCity } from './quests/fire-city.ts'
import { fireDecree } from './quests/fire-decree.ts'
import { fireHeralds } from './quests/fire-heralds.ts'
import { fireMarket } from './quests/fire-market.ts'
import { fireMonuments } from './quests/fire-monuments.ts'
import {
  fireAudienceNotice,
  fireJailNotice,
  fireLibraryNotice,
  fireMonumentsNotice,
  fireTempleNotice,
} from './quests/fire-notices.ts'
import { fireWarehouse } from './quests/fire-warehouse.ts'
import { mineGas } from './quests/mine-gas.ts'
import { missingShipsBeggar } from './quests/missing-ships-beggar.ts'
import { missingShipsSailor } from './quests/missing-ships-sailor.ts'
import { prophet } from './quests/prophet.ts'
import { royalEnvoy } from './quests/royal-envoy.ts'
import { sewerBoulder } from './quests/sewer-boulder.ts'
import { sewerCasket } from './quests/sewer-casket.ts'
import { sewerCorridor } from './quests/sewer-corridor.ts'
import { sewerLightning } from './quests/sewer-lightning.ts'
import { sewerShrine } from './quests/sewer-shrine.ts'
import { sewerStudy } from './quests/sewer-study.ts'
import { sewerWanderer } from './quests/sewer-wanderer.ts'
import { sniedziad } from './quests/sniedziad.ts'
import { stomachFever } from './quests/stomach-fever.ts'
import { firstSteps, tutorial } from './quests/tutorial.ts'

/**
 * Wszystkie zadania pod kluczami zapisywanymi w bazie. Gdy w jednym miejscu może się zacząć kilka,
 * pierwszeństwo ma to, które stoi wyżej.
 */
export const QUESTS: Record<string, Quest> = {
  tutorial,
  sniedziad,
  'first-steps': firstSteps,
  'sewer-corridor': sewerCorridor,
  'sewer-boulder': sewerBoulder,
  'sewer-lightning': sewerLightning,
  'sewer-casket': sewerCasket,
  'sewer-wanderer': sewerWanderer,
  'sewer-shrine': sewerShrine,
  'sewer-study': sewerStudy,
  'mine-gas': mineGas,
  'stomach-fever': stomachFever,
  'royal-envoy': royalEnvoy,
  'crumbling-wall': crumblingWall,
  'beauty-contest': beautyContest,
  'adventurers-hall': adventurersHall,
  prophet,
  'missing-ships-sailor': missingShipsSailor,
  'missing-ships-beggar': missingShipsBeggar,
  'fire-city': fireCity,
  'fire-market': fireMarket,
  'fire-warehouse': fireWarehouse,
  'fire-audience-notice': fireAudienceNotice,
  'fire-monuments-notice': fireMonumentsNotice,
  'fire-jail-notice': fireJailNotice,
  'fire-library-notice': fireLibraryNotice,
  'fire-temple-notice': fireTempleNotice,
  'fire-decree': fireDecree,
  'fire-heralds': fireHeralds,
  'fire-monuments': fireMonuments,
  'fire-audience-hall': fireAudienceHall,
}
