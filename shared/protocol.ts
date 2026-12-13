// =============================================================================
// Network protocol (CONTRACT FILE). JSON messages over a WebSocket at path /ws.
// Every message is an object with a `t` discriminator.
// =============================================================================
import type {
  Alliance, ArtifactSlot, BattleAction, BattleEvent, BattleState, BattleSummary, BuildingId,
  ChatMessage, CreatureId, FactionId, GameEvent, Hero, HeroPublic, LeaderboardEntry, MapStatic,
  PlayerPrivate, PlayerPublic, ResourceId, SkillId, SpellId, TimeInfo, TradeOrder, WorldObject,
} from './types';

export const PROTOCOL_VERSION = 1;
export const WS_PATH = '/ws';

/** Reference to an army container. */
export type ArmyRef = { kind: 'hero'; id: string } | { kind: 'garrison'; id: string /* town id */ };

// ----- Client -> Server ------------------------------------------------------------

export type C2S =
  // auth (only these are accepted before authentication)
  | { t: 'register'; name: string; password: string; faction: FactionId }
  | { t: 'login'; name: string; password: string }
  | { t: 'resume'; token: string }
  | { t: 'logout' }
  // adventure map
  /** Move hero toward tile (x,y). Server pathfinds, walks as far as movement allows, stops at the first
   *  interaction (object visit tile, hero, guarded tile). Targeting a monster/hero/enemy town attacks it. */
  | { t: 'move'; heroId: string; x: number; y: number }
  | { t: 'castAdventure'; heroId: string; spell: SpellId }
  | { t: 'levelUp'; heroId: string; skill: SkillId | null }
  | { t: 'equip'; heroId: string; backpackIndex: number }   // move backpack item into its slot (swap)
  | { t: 'unequip'; heroId: string; slot: ArtifactSlot }     // move slot item to backpack
  | { t: 'dismissHero'; heroId: string }
  // towns (hero must be in the town for hero-related actions)
  | { t: 'build'; townId: string; building: BuildingId }
  | { t: 'recruit'; townId: string; creature: CreatureId; count: number; toHero?: boolean }
  | { t: 'hireHero'; townId: string; offer: number }
  | { t: 'trade'; townId: string; give: ResourceId; get: ResourceId; amount: number } // NPC market; amount = units of `give`
  /** Move/merge/swap/split creatures between two armies (same hero, hero<->own garrison when the hero is in
   *  that town, or two own heroes standing within 1 tile of each other). count omitted = whole stack. */
  | { t: 'transfer'; from: ArmyRef; fromSlot: number; to: ArmyRef; toSlot: number; count?: number }
  | { t: 'recruitDwelling'; heroId: string; dwellingId: string; count: number } // hero must stand on the dwelling
  // battle
  | { t: 'battleAction'; battleId: string; action: BattleAction }
  // social
  | { t: 'chat'; channel: 'global' | 'alliance' | 'whisper'; to?: string /* player name */; text: string }
  | { t: 'allianceCreate'; name: string; tag: string }
  | { t: 'allianceInvite'; player: string /* player name */ }
  | { t: 'allianceJoin'; allianceId: string }
  | { t: 'allianceLeave' }
  | { t: 'orderPost'; give: ResourceId; giveAmount: number; want: ResourceId; wantAmount: number }
  | { t: 'orderAccept'; orderId: string }
  | { t: 'orderCancel'; orderId: string }
  | { t: 'requestLeaderboard' }
  // misc
  | { t: 'restart'; faction: FactionId } // only allowed when the player owns no towns
  | { t: 'ping'; ts: number };

export type C2SType = C2S['t'];

// ----- Server -> Client ------------------------------------------------------------

export interface ClientConfig {
  dayLengthMs: number;
  maxHeroes: number;
  heroCost: number; // gold
  turnTimeMs: number; // PvP battle turn timer
  version: number;
}

/** Entity keys: 'o:<objId>' world objects, 'h:<heroId>' heroes, 'p:<playerId>' public players. */
export type SyncEntity =
  | { key: string; type: 'obj'; data: WorldObject }
  | { key: string; type: 'hero'; data: Hero | HeroPublic } // own heroes are full Hero records
  | { key: string; type: 'player'; data: PlayerPublic };

export type S2C =
  | { t: 'authOk'; token: string; playerId: string; name: string }
  | { t: 'authError'; error: string }
  /** Sent once after auth (and after restart): everything needed to build the client state. */
  | { t: 'init'; you: PlayerPrivate; map: MapStatic; explored: string /* base64 bitset, bit i = tile i */; time: TimeInfo; config: ClientConfig }
  /** Incremental view update. Upserts replace the entity wholesale. revealed = newly explored tile indices.
   *  exploredFull (base64 bitset) replaces the whole explored set when present. */
  | { t: 'sync'; upserts: SyncEntity[]; removes: string[]; revealed?: number[]; exploredFull?: string }
  | { t: 'you'; you: PlayerPrivate }
  | { t: 'time'; time: TimeInfo }
  /** Animation hint: hero walked along path (list of [x,y], excluding the start tile). Sent before the sync
   *  that carries the new position. */
  | { t: 'heroPath'; heroId: string; from: [number, number]; path: [number, number][] }
  /** Full battle state for a battle you are in (side = your side, null if spectating), with events since the
   *  previous message for this battle (animate them, then show `battle`). */
  | { t: 'battle'; battle: BattleState; side: 0 | 1 | null; events: BattleEvent[] }
  | { t: 'battleOver'; summary: BattleSummary }
  | { t: 'chat'; messages: ChatMessage[] }
  | { t: 'event'; event: GameEvent }
  | { t: 'notice'; text: string; kind: 'info' | 'good' | 'bad' }
  | { t: 'error'; error: string }
  | { t: 'leaderboard'; entries: LeaderboardEntry[] }
  | { t: 'orders'; orders: TradeOrder[] }
  | { t: 'alliances'; alliances: Alliance[] }
  | { t: 'pong'; ts: number; serverNow: number };

export type S2CType = S2C['t'];

// ----- Validation helpers shared by client & server ------------------------------------

export const NAME_RE = /^[A-Za-z0-9_]{3,16}$/;
export const ALLIANCE_TAG_RE = /^[A-Z0-9]{2,4}$/;
export const MAX_CHAT_LEN = 240;
export const MAX_MESSAGE_BYTES = 16 * 1024;
export const MIN_PASSWORD_LEN = 4;
/** Told at login to a player who holds no town and leads no hero (lost everything, or a retired dormant realm). */
export const NO_REALM_TEXT = 'You hold no town and lead no hero. Open the Menu (top right) and choose Begin anew to raise your banner over a free start site.';
