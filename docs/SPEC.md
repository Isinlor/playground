# Banners of Aethra — Implementation Spec

A browser-based, persistent, multiplayer fantasy strategy game: adventure map with towns, mines and
monsters; heroes leading armies of creature stacks; turn-based battles on a hex grid; online features
(shared persistent world, PvP, alliances, chat, trading post, leaderboard).

**Originality rule:** everything (name, factions, creatures, heroes, towns, art) is original. Never use
names, characters, art, music or maps from existing commercial games. Mechanics are genre conventions.

---------------------------------------------------------------------------------------------------

## 1. Repository layout and ownership

```
shared/            pure TypeScript game logic, used by client AND server (no DOM, no Node APIs)
  types.ts         CONTRACT: all data types
  protocol.ts      CONTRACT: WebSocket messages
  constants.ts     CONTRACT: tunables
  rng.ts hex.ts grid.ts   CONTRACT: PRNG, battle hex math, map tile helpers
  data/*.ts        CONTRACT: creatures, factions, hero classes, buildings, spells, skills, artifacts
  rules.ts         hero/town/economy rules                         (agent: world-rules)
  pathfinding.ts   adventure-map A*                                (agent: world-rules)
  visibility.ts    vision / fog of war                             (agent: world-rules)
  worldgen.ts      procedural world generation                     (agent: world-rules)
  battle/engine.ts battle state machine                            (agent: battle)
  battle/damage.ts damage formula                                  (agent: battle)
  battle/ai.ts     battle AI                                       (agent: battle)
server/
  types.ts         CONTRACT: server types + module interfaces
  main.ts config.ts context.ts auth.ts persistence.ts session.ts sync.ts game.ts (+ game/*.ts)  (agent: server-core)
  social.ts market.ts leaderboard.ts                                                         (agent: server-social)
  battles.ts battleResults.ts                                                                (agent: server-battles)
client/
  main.ts store.ts net.ts bridge.ts   CONTRACT
  render/*.ts      procedural art (terrain, objects, creatures, heroes, battlefield, town)   (agent: client-art)
  ui/*.ts ui/styles.css  login, HUD, modals (town/hero/exchange/market/...), chat, icons     (agent: client-ui)
  views/adventure.ts views/minimap.ts (+ views/adventure/*)                                  (agent: client-adventure)
  views/battle.ts (+ views/battle/*)                                                         (agent: client-battle)
tests/shared/*.test.ts tests/server/*.test.ts (vitest)   tests/e2e/*.cjs (Playwright)
docs/SPEC.md (this file)  docs/CONTRACT_CHANGES.md
```

Rules for every agent:
- Only create/edit files you own (plus tests under `tests/` named after your module). Other agents work
  in the same tree at the same time.
- CONTRACT files are owned by the lead. If you truly need a change, make it **additive only** (new
  optional field, new helper, new union member), keep it minimal, and append a line to
  `docs/CONTRACT_CHANGES.md` (`- file: change — reason (agent)`).
- TypeScript strict mode. Imports are extensionless relative paths (`'../shared/types'`).
- No new npm dependencies. Available: `ws` (server), `vite`, `vitest`, `tsx`, `esbuild`, `typescript`.
- Do NOT run git commands that change state (no commit/stash/checkout/reset). The lead commits.
- `npx tsc --noEmit` must report no errors in your files. Errors in files owned by other agents that are
  still being written can be ignored.
- `npx vitest run tests/<your tests>` must pass.
- Keep code readable: small functions, comments for non-obvious rules.

---------------------------------------------------------------------------------------------------

## 2. Game rules

### 2.1 Time
- The world runs on a real-time clock. One game day lasts `config.dayLengthMs` (default 3 min).
- `world.day` starts at 1. Week = `floor((day-1)/7)+1`, day of week = `(day-1)%7+1`.
- Day rollover when `now >= dayStartedAt + dayLengthMs`: `day++`, `dayStartedAt += dayLengthMs`. If the
  server was down, process at most 7 missed days, then set `dayStartedAt = now - ((now - dayStartedAt) % dayLengthMs)`.
- **Every new day:** every hero's `movement = heroMaxMovement(hero)`; `mana = min(max, mana + heroManaRegen)`;
  every town `builtToday = false`; wells clear `visitedToday`; every player (online or not) receives
  `dailyIncome`. Online players get a `newDay` event with their income.
- **New week** (new day with day-of-week 1): each town `available[c] += weeklyGrowth(town, tier)` for every
  built dwelling (owned or neutral towns); map dwellings `available = min(available + growth, 2*growth)`
  (growth = creature growth); map monsters `count += ceil(count * 0.1)` (max 999); tavern offers are
  re-rolled; `newWeek` event to online players.

### 2.2 Players
- An account registers with name (`NAME_RE`), password (>= 4 chars) and faction.
- On registration the player claims a random free start-site town (`startSite && owner === null`); if none,
  registration fails with "The world is full". The town becomes the player's faction
  (`faction`, `buildings = START_TOWN_BUILDINGS`, `available` = weekly growth of dwell1 and dwell2,
  new `guildSpells`, new `tavernOffers`, empty garrison) and `homeTownId`.
- Player color: the lowest PLAYER_COLORS index not used by another player (wrap with modulo when all used).
- Starting resources `START_RESOURCES`. Starting hero: random class of the faction (might or magic),
  random unused faction hero name, placed on the town's visit tile, `startingArmy(faction)`.
- **Restart** (`restart` message) is allowed only when the player owns no towns: remove their heroes,
  release their mines/dwellings, cancel their orders, reset resources, claim a new start site as above.

### 2.3 Adventure map
- Square tiles, row-major. Terrain layer, obstacle layer (forest/mountain/rocks are impassable), road layer.
- Water terrain is impassable (no boats). Map edges are impassable.
- Objects occupy their **visit tile** (x,y) plus blocked **footprint tiles** (`OBJECT_FOOTPRINTS`): town
  3x2 with the gate at bottom-center; mine and dwelling 2x2 with entrance at bottom-right; others 1x1.
- Heroes occupy one tile each. Several objects never share tiles. A hero may stand on a visit tile.

**Movement points.** `heroMaxMovement = round((MOVE_BASE + MOVE_PER_SPEED * clamp(slowestSpeed,3,12)) *
(1 + (logistics% + artifactMovement%)/100))`; empty army uses speed `MOVE_DEFAULT_SPEED`.

**Step cost** entering tile `to` from `from`:
- both tiles have a road: `ROAD_COST` (70);
- else `TERRAIN_COST[terrain(to)]`; if that base is > 100, the excess is reduced by the hero's pathfinding
  percentage: `100 + round((base-100) * (1 - pf/100))`;
- diagonal steps cost `round(cost * DIAGONAL_NUM / 100)`;
- a diagonal step is forbidden when BOTH orthogonal neighbors it passes are impassable (no corner cutting
  between two blocked tiles).
- A step may be taken only if `hero.movement >= stepCost`. Movement points are integers.

**Passability for pathfinding** (`buildNavGrid`):
- impassable: water, obstacles, out of bounds, object footprint tiles;
- terminal (may be the last tile of a path, never passed through): object visit tiles, tiles with heroes
  (other than the moving hero), monster tiles, and **guarded tiles** = all tiles in the 8-neighborhood of a
  monster object (zone of control);
- the start tile is always expandable.

**Moving** (`move {heroId, x, y}`), server side:
1. Validate ownership, hero not in battle, target in bounds. Compute path with `findPath`.
2. Walk the path step by step while `movement >= stepCost`. For each next tile:
   - **own hero** there: stop before it; send `meet` event (client opens exchange). 
   - **allied hero**: stop before it (error notice "An allied hero blocks the way").
   - **enemy hero**: stop before it; pay the step cost; start a PvP battle (requires non-empty army; allies
     can never fight).
   - **monster tile**: stop before it; pay the step cost; start a monster battle.
   - **guarded tile** (adjacent to a monster): move onto it (pay), then start a battle with the guarding
     monster (lowest object id if several). The walk ends.
   - **visit tile of an object**: see interactions below. The walk ends.
   - otherwise move onto it.
   - Battles require a non-empty army: with an empty army the hero stops before such a tile with an error.
3. Update `facing` (1 if the last step moved right, -1 if left, unchanged if vertical), explored tiles,
   send `heroPath` to every player who can see any tile of the path, mark dirty.

**Interactions** (hero enters the visit tile):
| object | effect |
|---|---|
| resource | add `amount` to the owner's resources; remove object; `pickup` event |
| chest | add `gold` and grant `xp`; remove; `pickup` event |
| artifact | equip into its slot if empty else backpack (if backpack full: leave it, error); remove |
| mine | set `owner` (if not already the player); `mineCaptured` event to new and old owner |
| dwelling | set `owner`; send `dwelling` event (client opens recruit dialog); recruit via `recruitDwelling` |
| shrine | learn its spell if not known and `canLearnSpell` (level 3 needs Wisdom); `visit` event |
| statue | if hero id not in `visitedBy`: +1 to `stat`, add hero id; `visit` event |
| well | if not visited today: restore mana to max; add to `visitedToday` |
| portal | teleport the hero to the paired portal's tile (or the nearest free passable neighbor) |
| own town | hero stands in the town: learns all guild spells it can (`canLearnSpell`, level <= guild level), mana restored to max if guild >= 1; `townEntered` event |
| allied town | stop before it (cannot enter) |
| unowned start-site town | stop before it: reserved for new players, cannot be entered or attacked |
| enemy / neutral town | a visiting hero on the gate is handled as an enemy hero (PvP). Otherwise, if the garrison has creatures: stop before the gate and start a town battle against the garrison. If the garrison is empty: capture the town and move onto the gate. |

### 2.4 Vision
- Vision radius (Euclidean, a tile is visible if `dx*dx + dy*dy <= (r + 0.5)^2`): hero `heroVision` =
  VISION_HERO + scouting + artifact vision; owned town VISION_TOWN; owned mine VISION_MINE; owned dwelling
  VISION_DWELLING.
- A player's current vision is the union over the player's and all alliance members' sources.
- Everything currently visible becomes explored (persisted bitset per player).
- The client sees: terrain everywhere (it only paints explored tiles); objects with any tile explored
  (current state); its own heroes (full), allied heroes (public), and other heroes standing on currently
  visible tiles (public). All players' public records.
- Foreign towns are sanitized for non-owners: `available = {}`, `guildSpells = []`, `tavernOffers = []`.

### 2.5 Heroes
- Primary stats attack/defense/power/knowledge, start from the hero class. Artifact bonuses add to totals.
- `heroMaxMana = round(knowledge * 10 * (1 + wisdom%/100))`; mana regen per day
  `BASE_MANA_REGEN + mysticism + artifact manaRegen`.
- Morale = leadership + artifact morale − (1 if the army contains living creatures of 2+ different
  factions, neutral counts as a faction), clamped −3..3. Luck = fortune + artifact luck, clamped 0..3.
- **Levels:** `xpForLevel(L) = 600*(L-1) + 200*(L-1)*(L-2)` total xp to reach level L (L1 = 0). Max level 30.
  Each level gained: +1 to a primary stat chosen by class `statWeights` (applied immediately) and a
  `LevelUpChoice` queued with 0–2 skill options. Options: (a) one random owned skill below level 3, (b) one
  weighted-random new skill (`skillWeights`, respecting `factionOnly`) if the hero has < MAX_SKILLS skills.
  If one category is empty, take two from the other when possible. The player answers with `levelUp
  {heroId, skill}` (oldest pending choice first); `skill` must be one of the options (or null only if the
  options list is empty). New skill = level 1; owned skill = +1 level.
- Spells: start spells from class; learned in guilds and shrines. Third-circle spells require Wisdom.
- Artifacts: one per slot, backpack up to BACKPACK_MAX. `equip` swaps backpack item into its slot;
  `unequip` moves to backpack.
- Max heroes per player `config.maxHeroes`. Hire in a town with a tavern: costs `config.heroCost` gold; the
  town's visit tile must be free (otherwise spawn on the nearest free passable tile within 2 tiles, else
  error). The hired hero has full movement and `hireArmy(faction)`; the offer is replaced.
- `dismissHero` removes the hero (army lost). A player must keep at least one hero unless they own a town.
- **Defeat:** the hero is not deleted. `respawnDefeatedHero`: army emptied, moved to the visit tile (or
  nearest free tile) of the owner's town nearest to the battle (home town preferred on ties), else a
  random free passable tile with no monster within 3 tiles; movement 0; mana kept; level/skills kept.
  The **winner of a hero-vs-hero battle takes all the loser's artifacts** into their backpack (as space allows).

### 2.6 Towns
- Buildings in `shared/data/buildings.ts`; one building per town per day (`builtToday`). Requirements must
  be built; cost paid from the owner's resources.
- Income per day: `HALL_INCOME[hallLevel]` gold; treasury +1 of the faction's `treasuryResource`.
  Mines `MINE_INCOME`; Estates skill and artifact `goldPerDay` add gold.
- Dwelling `dwellN` lets the town recruit its faction's tier-N creature. Weekly growth =
  `floor(creature.growth * FORT_GROWTH_MULT[fortLevel])`. Building a dwelling immediately adds one week of
  growth to `available`.
- `recruit` adds creatures to the garrison (or the visiting hero's army with `toHero`): merges into a stack
  of the same creature, else the first empty slot; error if no room. Cost `creature.cost * count`.
- Mage guild: each town has 6 pre-rolled `guildSpells` (2 per circle, ordered by level). Spells with level
  <= built guild level are available.
- Tavern: 2 `tavernOffers` (one of the town's faction, one of any faction), re-rolled weekly.
- NPC market (`trade`): requires a Marketplace in that town. Markets = number of the player's towns with a
  market. Rate (units of `get` per unit of `give`) = `RESOURCE_VALUE[give] / RESOURCE_VALUE[get] *
  min(0.5 + 0.1*(markets-1), 0.8)`; received = `floor(amount * rate)`; must be >= 1.
- Town defense: defenders get `FORT_DEFENSE_BONUS[fortLevel]` defense (BattleSide.defenseBonus).
- Garrison transfers: hero <-> garrison only while the hero stands in that town.
- Capture: owner changes, `available` kept, `builtToday` false. Captured town's faction stays.

### 2.7 Army transfers (`transfer`)
Allowed pairs: same army; hero <-> own hero within Chebyshev distance 1; hero <-> garrison of the own
town it stands in. Semantics: move `count` (default: whole stack) from `from[fromSlot]` to `to[toSlot]`:
empty target slot → place; same creature → merge; different creature and whole stack → swap; otherwise
error. A hero must keep at least one creature (transfers that would empty a hero's army are rejected).
`recruitDwelling` (hero on the dwelling tile): creatures go to the hero's army.

### 2.8 Battles
**Field:** 15x11 pointy-top hexes, odd-r layout (`shared/hex.ts`). Side 0 (attacker) deploys in column 0,
side 1 in column 14. Rows for N stacks (in army slot order): 1:[5] 2:[2,8] 3:[2,5,8] 4:[0,4,6,10]
5:[0,2,5,8,10] 6:[0,2,4,6,8,10] 7:[0,2,4,5,6,8,10]. Obstacles: `rng.int(3,7)` random hexes in columns
2..12 (never on units), placed so both deployment columns stay connected (BFS check, re-roll if not).

**Neutral stack splitting** (done by the server before `createBattle`): `splitMonsterStacks(creature,
count)` → number of stacks k = 1 if count < 5, 3 if < 15, 4 if < 40, else 5 (never more than count);
counts distributed evenly, remainder to the first stacks.

**Turn order:** at round start every living unit resets `acted=false, waited=false, moraleUsed=false`,
`retaliations = unlimitedRetaliation ? 999 : 1`. Queue = living units sorted by effective speed desc,
ties: side 0 first, then lower slot, then lower uid. When a unit's turn starts: `defending=false`,
`movedThisTurn=0`; regenerate (top creature to full hp, `regen` event); negative morale check (skip turn,
`morale` event good=false). **Wait**: the unit moves to the back of the queue (waited units act after all
non-waited ones, in order of ascending speed); a unit may wait once per round. **Defend**: defense x1.3
(rounded up) until its next turn; ends the turn.

**Effective stats** = creature base + hero (attack/defense totals) + effects (Ironhide +4 def, Fury +4 att,
Enfeeble −5 att, Swiftness +3 speed, Mire speed halved (floor, min 1)) + side `defenseBonus` (defense).
Minimum 0 (speed min 1).

**Movement:** ground units move along shortest hex paths through free hexes (not obstacles/units) up to
speed; flying units move to any free hex within hex distance <= speed. The `move` event path lists every
hex stepped (for fliers: start and end only). `movedThisTurn` = hexes moved (path length).

**Melee attack** (`attack {target, from?}`): target must be an enemy; the attacker moves (if needed) to a
free hex adjacent to the target reachable this turn (`from`, or auto-chosen: already adjacent → stay,
else the reachable adjacent hex with the smallest movement distance, ties by lowest index), then strikes.
Retaliation: if the target survives, has `retaliations > 0`, and the attacker lacks `noRetaliation`, it
strikes back once (retaliations−1). `doubleStrike`: a second strike after the retaliation (if both alive).
`breath`: the unit on `hexBehind(attackerHex, targetHex)` (any side, alive) also takes the same damage
(roll separately, `splash` event). `lifeDrain`: after dealing melee damage, heal 50% of it (may revive up
to startCount, `drain` event). `curse`: 30% chance on hit → target gets effect `curse` (−30% damage dealt)
for 2 rounds.

**Ranged** (`shoot {target}`): allowed if `shots > 0` and no enemy is adjacent to the shooter. Damage x0.5 if
hex distance > RANGED_FAR_DISTANCE. No retaliation. Shots−1. A ranged unit attacking in melee deals x0.5
unless `noMeleePenalty`.

**Damage formula** (per strike):
1. base = count x (random int in [min,max] for count <= 10; for count > 10 the average of 10 rolls) —
   `valor` effect: always max.
2. A = attacker effective attack, D = defender effective defense (x1.3 rounded up if defending).
   If A >= D: mult = 1 + 0.05 x (A−D), max 3.0. Else mult = 1 − 0.025 x (D−A), min 0.3.
3. Hero skills: melee x(1 + offense%), ranged x(1 + archery%); target's hero armor x(1 − armor%).
4. Penalties: far shot x0.5, ranged unit in melee x0.5 (unless noMeleePenalty), curse x0.7,
   charge x(1 + 0.06 x movedThisTurn).
5. Luck: chance `LUCK_CHANCE_PER_POINT x luck` → x2 (`lucky: true`). Neutral sides have luck 0.
6. damage = max(1, floor(result)).
Applying damage: total hp = (count−1) x hp + hpTop; subtract; new count = ceil(remaining / hp),
hpTop = remaining − (count−1) x hp; kills = old count − new count. Count 0 → `death` event.

**Morale:** positive: after a unit acts (attack/shoot/move, not wait/defend), chance `0.04 x morale` for one
extra action this round (`morale` event good=true, `moraleUsed` prevents more than one). Negative: chance
`0.04 x |morale|` to skip the turn at turn start. Undead units and neutral sides: morale 0. Side morale =
hero morale (0 without hero).

**Spells:** a side's hero may cast once per round, only during the turn of one of its own units, before
or after that unit acts (casting does not end the turn). Costs mana; must know the spell; adventure
spells cannot be cast in battle.
- firebolt / frost_lance: damage = `spellBaseDamage x (1 + spellDamagePct/100)` to one enemy stack
  (ignores defense; `spellDamage` event).
- storm_chain: full damage to the target, then up to 3 more distinct enemy stacks, each next jump goes to
  the nearest remaining enemy to the previous target and deals half of the previous damage.
- starfall: damage to every living stack (both sides) within hex radius 1 of the target hex.
- valor / ironhide / swiftness / fury (ally) and mire / enfeeble (enemy): add/refresh effect
  `{id, rounds: spellDuration(power), value: SPELL_EFFECT_VALUE[id]}` (`effect` event).
- mending: heal `spellHealAmount(power)` hp (revives up to startCount), removes mire/enfeeble/curse.
Effects tick down at the end of each round (`effectEnd` when removed).

**Retreat:** a side with a hero may retreat at any time during one of its unit's turns: battle ends, the
other side wins (`retreated` set). Retreating hero keeps surviving creatures, is moved like a defeated hero
but WITHOUT losing the army, with movement 0. Sides without a hero cannot retreat.

**End:** a side with no living units loses. After BATTLE_MAX_ROUNDS rounds the defender wins.
`battleOutcome` maps survivors back to army slots, aggregates losses, and sums `killedHp` (hp of creatures
killed by each side, including spell/splash kills).
**XP:** the winning side's hero gains `killedHp[winner]` xp. **Soulharvest:** the winning hero raises
`floor(killedHp[winner] x pct / 100 / thrall.hp)` Cinder Thralls into its army (if there is room).

**AI** (`chooseAIAction`): (1) if the side's hero can cast and a damage spell would kill >= 1 creature or a
buff/debuff targets a high-value stack, cast the best value spell first (once per round); (2) ranged units
able to shoot pick the target maximizing (expected kills x creature value), preferring targets that
threaten them; (3) melee units: among reachable attacks pick the best (expected damage value dealt −
expected retaliation value), else move toward the nearest/most valuable enemy along the path (prefer
staying behind obstacles is not needed); (4) wait if no useful action and not waited yet, else defend.
The AI must always return a legal action and never loop.

**Turn control (server):** human sides act through `battleAction`. PvP/town battles with two human sides:
`turnDeadline = now + config.turnTimeMs` for the active human unit; on timeout the AI acts for that unit
(after 2 consecutive timeouts the side switches to auto). PvE: no deadline, but if no input for
`config.pveIdleAutoMs` the human side switches to auto. Sides marked `auto` (offline defenders, neutral
monsters, players who toggled auto) are played by the AI instantly. The `auto` action toggles it.

**Applying the outcome** (server/battleResults.ts):
- attacker/defender armies := survivors (monster object count := survivors total if monsters win; garrison
  := survivors if defenders win).
- monster battle won by the hero: remove the monster; then, if the hero stands on an object visit tile,
  run that interaction.
- town battle won by the attacker: `captureTown` (hero moves onto the gate).
- loser hero: `respawnDefeatedHero` (unless retreated: keep army, movement 0, moved home);
  in hero-vs-hero battles the winner takes the loser's artifacts only when the loser was defeated (not
  when it retreated).
- xp + soulharvest to the winner hero; player stats; `battleOver` summaries to human participants;
  `attacked`/`townCaptured` events; world announcement for town captures; clear `inBattle`; markDirty.

### 2.9 Online features
- **Chat:** channels global (broadcast + kept in history), alliance (members), whisper (to a player name;
  echo to sender; error if offline). Text trimmed, 1..MAX_CHAT_LEN chars. Rate limit 5 burst, 1 per 0.7 s.
  System announcements (town captures, new players) are `system` messages.
- **Alliances:** create (name 3–24 chars, `ALLIANCE_TAG_RE`, unique name and tag, creator not in an
  alliance), leader invites by player name, invited player joins, leave (leader leaving passes leadership
  to the oldest member; empty alliance is deleted). Max 8 members. Allies share vision, cannot attack each
  other or each other's towns, and use the alliance chat channel.
- **Trading post:** post an order (give X of A for Y of B; A != B; 1..1,000,000 each; escrow X on posting;
  max MAX_OPEN_ORDERS), accept (not your own; pay Y, get X; seller receives Y), cancel (refund), expire
  after ORDER_TTL_MS (refund). Order list broadcast to online players on change.
- **Leaderboard:** `computeScore = 1000 x towns + 250 x mines + Σ heroes 150 x level +
  floor(Σ armyValue(heroes and garrisons) / 200)`. Recomputed every 30 s, stored in PlayerState.score,
  broadcast to online players (top LEADERBOARD_SIZE).
- **Presence:** PlayerPublic.online. Connecting from a second client kicks the first.
- **Newcomer protection:** while `now - player.createdAt < NEWCOMER_PROTECTION_DAYS * dayLengthMs`, other
  players cannot attack that player's heroes or towns (move stops before the target with an error notice).

---------------------------------------------------------------------------------------------------

## 3. Shared module APIs (implementations owned by agents)

### 3.1 shared/rules.ts
```ts
emptyArmy(): Army                                   // 7 nulls
normalizeArmy(army: Army): Army                     // length 7, count<=0 -> null
armyTotal(army: Army): number                       // total creatures
armySlowestSpeed(army: Army): number | null          // null if empty
addToArmy(army: Army, creature: CreatureId, count: number): boolean   // merge or first empty slot; mutates
splitMonsterStacks(creature: CreatureId, count: number): Army
heroArtifactBonus(hero: Pick<Hero,'artifacts'>): Required<ArtifactBonus>
heroTotalStats(hero: Hero): Record<PrimaryStat, number>
heroMaxMana(hero: Hero): number
heroManaRegen(hero: Hero): number
heroMaxMovement(hero: Hero): number
heroVision(hero: Hero): number
heroMorale(hero: Hero): number
heroLuck(hero: Hero): number
heroSpellDamagePct(hero: Hero): number
heroToBattleHero(hero: Hero): BattleHero
skillLevel(hero: Pick<Hero,'skills'>, id: SkillId): number   // 0..3
xpForLevel(level: number): number
levelForXp(xp: number): number
rollLevelUp(hero: Hero, rng: Rng): LevelUpChoice     // for level hero.level+1; caller applies stat + level
applyLevelUpChoice(hero: Hero, skill: SkillId | null): string | null   // consumes hero.levelUps[0]; error or null
canLearnSpell(hero: Hero, spell: SpellId): boolean
terrainStepCost(terrain: TerrainId, pathfindingPct: number): number    // orthogonal, no road
stepCost(map: DecodedMap, fromIdx: number, toIdx: number, pathfindingPct: number): number // 0 = impassable; handles road + diagonal + corner rule
townLevel(town: TownObj, kind: 'hall' | 'fort' | 'guild'): number
weeklyGrowth(town: TownObj, tier: number): number    // 0 if dwelling not built
canBuild(town: TownObj, building: BuildingId, resources: Resources): string | null
hasResources(res: Resources, cost: ResourceCost): boolean
subtractResources(res: Resources, cost: ResourceCost): void
addResources(res: Resources, gain: ResourceCost): void
scaleCost(cost: ResourceCost, n: number): ResourceCost
maxAffordable(res: Resources, cost: ResourceCost): number
npcTradeRate(give: ResourceId, get: ResourceId, markets: number): number
dailyIncome(playerId: string, objects: Iterable<WorldObject>, heroes: Iterable<Hero>): Resources
computeScore(playerId: string, objects: Iterable<WorldObject>, heroes: Iterable<Hero>): number
newHero(p: { id: string; owner: string; name: string; heroClass: HeroClassId; portrait: number; x: number; y: number }): Hero
startingArmy(faction: FactionId, rng: Rng): Army     // tier1 x rng(10,16), tier2 x rng(4,7)
hireArmy(faction: FactionId, rng: Rng): Army         // tier1 x rng(4,8)
rollGuildSpells(rng: Rng): SpellId[]                 // 2 distinct per circle (1,2,3), ordered by level
rollTavernOffers(rng: Rng, faction: FactionId, usedNames: Set<string>): TavernOffer[]  // [own faction, any faction]
```

### 3.2 shared/pathfinding.ts
```ts
interface NavGrid { width: number; height: number; map: DecodedMap; blocked: Uint8Array; terminal: Uint8Array; pathfindingPct: number }
buildNavGrid(map: DecodedMap, objects: Iterable<WorldObject>, heroes: Iterable<{ id: string; x: number; y: number }>,
             opts: { selfHeroId: string | null; pathfindingPct: number }): NavGrid
findPath(nav: NavGrid, from: {x,y}, to: {x,y}): { x: number; y: number }[] | null   // excludes start, includes target; null if unreachable
pathCosts(nav: NavGrid, from: {x,y}, path: {x,y}[]): number[]   // cumulative cost after each step
isGuarded(nav: NavGrid, x, y): boolean; guardsOf(objects, x, y): MonsterObj[]
```
A* with octile heuristic x 70 (admissible with road cost); deterministic tie-breaking.

### 3.3 shared/visibility.ts
```ts
interface VisionSource { x: number; y: number; r: number }
visionSources(playerIds: Set<string>, objects: Iterable<WorldObject>, heroes: Iterable<Hero>): VisionSource[]
computeVisible(width: number, height: number, sources: VisionSource[]): Uint8Array  // 1 byte per tile
revealDisc(bits: Uint8Array /* bitset */, width: number, height: number, x: number, y: number, r: number): number[] // newly set indices
```

### 3.4 shared/worldgen.ts
```ts
interface WorldGenOptions { seed: number; size: number /* width = height, 64..192 */; name?: string }
interface GeneratedWorld { map: MapStatic; objects: WorldObject[]; startTownIds: string[] }
generateWorld(opts: WorldGenOptions): GeneratedWorld
```
Requirements: zones (noise-warped Voronoi), each with a terrain theme; start zones (one start-site town,
unowned, `startSite: true`, faction arbitrary placeholder, `buildings: NEUTRAL_TOWN_BUILDINGS`, empty
garrison) with nearby wood + ore mine and weak guards; neutral towns (garrison sized to medium strength,
`startSite: false`); richer/stronger zones toward the center. Zone borders are mountains/forest with
guarded passages; roads connect towns through passages; some water lakes. Place mines (all 5 types),
resource piles, chests, artifacts (by rarity with distance), map dwellings (tiers 1-4 creatures), shrines
(all spells across the map), statues, wells, portal pairs. Monster strength scales with distance from
start zones (weak near starts, strong in the center). Object ids `o1, o2, ...`. All start towns mutually
reachable (treating monsters as passable). Start town gates and their surrounding 3 tiles are never
guarded. Number of start sites ≈ (size/96)^2 x 12 (min 6). Deterministic for a seed. Map name generated
(e.g. "The Ember Marches"). Generation of a 96x96 world must take < 2 s.

### 3.5 shared/battle/engine.ts, damage.ts, ai.ts
```ts
interface SideInit { playerId: string | null; name: string; color: number; hero: BattleHero | null; army: Army; auto: boolean; defenseBonus?: number }
interface CreateBattleParams { id: string; kind: BattleKind; seed: number; terrain: TerrainId; attacker: SideInit; defender: SideInit }
createBattle(p: CreateBattleParams): { state: BattleState; events: BattleEvent[] }   // starts round 1, first turn
activeUnit(state): BattleUnit | null
unitAt(state, hex): BattleUnit | null
effectiveStats(state, unit): { attack: number; defense: number; speed: number; minDamage: number; maxDamage: number }
reachableHexes(state, uid): Map<number /*hex index*/, number /*distance*/>
movePath(state, uid, to: Hex): Hex[] | null
meleeTargets(state, uid): { target: number; from: Hex[] }[]
canShoot(state, uid): boolean
castableSpells(state, side): SpellId[]
validTargets(state, side, spell): Hex[]
validateAction(state, side, action): string | null
applyAction(state, side, action): BattleEvent[]   // throws Error(message) if invalid; mutates; advances turns/rounds; ends battle
battleOutcome(state): BattleOutcome               // only when status === 'finished'
estimateDamage(state, attackerUid, targetUid, ranged: boolean): { min: number; max: number; kills: [number, number] }  // UI preview
// damage.ts
computeStrikeDamage(state, attacker, target, opts: { ranged: boolean; rng: Rng }): { damage: number; lucky: boolean }
applyDamage(unit, damage, hpPerCreature): number  // returns kills
// ai.ts
chooseAIAction(state, side): BattleAction
```
`applyAction` advances automatically to the next unit (including new rounds) and stops when it is a
unit's turn (any side) or the battle ends. It never runs the AI itself. The `auto` action is ignored by
the engine (returns []). Events must be enough for the client to animate everything that happened.
`BattleState.rng` must be the only randomness source (use `Rng` seeded with it and write back), so a
battle replays identically.

---------------------------------------------------------------------------------------------------

## 4. Server

- Node 20+, `ws` WebSocket server at `WS_PATH` on the same HTTP server that serves the built client
  (`dist/client`, with correct MIME types, SPA fallback to index.html, no path traversal).
  In dev (`npm run dev`) Vite serves the client and proxies `/ws`.
- `server/main.ts` exports `startServer(overrides?: Partial<ServerConfig>): Promise<{ port: number;
  close(): Promise<void>; ctx: ServerContext }>` and runs it when executed directly. Tests start it on port
  0 with a temp `dataDir`.
- Config from env (see ServerConfig comments). Defaults: port 8080, dataDir ./data, mapSize 96.
- **Module factories** (fixed names; stubs exist): `server/battles.ts` `createBattles(ctx): BattleApi`;
  `server/battleResults.ts` `applyBattleOutcome: ApplyOutcomeFn`; `server/social.ts` `createSocial(ctx)`;
  `server/market.ts` `createMarket(ctx)`; `server/leaderboard.ts` `createLeaderboard(ctx)`. The context is
  assembled in `server/context.ts` (server-core): base fields first, then hub/game/battles/social/market/
  leaderboard are created and attached. Modules access other modules only lazily inside methods, never in
  their factory.
- **Persistence:** `data/world.json` and `data/accounts.json`, atomic write (tmp + rename), every
  `saveIntervalMs` when changed and on SIGINT/SIGTERM/close. On start: load or generate a new world.
- **Session:** JSON messages only, max `MAX_MESSAGE_BYTES`; unknown or malformed messages → `error`.
  Before auth only register/login/resume/ping are accepted. Rate limit 30 msgs/s (burst 60) per
  connection. Passwords: `crypto.scrypt` (N=16384) with 16-byte random salt, compared with
  `timingSafeEqual`. Tokens: 24 random bytes hex, max 5 per account.
- After auth: `authOk`, then `game.sendInitialState` (init + full sync + you + time), `battles.sendStateTo`,
  `social.sendInitial`, `market.sendInitial`, `leaderboard.sendTo`.
- **Routing:** battleAction → battles; chat/alliance* → social; order* → market; requestLeaderboard →
  leaderboard; ping → pong; everything else → game.
- **Sync** (`server/sync.ts`): on `markDirty`, flush within 100 ms (max 10 Hz). Per online player compute
  the view (section 2.4), JSON-stringify each entity once per flush, diff against what that connection was
  sent last (`Map<key, json>`), send one `sync` with upserts/removes/revealed. Send `you` when the private
  player JSON changed. Never send another player's private data.
- **Validation:** every numeric input must be a finite integer in range; every id must exist and belong to
  the player where required; never trust client-computed paths/costs.
- **Tick:** every 250 ms: game.tick (days), battles.tick (timers), market.tick, leaderboard.tick.
- All world randomness via `ctx.rng` (persisted state).

---------------------------------------------------------------------------------------------------

## 5. Client

**Layout** (index.html): `#login-root`; `#game-root` = `#top-bar` (resources, date, countdown to next day,
menu buttons), `#main-area` = `#map-wrap` (canvas `#map-canvas`, `#map-tooltip`) + `#side-panel`
(`#minimap-wrap`, `#side-content`: hero list, town list, selected hero summary, buttons), `#bottom-bar`
(status line / event log), `#chat-root` (chat box, collapsible, bottom-left over the map); `#battle-root`
(full-screen battle overlay); `#modal-root`; `#toast-root`. The side panel is ~260 px wide, top bar
~44 px, bottom bar ~32 px; the map fills the rest (the adventure view sizes its canvas to `#map-wrap` with a
ResizeObserver and devicePixelRatio).

**Module entry points** (called by client/main.ts):
- `mountLogin(root, store, net): { destroy(): void }` — title art, login/register tabs, faction picker
  cards (name, description, creature lineup sprites), connection status, error display.
- `installModals(store, net, bridge)` — implements bridge.open* (town screen, hero screen, exchange,
  dwelling recruit, spellbook, market (NPC + trading post), alliance, leaderboard, kingdom overview,
  level-up, info popup, toast, closeModals, isModalOpen).
- `mountHud(store, net, bridge)` — top bar, side content, bottom bar, chat, online players list,
  reconnecting banner, level-up prompts, toasts for events/notices/errors, keyboard shortcuts
  (H hero screen, T town, M market, C chat focus, Space/N next hero, Esc close).
- `new AdventureView(canvas, store, net, bridge)` — implements bridge.centerMap.
- `mountMinimap(container, store, bridge)`.
- `new BattleView(root, store, net, bridge)` — shows itself on store 'battle', hides after the result.

**Adventure view behavior:** camera follows the selected hero; drag or arrow keys / WASD pan; edge
scroll optional. Draw order per frame: terrain chunks (rows top to bottom), animated water, path preview,
objects + heroes sorted by y (then x), selection ring, fog (unexplored = black with soft noisy edges;
explored but not visible = darkened 45%), hover highlight. Left click on own hero/town selects it (town:
opens town screen on second click or double click). Left click on a tile with a hero selected: first
click shows the path preview (footsteps; green within today's movement, red beyond; final marker shows
action: move / attack sword / pick up hand / enter), clicking the same tile again sends `move`. Right
click: info popup via bridge.showInfo. Hover: tooltip with tile/object/hero name. Hero movement is
animated along `heroPath` (~6 tiles/s), the camera follows own heroes. Event `townEntered` opens the
town screen, `meet` opens exchange, `dwelling` opens recruit (UI module listens to store events).
Monsters show a count badge with genre-style descriptors (Few 1-4, Several 5-9, Pack 10-19, Lots 20-49,
Horde 50-99, Throng 100-249, Swarm 250-499, Legion 500+).

**Battle view behavior:** full-screen; painted background for the terrain; hex grid (subtle outlines);
reachable hexes of the active unit highlighted; hover shows cursor intent (move boots / sword with attack
direction from the hovered hex sector / bow for shooting / blocked) and a damage estimate tooltip
(`estimateDamage`); units drawn with `drawCreature` facing the enemy, stack count plates (side color),
active unit glow; turn-order bar at the bottom; hero portraits in the top corners with name/stats/mana;
buttons: Wait, Defend, Spellbook (bridge.openSpellbook mode 'battle', then target selection),
Auto, Retreat (confirm), with keyboard shortcuts (W, D, S, A, R). Animate events sequentially (move along
path, attack lunge + hit flash + floating damage numbers, projectiles for shots, spell effects, deaths
fade to corpse), then apply the new state. Combat log panel. PvP turn timer when `turnDeadline` is set.
On `battleOver`: result dialog (victory/defeat, casualties both sides, xp, raised thralls) → close returns
to the map.

**Visual style** (applies to all art and UI): rich storybook high-fantasy, painterly. Light from the
top-left, soft shadows to the bottom-right, colored outlines (darker shade of the fill, not pure black),
gradients for volume, subtle noise/texture, saturated but harmonious palettes per terrain/faction. UI:
dark carved wood / leather panels (`#2b1d12`..`#4a3220`) with gold trim (`#c9a24a`, highlight `#f3d98b`,
shadow `#6b4e1e`), parchment (`#e8d8b0`) for text-heavy areas, serif fonts (`Georgia, 'Palatino
Linotype', 'Book Antiqua', serif`), small-caps headings, beveled buttons with gold frames. Everything is
drawn procedurally on canvas (no image files). Cache expensive drawings in offscreen canvases.

**E2E hooks:** `window.__game = { store, net, bridge }`. Keep stable element ids/classes for important
controls (document them at the top of client/ui/hud.ts and client/ui/modals.ts), e.g. `#btn-login`,
`#btn-register`, `#login-name`, `#login-pass`, `.faction-card[data-faction=...]`,
`#chat-input`, `.town-build-btn[data-building=...]`, `#battle-btn-auto`, `#battle-result-close`.

---------------------------------------------------------------------------------------------------

## 6. Testing
- Shared: unit tests for hex math, pathfinding (costs, terminal tiles, guards, corner rule), visibility,
  worldgen (determinism, connectivity, counts, < 2 s), rules (xp table, level-up options, movement, income,
  build checks, trade rates), battle engine (deployment, turn order, wait/defend, retaliation, abilities,
  spells, ranged rules, damage bounds, determinism, every AI-vs-AI battle terminates with a winner,
  outcome mapping).
- Server: start on port 0 with a temp dir and small map, connect real `ws` clients: register/login/resume,
  move + pickup, build/recruit, monster battle with auto, PvP battle with offline defender, day rollover
  with short `dayLengthMs`, chat, alliance, trading, persistence round-trip, invalid input rejection.
- E2E (Playwright, `tests/e2e/*.cjs`, `require('playwright')`): build, start server, two browser contexts
  register, see each other, chat, move, open town, build, fight, screenshots.
