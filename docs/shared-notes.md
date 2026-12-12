# Shared module notes (from the builders and reviewers)


## battle

### Builder notes

SERVER BATTLE MANAGER
- createBattle(params) returns {state, events}.
  - Unit uids start at 1, attacker units first; each unit keeps its army slot.
  - Pass auto:true for neutral sides (playerId null). Neutral sides have morale and luck 0 and cannot cast or retreat.
  - Split neutral stacks (splitMonsterStacks, SPEC) before calling createBattle.
  - defenseBonus (fort) is floored and added to every unit of that side.
  - If either army is empty, the battle is already finished (status 'finished', 'end' event), so check status right away.
- Heroes are deep-copied into state.sides[s].hero. Mana spent in battle is only there: after the battle, write state.sides[s].hero.mana back to the world hero.
- Driving the battle: after createBattle and after every human applyAction, loop while status==='active' and state.sides[activeUnit(state)!.side].auto is true. Each pass calls a = chooseAIAction(state, side) and appends applyAction(state, side, a).
  - applyAction itself never runs the AI. It stops at the next unit's turn (either side) or at the end.
  - A 'cast' does NOT end the unit's turn (one cast per side per round), so the AI may be asked twice for the same unit. It cannot loop.
- chooseAIAction:
  - Is pure: it leaves state unchanged.
  - Always returns an action that passes validateAction, falling back to defend.
  - Returns {type:'defend'} if it is not that side's turn.
  - Typical decision is under 1 ms; worst seen is about 7 to 10 ms under parallel test load. A whole AI-vs-AI battle takes about 2.7 ms.
  - Use it on turn timeouts for human units too.
- turnDeadline is never set by the engine; it is only cleared to null on finish. The server sets it each turn.
- 'auto' action: validateAction returns null and applyAction returns [] and changes nothing. The server toggles state.sides[side].auto itself, then restarts the AI loop if it is now that side's turn.
- validateAction(state, side, action) returns exactly the message applyAction would throw as an Error. applyAction validates before changing anything, so state is untouched when it throws. Unit-targeted actions use uids; spells target a Hex (see validTargets). Example messages: 'Not your turn', 'Cannot move there', 'A spell was already cast this round', 'Not enough mana', 'Only a side led by a hero can retreat'.
- Retreat: allowed for a side with a hero on that side's turn. It sets retreated, makes the other side the winner, and emits 'retreat' then 'end'.
- Ending: after 60 completed rounds (BATTLE_MAX_ROUNDS) the defender (side 1) wins. If both sides are wiped out at once (e.g. starfall), the defender wins.
- When status==='finished', call battleOutcome(state); it throws otherwise.
  - survivors is [Army, Army], each length 7, original slots, null for empty slots. The retreating side's survivors are in survivors[retreated].
  - losses are totalled per creature id as startCount - count, so creatures revived by drain or mending are not losses.
  - killedHp[s] is the total hp of creatures the OTHER side lost, from any source (spells, splash, retaliation). Use killedHp[winner] for XP and soulharvest.
- State is plain JSON. Persist all of it, including rng: the same seed plus the same actions replays to identical events and state.

CLIENT BATTLE VIEW
- Events come in causal order. Animate them in sequence, then adopt the new state.
- Round and turn events:
  - 'effectEnd' events for expiring effects come right BEFORE the next 'round'.
  - 'turn' {uid} means this unit is now active. It can be followed by 'regen' (top creature healed; only on a unit's first turn of a round) and/or by 'morale' good:false, which means the turn is skipped and another 'turn' follows.
  - 'morale' good:true comes after a move, attack or shot and is followed by another 'turn' for the same uid: an extra action, during which wait is not allowed.
- 'move'.path includes the start hex. Ground units step hex by hex; fliers get [start, end], so animate a flight. A melee attack that needs movement emits 'move' first.
- Attack sequence: 'attack' (then 'death', 'splash' + 'death', 'drain', or curse 'effect' as they apply), then the retaliation 'attack' with retaliation:true and its own extras, then a second 'attack' for doubleStrike.
  - 'damage' is the full rolled damage and can exceed the stack's hp. 'kills' is authoritative. lucky:true means show a luck flourish.
  - 'death' comes right after the lethal hit. Dead units stay in state.units with count 0 and empty effects, so filter them out. No 'effectEnd' is emitted on death.
- 'shoot' can be followed by 'death' and/or a curse 'effect'.
- 'cast' {side, spell, target hex, targets uids, primary first, storm chain in jump order} comes before the per-target events: 'spellDamage' (+ 'death'), 'heal' + 'effectEnd' (mending removes mire, enfeeble, curse), or 'effect' {rounds}. No 'turn' follows a cast unless the active unit died.
- 'retreat' comes before 'end'. 'end' is always the last event.
- Helpers (pure, use no rng), all exported from engine.ts:
  - activeUnit, getUnit, unitAt (living units only).
  - reachableHexes(state, uid): Map of hex index to distance, excluding the unit's own hex.
  - movePath(state, uid, to) for path previews.
  - meleeTargets(state, uid): [{target, from: Hex[]}]. from[0] is the hex the engine picks when an attack omits 'from'.
  - canShoot (has shots and no adjacent enemy).
  - castableSpells(state, side): empty unless it is that side's unit's turn.
  - validTargets(state, side, spell): hexes; a 'hex'-target spell gets all 165 hexes.
  - estimateDamage(state, attackerUid, targetUid, ranged, from?): min/max/kills without luck, retaliation or second strike. For melee, the charge bonus is based on `from` or the auto hex.
  - effectiveStats(state, unit): defense includes the defend and fort bonuses; Valor makes min equal max.
  - Also exported: hexNeighborIndices, blockedHexes (Uint8Array of HEX_COUNT), DEPLOY_ROWS, STORM_CHAIN_JUMPS, STARFALL_RADIUS.
- state.queue[0] is always the active unit. The queue is rebuilt after every action, so Swiftness or Mire can reorder it mid-round. Units that waited go last, in ascending speed.
- damage.ts also exports CURSE_CHANCE/CURSE_ROUNDS/CURSE_DAMAGE_PCT, CHARGE_PCT_PER_HEX, LIFE_DRAIN_PCT, FAR_SHOT_PCT, MELEE_PENALTY_PCT, sideMorale, sideLuck, luckChance, spellDamage(hero, spell) (for tooltips), computeStrikeDamage and applyDamage.

ADDITIONS TO THE SPEC SIGNATURES (optional, backward-compatible, in my own files)
- estimateDamage takes an optional 5th parameter, from?: Hex.
- computeStrikeDamage's opts also accept optional retaliation and lucky.

RULE CHOICES WHERE THE SPEC WAS SILENT
- Regeneration happens at the start of a unit's first turn each round (not again after waiting).
- Defend lasts until the unit's next first turn, which can be in the next round.
- Charge is +6% per hex moved in this activation (hex distance for fliers) and does not apply to retaliation.
- Breath hits whatever unit, of either side, stands behind the target. It rolls its own damage but reuses the main strike's luck, and it also applies on retaliation.
- lifeDrain heals 50% (rounded down) of the hp actually removed and can revive up to the starting count.
- Curse has a 30% chance on every melee strike (retaliation included) and every shot, lasts 2 rounds, and refreshes rather than stacks.
- A unit can wait once per round.

### Reviewer notes (latest, authoritative)

createBattle(p) returns { state, events }. The events are: 'round' 1, the first 'turn', and any 'regen' or bad-morale skip ('turn', then 'morale' good=false, then the next 'turn'). state.killedHp starts at [0,0]. If either army has no creatures the battle is already finished, with events [{type:'end', winner}].
applyAction(state, side, action) checks the action with validateAction. If it is invalid it throws Error(the same message) and changes nothing. If it is valid it updates the state, moves on to the next unit's turn (either side) or the end, and returns the events. validateAction never throws, even for malformed network input. 'auto' returns [] (the server handles it).
Casting does NOT end the turn: after a 'cast', the same unit is still active. Server loop for auto sides: while (state.status === 'active' && state.sides[activeUnit(state)!.side].auto) { const s = activeUnit(state)!.side; applyAction(state, s, chooseAIAction(state, s)); }. On a human turn timeout, keep applying chooseAIAction until activeUnit(state)?.uid changes or the battle ends. That takes at most one cast plus one unit action ('wait' also passes the turn).
chooseAIAction(state, side) never uses the rng and leaves the state unchanged. While evaluating it briefly swaps unit.effects and puts them back, so do not pass a frozen state. Only call it for the active side: when it is not that side's turn it returns {type:'defend'}, which applyAction would reject.
battleOutcome(state) works only when status === 'finished'. survivors are mapped back to the original 7 slots. losses are net, aggregated by creature, so revived creatures are not losses. killedHp[s] is the hp of ENEMY creatures killed by side s as it happened (melee, retaliation, shots, breath splash, spells). Friendly fire counts for nobody, and kills of creatures revived later still count. Use killedHp[winner] for XP and Soulharvest.
BattleState.killedHp is a new optional contract field maintained by the engine. Clients may display it; nothing outside the engine should write it.
estimateDamage(state, attackerUid, targetUid, ranged, from?) takes an optional 'from' hex: the melee strike hex, which sets the charge bonus. The result excludes luck, retaliation and second strikes. effectiveStats is re-exported from damage.ts; its defense includes the fort bonus and the x1.3 defend bonus.
createBattle copies the hero record. Mana spent during the battle is in state.sides[i].hero.mana and must be written back to the world hero afterwards. Non-finite hero numbers are treated as 0.
Event details:
- 'move'.path includes the start hex; for fliers it is [start, end].
- 'attack'.damage is the nominal damage and can exceed the stack's remaining hp; kills is exact.
- 'splash' comes right after the strike that caused it, including retaliations.
- 'turn' is emitted for every activation: a fresh turn, a waited unit resuming, and a morale bonus action (preceded by 'morale' good=true).
- 'effectEnd' events for expiry come just before 'round'. Mending emits 'heal', then 'effectEnd' for each debuff it removes.
- A death clears the unit's effects without 'effectEnd' events.
state.queue[0] === state.active. The queue is recomputed after every action, so Swiftness and Mire reorder the rest of the round.
Extra exports useful to the UI: getUnit, isBattleHex, blockedHexes, hexNeighborIndices, stormChainPlan (preview of chain targets), deploymentConnected, DEPLOY_ROWS, STARFALL_RADIUS, STORM_CHAIN_JUMPS, MENDING_CLEARS.
Battle states can be saved as JSON mid-battle: continuing from a JSON copy replays the same events and AI choices (tested).


## world-rules

### Builder notes

shared/rules.ts (pure; client previews and server use the same functions):
- zeroResources(): Resources; weekOfDay(day): number; dayOfWeek(day): number
- emptyArmy(): Army; normalizeArmy(army): Army (copy with 7 slots, count<=0 becomes null); cloneArmy(army); armyTotal(army); armyIsEmpty(army); armySlowestSpeed(army): number|null; armyFactionCount(army)
- addToArmy(army, creature, count): boolean. Merges into the first stack of the same creature, else the first empty slot. Mutates by replacing stack objects. Returns false and changes nothing if there is no room or count<=0.
- splitMonsterStacks(creature, count): Army (SPEC 2.8 thresholds)
- factionCreature(faction, tier): CreatureId; creatureTier(id); creaturesOfTier(tier, includeNeutral=true): CreatureDef[]
- emptyArtifactBonus(); heroArtifactBonus(hero: Pick<Hero,'artifacts'>) counts only artifacts equipped in their matching slot (backpack ignored); heroTotalStats(hero); skillLevel(hero, id) returns 0..3
- heroMaxMana; heroManaRegen; heroMaxMovement (an empty army uses speed 6); heroVision; heroMorale (-1 when 2+ factions among living stacks, neutral counts as one; clamped -3..3); heroLuck (0..3); heroSpellDamagePct; heroToBattleHero(hero): BattleHero
- xpForLevel(L); levelForXp(xp), capped at 30
- rollLevelUp(hero, rng): LevelUpChoice. Does not mutate the hero.
- processLevelUps(hero, rng): LevelUpChoice[]. For each level earned by hero.xp: applies +1 stat, sets the level, pushes to hero.levelUps. Returns the new choices.
- applyLevelUpChoice(hero, skill|null): string|null. Consumes levelUps[0]. `null` is accepted only when none of the offered options can still be applied.
- canLearnSpell(hero, spell): third-circle spells need Wisdom. Does NOT check whether the spell is already known.
- availableGuildSpells(town)
- isPassableTile(map, idx); terrainStepCost(terrain, pf); diagonalCost(orth); stepCost(map, fromIdx, toIdx, pf): 0 means impossible (bounds, adjacency, passability, corner rule; roads only when both tiles have one)
- townLevel(town, 'hall'|'fort'|'guild'); dwellingBuilding(tier); dwellingTier(building); weeklyGrowth(town, tier)
- applyWeeklyGrowth(town): the new-week step for towns
- growDwelling(d): min(avail+g, 2g); growMonster(m): +ceil(10%), max 999
- canBuild(town, building, resources): string|null. Messages: 'Unknown building', 'Already built', 'Only one building can be constructed per day', 'Requires <names>', 'Not enough resources'. Ownership is the caller's check.
- applyBuilding(town, building): pushes the building and sets builtToday. A dwelling adds one week of growth immediately. Resources are NOT deducted (call subtractResources).
- prepareStartTown(town, faction, ownerId, rng, usedNames = new Set()): sets owner, faction, START_TOWN_BUILDINGS, empty garrison, available = one week of growth, builtToday=false, new guildSpells and tavernOffers. Keeps the name and startSite. Pass the hero names in use as usedNames.
- hasResources, subtractResources, addResources, scaleCost, maxAffordable (returns Infinity for a free cost)
- npcTradeRate(give, get, markets): 0 without a market or when give===get
- npcTradeAmount(give, get, amount, markets): exact integer floor(amount*rate). The server must use this rather than multiplying the rate itself, and must require the result >= 1.
- dailyIncome(playerId, objects, heroes): Resources; computeScore(playerId, objects, heroes)
- newHero({id, owner, name, heroClass, portrait, x, y, army?}): mana and movement start full for the given army. Recompute movement if you set the army afterwards.
- startingArmy(faction, rng); hireArmy(faction, rng); rollGuildSpells(rng); toRoman(n)
- pickHeroName(faction, usedNames, rng): does not mutate usedNames. When all names are taken it returns "<name> II", then III and so on.
- rollTavernOffers(rng, faction, usedNames): [own faction, any faction], two distinct unused names, does not mutate usedNames
- recruitCost(creature, count); isCreatureId(id)

shared/pathfinding.ts:
- NavGrid {width, height, map, blocked, terminal, pathfindingPct, guarded, monster, occupied, orthoCost, diagCost}; Point {x,y}
- buildNavGrid(map, objects, heroes: Iterable<{id,x,y}>, {selfHeroId, pathfindingPct})
- findPath(nav, from, to): Point[]|null. Excludes the start, includes the target. Returns [] when from===to, null for a blocked, out-of-bounds or unreachable target. The start tile is always expandable.
  - Attack-approach exception: when the target is a monster tile, the path may step onto it from an adjacent tile that is terminal only because it is guarded (not one holding an object or hero). The server walk stops on that guarded tile anyway and fights the lowest-id guard, as SPEC says.
- pathCosts(nav, from, path): cumulative stepCost after each step. An impossible step gives Infinity for itself and every later entry.
- affordableSteps(costs, movement): number of leading steps that fit
- isGuarded(nav, x, y); guardsOf(objects, x, y): monsters exactly one tile away (Chebyshev), sorted lowest id first ('o2' before 'o10'); compareObjectIds(a, b)
- nearestFreeTile(nav, x, y, maxRadius, {allowGuarded?}): Point|null. Searches ring by ring, then by Euclidean distance, then by tile index. Use it for hire, portal-exit and respawn spots.
- Searches share module-level scratch buffers: not re-entrant, which is fine single-threaded.

shared/visibility.ts:
- VisionSource {x,y,r}
- visionSources(playerIds: Set<string>, objects, heroes): heroes use heroVision; owned towns 6, mines 2, dwellings 2, centred on visit tiles
- computeVisible(w, h, sources): Uint8Array, 1 byte per tile
- revealDisc(bits, w, h, x, y, r): newly set indices, ascending
- markExplored(bits, visible): newly set indices
- isObjectExplored(obj, bits, w, h): true if any tile of the object (visit or footprint) is explored
- isTileVisible(visible, w, h, x, y)

shared/worldgen.ts:
- WorldGenOptions {seed, size, name?}: size is clamped to 64..192, seed is converted with >>>0
- GeneratedWorld {map, objects, startTownIds}
- generateWorld(opts): deterministic, never throws
- generateWorldWithDebug(opts): {world, debug: WorldGenDebug {attempts, zoneOf, zones[{id, role:'start'|'neutral'|'center'|'lake', level, theme, area, x, y, neighbors}], passes[{a,b,x,y,level,forced}], leaks, timings}}
- startSiteCount(size) = max(6, round((size/96)²·12))
- validateWorld(world): string[] of problems; empty means valid. Structural problems (ids, tiles, overlaps) are returned before the other checks run.

World facts for the server and client:
- Object ids run o1..oN in creation order. The next free id is `o${objects.length+1}`.
- Start sites: owner null, startSite true, placeholder faction, NEUTRAL_TOWN_BUILDINGS, empty garrison, available {}, rolled guildSpells and tavernOffers. Their names are generic site names (not faction town names). Call prepareStartTown when a player claims one.
- Neutral towns: random faction, startSite false, garrison of tiers 1-4 at medium strength (5000-12000), available = one week of growth, tavern and guild rolled.
- Mines and dwellings are unowned. Monsters have counts 4..60. Every map has 1-3 portal pairs (target = paired id). Shrines cover all spells and all 5 mine types exist.
- No monster stands within Chebyshev 4 of a start gate, so the gate and the 3 tiles around it are unguarded. Every visit tile is reachable from every start gate when monsters are treated as passable.
- The map name looks like "The Ember Marches" unless opts.name is given.

### Reviewer notes (latest, authoritative)

Consumers of shared/rules.ts, shared/pathfinding.ts, shared/visibility.ts and shared/worldgen.ts should know:

(1) Validating ids from clients: check every id with the new type guards in shared/rules.ts before using it: isBuildingId, isSpellId, isSkillId, isArtifactId, isResourceId and isCreatureId. isCreatureId now accepts unknown. Prototype keys such as 'constructor' are rejected. canBuild returns 'Unknown building', applyLevelUpChoice returns 'Unknown skill', and canLearnSpell returns false for unknown ids.

(2) Armies and resources:
- addToArmy returns false when the count is not a safe integer greater than 0, or when there is no free slot. Check its result before charging resources.
- splitMonsterStacks floors fractional counts and returns [] for non-finite ones.
- hasResources fails closed on NaN values.
- maxAffordable can return Infinity when the cost is free, so clamp it yourself.
- For trades, use npcTradeAmount rather than rate x amount. Both npcTradeRate and npcTradeAmount return 0 for unknown resources.

(3) Movement rules:
- terrainStepCost/stepCost return 0 for impassable or unknown terrain.
- A NaN Pathfinding % counts as 0.
- weeklyGrowth returns 0 for bad tiers.
- xpForLevel and the other xp helpers are total functions.
- newHero takes an optional army so starting movement is computed correctly.
- Call processLevelUps after any xp gain. applyLevelUpChoice accepts null when no option applies.

(4) Pathfinding (shared/pathfinding.ts):
- findPath excludes the start tile and includes the target. It returns null for blocked or footprint targets.
- A path to a monster ends with a step onto the monster, taken from an approach tile whose lowest-id guard is that monster.
- The server should run the battle against guardsOf(objects, x, y)[0] and stop a walking hero when it enters any guarded tile.
- NavGrid has these fields: blocked, terminal, guarded, primaryGuard (new: a tile index or -1), monster, occupied, orthoCost and diagCost.
- To walk a hero, use pathCosts plus affordableSteps.
- nearestFreeTile accepts any radius, including Infinity. It returns null for non-integer or absurd coordinates and never returns object visit tiles, so check a town gate separately when placing heroes.

(5) Visibility (shared/visibility.ts):
- visionSources, computeVisible and revealDisc expect integer centers.
- Sources with NaN or negative radii, or non-finite or absurdly far centers, are ignored. Infinite radii are capped to the whole map.
- markExplored and isObjectExplored are also exported.

(6) Worldgen (shared/worldgen.ts):
- generateWorld clamps size to 64..192 and coerces the seed with >>> 0.
- generateWorldWithDebug and validateWorld are also exported.
- Start towns are placeholders: call prepareStartTown when a player claims one.
- Object ids are o1..oN. Compare them numerically, as compareObjectIds and guardsOf do.

(7) Other rules helpers: applyWeeklyGrowth, growDwelling, growMonster, applyBuilding, dailyIncome, computeScore and weekOfDay/dayOfWeek.

No contract files were changed.
