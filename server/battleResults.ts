// =============================================================================
// Battle results (agent: server-battles). SPEC 2.8 "Applying the outcome".
//
// applyBattleOutcome(ctx, meta, state, outcome) turns a finished battle into world changes, in order:
//   0. release   the battle records are removed (if still present) and every hero of the battle gets
//                inBattle = null, so follow-up actions below (interaction, new battle) see a free hero;
//   1. armies    attacker / defending hero armies := survivors; garrison := survivors if it held (else
//                emptied); a monster group that won keeps its survivors (removed when none are left);
//   2. plunder   hero vs hero: the winner takes the DEFEATED (not retreated) hero's artifacts into its
//                backpack, equipped items first, as space allows (the rest stays with the loser);
//   3. rewards   the winning hero gains killedHp[winner] xp (game.grantXp: level-ups) and, with
//                Soulharvest, floor(killedHp * pct / 100 / thrall hp) Cinder Thralls (if a slot is free);
//   4. objective monster battle won: the monster group is removed; town battle won: game.captureTown
//                (owner change, hero onto the gate, townCaptured events, world announcement, stats);
//   5. loser     the losing hero: game.respawnDefeatedHero (army emptied), or the retreat variant
//                (army kept, movement 0, moved home the same way);
//   6. stats     battlesWon / battlesLost for human sides, monstersSlain (creatures) for monster battles;
//   7. events    heroDefeated to the owner of a defeated hero;
//   8. summaries {t:'battleOver'} to every human participant (yourSide, losses, xp, raised, text);
//   9. visit     after a won monster battle: the interaction of the visit tile the hero stands on (a won
//                guard fight on a resource / chest / town gate ...). It runs last because it may start a
//                new battle (a garrison behind a guarded gate).
// Every step is guarded: a failing step is logged and the remaining steps still run, so a battle always
// ends with released heroes and summaries.
//
// applyOutcome(..., { aborted: true }) is the variant for battles the battle manager had to abort after
// an internal error: no rewards, no stats, neutral wording (the manager passes a "nobody loses anything"
// outcome in which the attacker withdraws).
//
// Small helpers shared with server/battles.ts (getOwn, battleLog, areAllied, isProtected) live here too.
// =============================================================================
import type {
  ArmyStack, ArtifactId, BattleOutcome, BattleState, BattleSummary, Hero, MonsterObj, TownObj,
} from '../shared/types';
import { ARTIFACT_SLOTS } from '../shared/types';
import { BACKPACK_MAX, NEWCOMER_PROTECTION_DAYS } from '../shared/constants';
import { ARTIFACTS } from '../shared/data/artifacts';
import { getCreature } from '../shared/data/creatures';
import { skillValue } from '../shared/data/skills';
import { addToArmy, armyTotal, emptyArmy, isArtifactId, normalizeArmy } from '../shared/rules';
import type { ApplyOutcomeFn, BattleMeta, PlayerState, ServerContext } from './types';

/** Creature raised by the Soulharvest skill. */
export const THRALL_CREATURE = 'thrall';

// ----- Shared helpers ------------------------------------------------------------------------------

/** Own-property lookup: client-supplied keys such as "__proto__" or "constructor" never resolve. */
export function getOwn<T>(rec: Record<string, T>, key: unknown): T | undefined {
  return typeof key === 'string' && Object.prototype.hasOwnProperty.call(rec, key) ? rec[key] : undefined;
}

export interface BattleLog {
  warn(msg: string, ...rest: unknown[]): void;
  error(msg: string, ...rest: unknown[]): void;
}

/** The server logger when the context provides one (server-core's ctx.core.log, looked up on every call),
 *  else the console. */
export function battleLog(ctx: ServerContext): BattleLog {
  const current = (): BattleLog | undefined => (ctx as { core?: { log?: BattleLog } }).core?.log;
  return {
    warn(msg, ...rest) {
      const log = current();
      if (log) log.warn(msg, ...rest);
      else console.warn(msg, ...rest);
    },
    error(msg, ...rest) {
      const log = current();
      if (log) log.error(msg, ...rest);
      else console.error(msg, ...rest);
    },
  };
}

/** Same player, or two players of the same alliance (allies never fight). */
export function areAllied(a: PlayerState | null | undefined, b: PlayerState | null | undefined): boolean {
  if (!a || !b) return false;
  if (a.id === b.id) return true;
  return a.allianceId !== null && a.allianceId === b.allianceId;
}

/** Newcomer protection (SPEC 2.9): nobody may attack this player's heroes or towns yet. */
export function isProtected(ctx: ServerContext, player: PlayerState | null | undefined): boolean {
  if (!player) return false;
  const age = ctx.now() - player.createdAt;
  return Number.isFinite(age) && age < NEWCOMER_PROTECTION_DAYS * ctx.config.dayLengthMs;
}

/** Monster object by id, if it still exists. */
function monsterById(ctx: ServerContext, id: string): MonsterObj | null {
  const o = getOwn(ctx.world.objects, id);
  return o && o.kind === 'monster' ? o : null;
}

/** Town object by id, if it still exists. */
function townById(ctx: ServerContext, id: string): TownObj | null {
  const o = getOwn(ctx.world.objects, id);
  return o && o.kind === 'town' ? o : null;
}

// ----- Outcome application -----------------------------------------------------------------------------

export interface OutcomeOptions {
  /** The battle was aborted after an internal error: no rewards, no stats, neutral wording. */
  aborted?: boolean;
}

/** What applying the outcome produced (feeds the summaries). */
interface Report {
  xp: [number, number];
  raised: [ArmyStack | null, ArmyStack | null];
  /** Artifacts the winner of a hero battle took from the defeated hero. */
  plunder: ArtifactId[];
  /** Hero that runs the interaction of the visit tile it stands on, after the summaries. */
  visitAfter: string | null;
}

type Side = 0 | 1;
const SIDES: readonly Side[] = [0, 1];

function other(side: Side): Side {
  return side === 0 ? 1 : 0;
}

/** Runs one step of the outcome; a failure is logged and the next steps still run. */
function step(ctx: ServerContext, meta: BattleMeta, what: string, fn: () => void): void {
  try {
    fn();
  } catch (e) {
    battleLog(ctx).error(`[battles] battle ${meta.battleId}: applying the outcome (${what}) failed`, e);
  }
}

/** Removes the battle records (if still present) and releases every hero bound to the battle. */
function releaseBattle(ctx: ServerContext, battleId: string): void {
  const world = ctx.world;
  if (getOwn(world.battles, battleId)) delete world.battles[battleId];
  if (getOwn(world.battleMeta, battleId)) delete world.battleMeta[battleId];
  for (const hero of Object.values(world.heroes)) if (hero.inBattle === battleId) hero.inBattle = null;
}

/** The world heroes of both sides (null for neutral / garrison sides or vanished heroes). */
function sideHeroes(ctx: ServerContext, meta: BattleMeta): [Hero | null, Hero | null] {
  const attacker = getOwn(ctx.world.heroes, meta.attackerHeroId) ?? null;
  const defender = meta.defender.type === 'hero' ? getOwn(ctx.world.heroes, meta.defender.heroId) ?? null : null;
  return [attacker, defender];
}

/** Step 1: armies := survivors. */
function applyArmies(ctx: ServerContext, meta: BattleMeta, outcome: BattleOutcome, heroes: [Hero | null, Hero | null]): void {
  const [attacker, defHero] = heroes;
  if (attacker) attacker.army = normalizeArmy(outcome.survivors[0]);
  const def = meta.defender;
  if (def.type === 'hero') {
    if (defHero) defHero.army = normalizeArmy(outcome.survivors[1]);
  } else if (def.type === 'garrison') {
    const town = townById(ctx, def.townId);
    if (town) town.garrison = outcome.winner === 1 ? normalizeArmy(outcome.survivors[1]) : emptyArmy();
  } else {
    const monster = monsterById(ctx, def.objId);
    if (monster && outcome.winner === 1) {
      const left = armyTotal(outcome.survivors[1]);
      if (left > 0) monster.count = left;
      else ctx.game.removeObject(monster.id); // both sides wiped out at once: nothing is left to guard
    }
  }
}

/** Step 2: the winner takes the loser's artifacts (equipped first, then the backpack) as space allows. */
function takeArtifacts(winner: Hero, loser: Hero): ArtifactId[] {
  const taken: ArtifactId[] = [];
  if (!Array.isArray(winner.backpack)) winner.backpack = [];
  const take = (art: unknown): boolean => {
    if (!isArtifactId(art) || winner.backpack.length >= BACKPACK_MAX) return false;
    winner.backpack.push(art);
    taken.push(art);
    return true;
  };
  for (const slot of ARTIFACT_SLOTS) {
    const art = loser.artifacts?.[slot];
    if (art && take(art)) delete loser.artifacts[slot];
  }
  if (Array.isArray(loser.backpack)) {
    const kept: ArtifactId[] = [];
    for (const art of loser.backpack) if (!take(art)) kept.push(art);
    loser.backpack = kept;
  }
  return taken;
}

/** Soulharvest: thralls raised into the winning hero's army (null when none or no free slot). */
export function soulharvestRaise(hero: Hero, killedHp: number): ArmyStack | null {
  const pct = skillValue(Array.isArray(hero.skills) ? hero.skills : [], 'soulharvest');
  if (!(pct > 0) || !(killedHp > 0)) return null;
  const count = Math.floor((killedHp * pct) / (100 * getCreature(THRALL_CREATURE).hp));
  if (count < 1) return null;
  const army = normalizeArmy(hero.army);
  if (!addToArmy(army, THRALL_CREATURE, count)) return null;
  hero.army = army;
  return { creature: THRALL_CREATURE, count };
}

/** Adds n to a stats counter (tolerates counters missing from old saves). */
function bump(player: PlayerState | undefined, key: keyof PlayerState['stats'], n = 1): void {
  if (!player || !(n > 0)) return;
  if (!player.stats || typeof player.stats !== 'object') {
    player.stats = { battlesWon: 0, battlesLost: 0, townsCaptured: 0, monstersSlain: 0 };
  }
  const cur = player.stats[key];
  player.stats[key] = (Number.isFinite(cur) ? cur : 0) + n;
}

function lossTotal(losses: readonly ArmyStack[]): number {
  let n = 0;
  for (const s of losses) if (s && s.count > 0) n += s.count;
  return n;
}

/** Steps 1-7: every world change of the outcome. */
function resolveOutcome(ctx: ServerContext, meta: BattleMeta, state: BattleState, outcome: BattleOutcome, opts: OutcomeOptions): Report {
  const report: Report = { xp: [0, 0], raised: [null, null], plunder: [], visitAfter: null };
  const winner = outcome.winner;
  const loser = other(winner);
  const heroes = sideHeroes(ctx, meta);
  const winnerHero = heroes[winner];
  const loserHero = heroes[loser];
  const loserDefeated = outcome.retreated !== loser;
  const def = meta.defender;

  step(ctx, meta, 'armies', () => applyArmies(ctx, meta, outcome, heroes));

  if (def.type === 'hero' && winnerHero && loserHero && loserDefeated && !opts.aborted) {
    step(ctx, meta, 'artifacts', () => {
      report.plunder = takeArtifacts(winnerHero, loserHero);
    });
  }

  if (winnerHero && !opts.aborted) {
    const killed = Number.isFinite(outcome.killedHp[winner]) ? Math.max(0, Math.floor(outcome.killedHp[winner])) : 0;
    step(ctx, meta, 'soulharvest', () => {
      report.raised[winner] = soulharvestRaise(winnerHero, killed);
    });
    if (killed > 0) {
      step(ctx, meta, 'experience', () => {
        ctx.game.grantXp(winnerHero.id, killed);
        report.xp[winner] = killed;
      });
    }
  }

  if (winner === 0 && !opts.aborted) {
    step(ctx, meta, 'objective', () => {
      if (def.type === 'monster') {
        const monster = monsterById(ctx, def.objId);
        if (monster) ctx.game.removeObject(monster.id);
        if (winnerHero) report.visitAfter = winnerHero.id;
      } else if (def.type === 'garrison') {
        const town = townById(ctx, def.townId);
        if (town) ctx.game.captureTown(town.id, winnerHero ? winnerHero.owner : meta.attackerPlayerId, winnerHero ? winnerHero.id : null);
      }
    });
  }

  if (loserHero) {
    step(ctx, meta, 'respawn', () => ctx.game.respawnDefeatedHero(loserHero.id, !loserDefeated));
  }

  if (!opts.aborted) {
    step(ctx, meta, 'stats', () => {
      const players = ctx.world.players;
      const winnerPid = state.sides[winner]?.playerId ?? null;
      const loserPid = state.sides[loser]?.playerId ?? null;
      if (winnerPid !== null) bump(getOwn(players, winnerPid), 'battlesWon');
      if (loserPid !== null) bump(getOwn(players, loserPid), 'battlesLost');
      if (def.type === 'monster') bump(getOwn(players, meta.attackerPlayerId), 'monstersSlain', lossTotal(outcome.losses[1] ?? []));
    });
  }

  if (loserHero && loserDefeated && !opts.aborted) {
    step(ctx, meta, 'events', () => {
      const by = winnerHero ? winnerHero.name : sideName(state, winner);
      ctx.game.emitEvent(loserHero.owner, {
        type: 'heroDefeated', heroId: loserHero.id,
        text: `${loserHero.name} was defeated by ${by} and returns home without an army.`,
      });
    });
  }
  return report;
}

// ----- Summaries -----------------------------------------------------------------------------------------

function sideName(state: BattleState, side: Side): string {
  const name = state.sides[side]?.name;
  return typeof name === 'string' && name.length > 0 ? name : side === 0 ? 'the attacker' : 'the defender';
}

function heroName(state: BattleState, side: Side): string | null {
  const name = state.sides[side]?.hero?.name;
  return typeof name === 'string' && name.length > 0 ? name : null;
}

/** The side as the subject of a sentence ("Aldric", "The garrison of Highmoor", "Gravehounds"). */
function subject(meta: BattleMeta, state: BattleState, side: Side): string {
  const hero = heroName(state, side);
  if (hero) return hero;
  if (side === 1 && meta.defender.type === 'garrison') return `The garrison of ${sideName(state, 1)}`;
  if (side === 1 && meta.defender.type === 'monster') return `The ${sideName(state, 1)}`;
  return sideName(state, side);
}

/** The side as the object of a sentence ("Brynn of Ravenna", "the garrison of Highmoor", "the Gravehounds"). */
function objectName(meta: BattleMeta, state: BattleState, side: Side): string {
  const hero = heroName(state, side);
  if (hero) return state.sides[side]?.playerId ? `${hero} of ${sideName(state, side)}` : hero;
  if (side === 1 && meta.defender.type === 'garrison') return `the garrison of ${sideName(state, 1)}`;
  if (side === 1 && meta.defender.type === 'monster') return `the ${sideName(state, 1)}`;
  return sideName(state, side);
}

function artifactNames(ids: readonly ArtifactId[]): string {
  return ids.map((id) => (isArtifactId(id) ? ARTIFACTS[id].name : id)).join(', ');
}

/** Human-readable result line from the point of view of `side`. */
function summaryText(meta: BattleMeta, state: BattleState, outcome: BattleOutcome, report: Report, side: Side, opts: OutcomeOptions): string {
  if (opts.aborted) return 'The battle was interrupted by a disturbance in the weave (server error). Both armies withdrew without losses.';
  const foe = other(side);
  const me = subject(meta, state, side);
  const them = objectName(meta, state, foe);
  const town = meta.defender.type === 'garrison' ? sideName(state, 1) : null;
  const won = outcome.winner === side;
  const myHero = heroName(state, side);
  let text: string;
  if (won) {
    if (outcome.retreated === foe) text = `Victory! ${subject(meta, state, foe)} fled from ${myHero ?? me}.`;
    else if (town !== null && side === 0) text = `Victory! ${me} captured ${town}.`;
    else text = `Victory! ${me} defeated ${them}.`;
  } else if (outcome.retreated === side) {
    text = `${me} retreated from ${them}.`;
  } else if (town !== null && side === 1) {
    text = `Defeat! ${town} fell to ${them}.`;
  } else {
    text = `Defeat! ${me} was defeated by ${them}.`;
    if (myHero) text += ` ${myHero} returns home without an army.`;
  }
  if (report.xp[side] > 0) text += ` +${report.xp[side]} experience.`;
  const raised = report.raised[side];
  if (raised) text += ` ${raised.count} ${raised.count === 1 ? getCreature(raised.creature).name : getCreature(raised.creature).plural} rose from the fallen.`;
  if (report.plunder.length > 0) {
    if (won) text += ` Captured artifacts: ${artifactNames(report.plunder)}.`;
    else text += ` ${heroName(state, foe) ?? 'The enemy'} took ${artifactNames(report.plunder)}.`;
  }
  return text;
}

export function buildSummary(
  meta: BattleMeta, state: BattleState, outcome: BattleOutcome, report: Report, side: Side, opts: OutcomeOptions = {},
): BattleSummary {
  const sideInfo = (s: Side): BattleSummary['sides'][number] => ({
    name: sideName(state, s),
    heroName: heroName(state, s),
    losses: (outcome.losses[s] ?? []).map((l) => ({ creature: l.creature, count: l.count })),
  });
  return {
    battleId: meta.battleId,
    kind: meta.kind,
    winner: outcome.winner,
    retreated: outcome.retreated,
    yourSide: side,
    sides: [sideInfo(0), sideInfo(1)],
    xpGained: report.xp[side],
    raised: report.raised[side],
    text: summaryText(meta, state, outcome, report, side, opts),
  };
}

/** Step 8: {t:'battleOver'} to every human participant (offline players simply miss it). */
function sendSummaries(ctx: ServerContext, meta: BattleMeta, state: BattleState, outcome: BattleOutcome, report: Report, opts: OutcomeOptions): void {
  for (const side of SIDES) {
    const pid = state.sides[side]?.playerId ?? null;
    if (pid === null) continue;
    step(ctx, meta, 'summary', () => {
      ctx.hub.sendTo(pid, { t: 'battleOver', summary: buildSummary(meta, state, outcome, report, side, opts) });
    });
  }
}

/** applyBattleOutcome with options (the battle manager uses `aborted` for battles it had to abort). */
export function applyOutcome(ctx: ServerContext, meta: BattleMeta, state: BattleState, outcome: BattleOutcome, opts: OutcomeOptions = {}): void {
  step(ctx, meta, 'release', () => releaseBattle(ctx, meta.battleId));
  let report: Report;
  try {
    report = resolveOutcome(ctx, meta, state, outcome, opts);
  } catch (e) {
    battleLog(ctx).error(`[battles] battle ${meta.battleId}: resolving the outcome failed`, e);
    report = { xp: [0, 0], raised: [null, null], plunder: [], visitAfter: null };
  }
  sendSummaries(ctx, meta, state, outcome, report, opts);
  const visitor = report.visitAfter;
  if (visitor !== null) step(ctx, meta, 'visit', () => ctx.game.interact(visitor));
  ctx.markDirty();
}

export const applyBattleOutcome: ApplyOutcomeFn = (ctx, meta, state, outcome) => {
  applyOutcome(ctx, meta, state, outcome);
};
