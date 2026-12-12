// Shared context handed to every dialog module (owner: agent "ui-modals").
import type { ArmyRef } from '../../../shared/protocol';
import type { Army, Hero, HeroPublic, TownObj } from '../../../shared/types';
import type { UIBridge } from '../../bridge';
import type { Net } from '../../net';
import { isFullHero, type Store } from '../../store';
import type { ModalManager } from './manager';

export interface ModalContext {
  store: Store;
  net: Net;
  bridge: UIBridge;
  modals: ModalManager;
}

/** The player's own full hero record, or null. */
export function ownHero(ctx: ModalContext, id: string | null | undefined): Hero | null {
  const h = ctx.store.hero(id);
  return isFullHero(h) && h.owner === ctx.store.playerId ? h : null;
}

/** Any town object by id, or null. */
export function townById(ctx: ModalContext, id: string | null | undefined): TownObj | null {
  const o = ctx.store.object(id);
  return o && o.kind === 'town' ? o : null;
}

/** The own hero standing on the town's gate (visit tile), if any. */
export function visitingHero(ctx: ModalContext, town: TownObj): Hero | null {
  const h = ctx.store.heroInTown(town.id);
  return isFullHero(h) && h.owner === ctx.store.playerId ? h : null;
}

/** Army behind an ArmyRef (null if the container is unknown). */
export function armyOf(ctx: ModalContext, ref: ArmyRef): Army | null {
  if (ref.kind === 'hero') return ctx.store.hero(ref.id)?.army ?? null;
  return townById(ctx, ref.id)?.garrison ?? null;
}

export function sameRef(a: ArmyRef, b: ArmyRef): boolean {
  return a.kind === b.kind && a.id === b.id;
}

/** Display name of a player id ("Neutral" for null / unknown). */
export function playerName(ctx: ModalContext, id: string | null | undefined): string {
  if (!id) return 'Neutral';
  if (id === ctx.store.playerId) return ctx.store.me?.name ?? ctx.store.playerName ?? 'You';
  return ctx.store.player(id)?.name ?? 'Unknown lord';
}

/** True when the hero record belongs to the player or an ally (exact army counts may be shown). */
export function isFriendlyHero(ctx: ModalContext, h: Hero | HeroPublic): boolean {
  return ctx.store.isAlly(h.owner);
}
