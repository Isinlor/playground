import { growingCost } from './costs.ts'
import type { Resource } from './resources.ts'

/** Cena prac przy domu: złoto, punkty budowlane i surowce. */
export type HouseCost = Partial<Record<'gold' | 'points' | Resource, number>>

const times = (unit: HouseCost, factor: number): HouseCost =>
  Object.fromEntries(Object.entries(unit).map(([key, amount]) => [key, amount * factor]))

/** Cennik działek i warsztatu budowlanego. Kolejne obszary, pokoje i szafy są coraz droższe. */
export const HOUSE_COSTS = {
  /** Pierwszy obszar ziemi. */
  plot: { mithril: 20 },
  land: (owned: number, count: number): HouseCost =>
    times({ gold: 5_000, mithril: 10 }, growingCost(owned, count, 1)),
  /** Pierwszy pokój, czyli nowy dom. */
  house: { points: 50, gold: 10_000, mithril: 50, pine: 200 },
  rooms: (owned: number, count: number): HouseCost => ({
    points: 20 * count,
    ...times({ gold: 10_000, mithril: 10, pine: 20 }, growingCost(owned, count, 1)),
  }),
  bedroom: { points: 50, gold: 25_000, mithril: 50, pine: 100 },
  wardrobes: (owned: number, count: number): HouseCost => ({
    points: 10 * count,
    // Pierwsza szafa kosztuje tyle, co druga.
    gold: 10_000 * (growingCost(owned, count, 1) + (owned ? 0 : 1)),
    pine: 150 * count,
  }),
  beauty: (count: number): HouseCost =>
    times({ points: 10, gold: 5_000, adamantium: 20, crystal: 10, meteor: 5, yew: 20, elm: 10 }, count),
} as const

/** Od tylu pokoi w domu zmieści się współlokator. */
export const LODGER_MIN_ROOMS = 4
/** Tyle przedmiotów mieści jedna szafa. */
export const WARDROBE_CAPACITY = 100
