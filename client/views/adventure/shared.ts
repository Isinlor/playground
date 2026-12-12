// State shared between the adventure view and the minimap (agent: client-adventure).
// The adventure view writes it every frame; the minimap reads it to draw the viewport rectangle, the
// displayed fog, animated hero positions, and to move the camera without a glide while dragging.
// Other modules may read `walkRemainingMs` to wait for a walk animation (e.g. before covering the map).

export interface AdventureViewState {
  /** True once an AdventureView is running. */
  active: boolean;
  /** Camera centre and view size in tiles; `cameraVersion` bumps on every change. */
  camX: number;
  camY: number;
  viewW: number;
  viewH: number;
  cameraVersion: number;
  /** Displayed explored bitset (may lag behind the store while a hero walks). */
  shown: Uint8Array | null;
  shownVersion: number;
  /** Currently visible tiles (1 byte per tile) or null if unknown. */
  visible: Uint8Array | null;
  visibleVersion: number;
  /** Bumps whenever an animated hero position changes. */
  animVersion: number;
  /** Animated position (tile units, top-left of the tile) of a walking hero; null when not walking. */
  heroPos: (heroId: string) => { x: number; y: number } | null;
  /** Centre the camera on a tile immediately (minimap drag). */
  jumpTo: ((x: number, y: number) => void) | null;
  /** Milliseconds until a hero's queued walk animation ends (0 when not walking). */
  walkRemainingMs: (heroId: string) => number;
}

export const viewState: AdventureViewState = {
  active: false,
  camX: 0,
  camY: 0,
  viewW: 0,
  viewH: 0,
  cameraVersion: 0,
  shown: null,
  shownVersion: 0,
  visible: null,
  visibleVersion: 0,
  animVersion: 0,
  heroPos: () => null,
  jumpTo: null,
  walkRemainingMs: () => 0,
};
