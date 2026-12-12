# client-adventure progress log

Agent "client-adventure": adventure map view + minimap. Owns `client/views/adventure.ts`,
`client/views/minimap.ts`, `client/views/adventure/*`, `tests/client/adventure-*.test.ts`. Vite port 5182.

## Done
- Pure logic modules (unit-tested in `tests/client/adventure-logic.test.ts`, 25 tests):
  `adventure/logic.ts` (monster descriptors, target classification, labels), `adventure/camera.ts`
  (clamp/jump/glide/glideBy/follow), `adventure/walker.ts` (hero walk queue/interpolation),
  `adventure/vision.ts` (own+allied vision, progressive ExploredView).
- `adventure/palette.ts`, `adventure/markers.ts` (arrows, destination icons incl. crossed swords and
  exchange arrows, ring, hover, monster plaques, data-URL cursors), `adventure/fog.ts` (per-chunk soft
  noisy fog masks + dim), `adventure/shared.ts` (state shared with the minimap), `adventure/warmup.ts`
  (pre-renders lazily cached art near the camera in spare frame time).
- `client/views/adventure.ts`: DPR-aware canvas, RAF loop, progressive chunk baking with placeholder +
  cross-fade + idle prebake, chunk-seam patch, objects/heroes y-sorted, path preview (green/red; X on
  empty tiles, ground ring + floating action badge on objects; consumed while walking), plaques, fog,
  ring, hover, tooltip (above the hovered tile),
  click/drag/keys/smooth wheel/right-click, walk animation + camera follow, progressive fog reveal,
  `bridge.centerMap`.
- `client/views/minimap.ts`: crisp minimap (terrain, roads, obstacles, owner-coloured sites, ringed
  hero markers at animated positions, fog, viewport rect, click/drag).
- Playwright verification (screenshots/ca-*.png): hover/tooltip, attack/pickup/visit/meet markers,
  red multi-day path, partial move + restored route + "no movement" toast, own town select/open,
  hero screen, right-click info, keyboard/drag/wheel pan, Space next hero, minimap click/drag, map
  corners, explore=1 dimming, ally=1, wander=1 rival walk, DPR 2, resize. 0 console errors from my code.
- Frame times (headless Chromium, DPR 1, 1440x900): idle ~0.6 ms CPU, interaction/panning avg 0.7-1.4 ms,
  p95 1-5 ms, 60 fps once chunks are baked (startup bakes 100-270 ms each, one per frame).

## In progress
- (none) - finished; vite on 5182 stopped.

## Next
- (none)

## Known problems
- Art module: terrain chunk bakes take 45-110 ms (48 px tiles), more at DPR 2; mitigated by one bake
  per frame, placeholder + fade, idle prebake. Mountains crossing a chunk's left/right edge are baked
  with a dark 1 px column on both sides (worked around in the view by `patchSeam`).
- DPR 2 in headless Chromium (software GL) is raster-bound (~30-35 fps); JS CPU per frame stays ~5 ms.
- The battle view covers the map as soon as `battle` arrives, before the attacking hero's walk finishes;
  `viewState.walkRemainingMs(heroId)` (adventure/shared.ts) lets it wait for the walk.
