# client-adventure progress log

Agent "client-adventure": adventure map view + minimap. Owns `client/views/adventure.ts`,
`client/views/minimap.ts`, `client/views/adventure/*`, `tests/client/adventure-*.test.ts`. Vite port 5182.

## Done
- Read SPEC 1/2/5, contract files, harness doc, render APIs.
- Pure logic modules (unit-tested in `tests/client/adventure-logic.test.ts`, 24 tests):
  `adventure/logic.ts` (monster descriptors, target classification, labels), `adventure/camera.ts`,
  `adventure/walker.ts` (hero walk queue/interpolation), `adventure/vision.ts` (own+allied vision,
  progressive ExploredView).
- `adventure/palette.ts` (tile colours shared by placeholder + minimap), `adventure/markers.ts`
  (arrows, destination icons, ring, hover, monster plaques, data-URL cursors), `adventure/fog.ts`
  (per-chunk soft noisy fog masks, dim for explored-not-visible), `adventure/shared.ts` (view state
  shared with the minimap).
- `client/views/adventure.ts`: DPR-aware canvas, RAF loop, progressive chunk baking with placeholder
  + cross-fade, objects/heroes y-sorted, path preview (green/red + action marker), plaques, fog,
  selection ring, hover, tooltip, click/drag/keys/wheel/right-click, walk animation + camera follow,
  progressive fog reveal while walking, `bridge.centerMap` via `centerOn`.
- `client/views/minimap.ts`: crisp device-pixel minimap with terrain, roads, obstacles, owner-coloured
  towns/mines, hero dots (animated positions), fog, viewport rect, click/drag to centre.
- Verified with Playwright screenshots (ca-*.png): first view, hover, path, walk, explore=1, minimap,
  attack/pickup/visit markers, keyboard/drag/wheel pan, Space next hero, minimap click/drag. 0 console
  errors. Frame cpu avg ~2.4 ms, p95 3-8 ms (spikes = chunk bakes, one per frame max).

## In progress
- Polish pass: crossed-swords attack icon, red (beyond-reach) path test, town click flows, info popup.

## Next
- wander=1 foreign hero animation check, map-edge camera, final frame timings, final report.

## Known problems
- Chunk bakes by the art module take 45-110 ms at 48 px tiles (first one ~250 ms); mitigated by
  baking at most one chunk per frame with a placeholder + fade, and idle prebaking.
