# art-polish progress log

Agent "art-polish": seams, speed and polish of the procedural art module. Vite port 5187.
Files owned: client/render/** , client/dev/preview-map.ts, client/dev/preview-creatures.ts, preview-map.html,
preview-creatures.html, scripts/shot-map.cjs. Screenshots: screenshots/art-polish-*.png.
Measurement scripts (Playwright) live in the scratchpad, not in the repo. In-repo benchmarks:
preview-map.html?only=bench (chunk bakes, cold + re-bake, breakdown) and ?only=gbench (ground and
mountain painting, min of N runs per chunk). The A/B numbers below were taken against a temporary copy of
the original renderer (deleted again).

## Baseline (before any change, headless Chromium, dpr 1, harness world seed 1234, 64x64)
- Chunk bakes at start-up (offline.html?explore=1): avg 73 ms, max 158 ms (first chunk includes table setup);
  warm re-bakes avg 52 ms, max 86 ms. Mountains dominate (up to 58 ms per chunk), ground 16-25 ms,
  obstacle sprites 2-10 ms. 27 long tasks (50-384 ms) in the first 8 s.
- preview-map.html (synthetic 48x32 world): re-bake avg 37 ms [ground 25, mountains 7.9, sprites 3.1].
- Sprite first draws (fresh page): towns 6-15 ms, mines 13-28 ms, dwellings 6-13 ms, map monsters 7-16 ms
  (+2-5 ms for every new idle frame, cave troll 4 s idle loop 40 ms total), battle-size creature frame
  9-12 ms, portrait 5 ms, hero 3 ms.
- Seams: vertical chunk joins through mountains show a dark 2 px double column (column |diff| 97-175 at the
  join vs ~20-30 next to it). Cause: outlineSilhouette() treats the layer's first/last column as silhouette
  edges, and the massif dither uses chunk-local sample indices.
- Console: "Canvas2D: Multiple readback operations using getImageData..." (map/textures.ts reads 8 textures
  back through one canvas).

## Done
1. Chunk seams fixed at the root (map/mountains.ts rewritten, terrain.ts, map/roads.ts):
   - Mountain heights/colours come from a world-space lattice (24 samples per tile, independent of the tile
     size) cached per tile in a MountainField shared per (map, seed) and warmed up in idle time; dither and
     grain use world indices. Site lookups use a spatial index (the old +-2 tile scan cut off sites whose
     radius reaches ~2.7 tiles, which made tile-boundary steps).
   - Each chunk renders its massif over its own columns + margin + 1 px and its own rows + 2 rows north and
     south, decides outlines/crest lines on that extended buffer and keeps only its own rows, so outline
     decisions at a join are identical in both chunks.
   - Chunk canvases have 2 px side margins (TerrainChunk.ox = -2, backward compatible: callers drawing at
     x + ox keep working) holding the neighbour's exact pixels; road strokes are built in world space and
     the bands at the joins are stroked from the same tile subset in both chunks.
   - Verified: side-margin overlap of all neighbouring chunks of the harness world is pixel-identical
     (0 of 36864 px differ; before the road fix 392 px differed by a few levels of anti-aliasing); column
     |diff| at mountain joins is now 26-40 (in line with the texture) instead of 150-175.
     Crops: screenshots/art-polish-r3-seam-*.png vs art-polish-base-seam-*.png.
   - The adventure view's patchSeam() (client/views/adventure.ts, not mine) keys on ox === 0 and is now
     skipped automatically; it can be deleted by its owner.

## Done (continued)
2. Speed.
   Terrain: ground pixel loops moved into a per-row method (the nested loops of a once-per-chunk function
   were OSR-compiled and deoptimised on every inner-loop exit: ~1700 deopts per benchmark run), warp
   pre-resolved into per-pixel lattice tables, per-cell bilinear coefficients for coverage and two-terrain
   borders, interior pixels of mixed tiles share the fast path's integer colour; sprites are blended into
   the massif layer in JS (no per-sprite front patches); massif scratch buffers reused, no extraction copy,
   hidden ground rows skipped via a running maximum height, one-pass outline; mountain samples cached per
   tile, smooth noises on a coarse grid, peak candidates sorted tallest-first with early exit; ground
   ImageData reused.
   A/B bench (preview-map.html?only=bench, same page, headless, noisy shared machine), re-bakes at T=48:
   harness 64x64: 57.7 -> 30.1 ms avg (ground 21.6 -> 15.4, mountains 27.2 -> 7.4, sprites 5.2 -> 3.9);
   synthetic: 37.4 -> 29.5 ms avg; earlier run at T=72: harness 90 -> 60 ms, synthetic 60 -> 44 ms.
   Cold first bakes: harness 55.7 -> 52.2 ms, synthetic 42.0 -> 34.1 ms. The <= 20 ms target is met only on
   light chunks; ground painting (~14 ms per chunk at T=48, min of 5) is the floor of the per-pixel approach.
   Sprites: creature light pass is one JS loop over the body pixels instead of ~12 full-canvas composites
   and also yields the trim box (frames without effect layers skip the compose canvas and the second
   readback): per battle-size frame 6.7 -> 4.7 ms (120 px), 3.3 -> 2.8 ms (64 px); 1050 frames of all
   creatures/poses/sizes/facings compared with the old pass: identical trims, max premultiplied
   difference 4.7/255 (mean 0.3). Massifs (mine hills): loops in a reusable job object, sqrt identities
   instead of Math.pow, footprint-limited rows/columns, JS 2x box filter instead of a 2x canvas:
   warm 2-8 -> 1.5-5 ms per massif, same pixels (max 2.8/255). The first massif/creature of a session
   still pays JIT warm-up (~15 ms); the views' art warmers hide most of it.
3. Readback warning removed: map/textures.ts paints/reads its 8 textures on a willReadFrequently canvas
   (it was the only canvas read twice). Harness, preview-creatures and preview-map (timing canvases now
   willReadFrequently) print no warnings; a getImageData spy finds no other canvas read more than once.

4. Visual polish (screenshots/art-polish-p*.png; p0 = before, p6 = final; mountain crops before/after:
   art-polish-mountains-before.png / art-polish-mountains-after.png).
   Reviewed: harness views (start, snow, lava, sand, water, dirt at 1440x900 and 1280x720), synthetic
   terrain preview, objects gallery (towns x3, mines, dwellings, monsters, shrines...), heroes, all 25
   creatures in both facings (64/32 px grid and 120 px zoom), 8 battlefields, 3 town panoramas.
   Changes (map/mountains.ts):
   - Tall voxel spans (faces turned to the viewer) are shaded from the sample colour at the top to the
     previous sample's colour at the bottom, the rock grain is per pixel and the foot of a massif gets
     ambient occlusion by height above the ground line: no more vertical streak curtains.
   - Small ranges no longer look like boxes/plinths: the base mass fades out where the range is narrow,
     the skirt steepness wanders and meets the faces through a smooth minimum, the outline gets a second
     warp octave (lobes), and pyramids of narrow ranges are steepened so they come down near the outline.
     Small clusters now read as groups of peaks; snow massifs as snowy cones with blue shadow faces.
   - Side margins still pixel-identical (margins check: 0 differing px); mountain layer cost unchanged
     (~7 ms warm per harness chunk).
   Creatures, battlefields, towns and map objects were reviewed and left as they are (consistent top-left
   light, outlines and palettes already in place).

## Final checks (last run)
- npx tsc --noEmit: clean. npx vitest run tests/client tests/shared: 13 files, 324 tests passed.
- Console (warnings/errors) empty on offline.html (adventure 1440x900 and 1280x720, battle 1440x900 and
  1280x720), preview-map.html, preview-creatures.html.
- Seams after all changes: side-margin overlap 0 of 36864 px differ; no column/row difference spikes at
  chunk joins.
- Harness (offline.html?explore=1, dpr 1): warm re-bakes avg 34 ms / max 60 ms (baseline 52 / 86);
  start-up bakes avg 77 ms (cold mountain samples + JIT, baseline 73); 18 long tasks (baseline 27).

## Known problems
- Chunk bakes average ~30-34 ms warm at T=48 (target 20 ms met on light chunks only); ground painting
  (~13-15 ms per chunk) is the floor of the per-pixel approach. Cold first bakes still pay mountain sample
  computation (~20 ms per mountain chunk) and JIT warm-up.
- The first creature frame / massif of a session costs ~15 ms of JIT warm-up (the views' art warmers hide
  most of it).
- client/views/adventure.ts patchSeam() is dead code now (chunks have ox = -2); its owner can delete it.
- Sprite canvases are read back once each (trim/merge). Fine for the warning, but on GPU-backed canvases
  each read is a GPU readback; switch those canvases to willReadFrequently if that ever shows in profiles.
