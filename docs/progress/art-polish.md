# art-polish progress log

Agent "art-polish": seams, speed and polish of the procedural art module. Vite port 5187.
Files owned: client/render/** , client/dev/preview-map.ts, client/dev/preview-creatures.ts, preview-map.html,
preview-creatures.html, scripts/shot-map.cjs. Screenshots: screenshots/art-polish-*.png.
Measurement scripts (Playwright) live in the scratchpad, not in the repo. In-repo benchmarks:
preview-map.html?only=bench (A/B chunk bakes, cold + re-bake, breakdown) and ?only=gbench (ground and
mountain painting, min of N runs per chunk).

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

## In progress
2. Speed. Current (min of 5, warm, T=48): ground ~17 ms, mountains ~11 ms on mountain-heavy chunks
   (3 ms synthetic). Sprites/massif interleave replaced by blending sprites into the massif layer in JS
   (sprites phase 24 ms -> ~3-6 ms). Next: mountain scratch buffers without the extraction copy, ground
   classification via per-cell coefficients and precomputed warp lattice tables.

## Next
3. Remove the getImageData readback warning.
4. Visual polish (map terrains/objects/heroes, battlefields, creatures). Snow caps on high massifs look
   like flat white blobs with vertical streaks.

## Known problems
- client/render/_old/ is a temporary copy of the original renderer for the A/B bench; delete before finishing.
