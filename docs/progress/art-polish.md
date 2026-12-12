# art-polish progress log

Agent "art-polish": seams, speed and polish of the procedural art module. Vite port 5187.
Files owned: client/render/** , client/dev/preview-map.ts, client/dev/preview-creatures.ts, preview-map.html,
preview-creatures.html, scripts/shot-map.cjs. Screenshots: screenshots/art-polish-*.png.

## Done
- (starting) read SPEC 1/2/5, dev-harness, progress logs, render module.

## In progress
- Baseline measurements (chunk bake times, sprite first-draw stalls, readback warning).

## Next
1. Chunk seams (mountains + ground) fixed at the root.
2. Chunk bake speed <= 20 ms at dpr 1; cheaper first draws of object/hero/creature sprites.
3. Remove "Canvas2D: Multiple readback operations using getImageData" warning.
4. Visual polish (map terrains/objects/heroes, battlefields, creatures).

## Known problems
- (none recorded yet)
