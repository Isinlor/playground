# client-battle progress log

Agent: client-battle. Owns client/views/battle.ts, client/views/battle/*, tests/client/battle-*.test.ts. Vite port 5183.

## Plan (module layout)
- client/views/battle.ts            BattleView: DOM shell, store wiring, input, render loop (orchestrator)
- client/views/battle/layout.ts     pure: hex size/origin from viewport, hex<->pixel, mouse sector -> direction
- client/views/battle/model.ts      pure: per-unit display model from state, forward/rewind event application
- client/views/battle/intent.ts     pure: hover intent (move/melee strike hex/shoot/spell/blocked) + estimates
- client/views/battle/text.ts       pure: combat-log lines, unit names
- client/views/battle/order.ts      pure: turn-order bar entries (current round + predicted next round)
- client/views/battle/fx.ts         particles, projectiles, floating text, spell effects (grid units)
- client/views/battle/director.ts   event -> animation steps, queue, speed, skip
- client/views/battle/scene.ts      canvas drawing (board cache, highlights, units, plates, fx)
- client/views/battle/cursors.ts    procedural CSS cursors (boots, wing, sword x6, bow, spell, forbidden, info)
- client/views/battle/hud.ts        DOM: hero panels, status, turn bar, log, buttons, tooltip, dialogs
- client/views/battle/battle.css    styles (bv- prefix)

## Done
- read SPEC 1/2/5, contract files, shared-notes, dev-harness, engine/damage, render APIs, ui dom/icons.

## In progress
- writing pure modules (layout, model, intent, text, order)

## Next
- fx, director, scene, cursors, hud, battle.ts, css; then Playwright verification on port 5183.

## Known problems
- none yet
