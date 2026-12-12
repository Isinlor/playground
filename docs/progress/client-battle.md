# client-battle progress log

Agent: client-battle. Owns client/views/battle.ts, client/views/battle/*, tests/client/battle-*.test.ts. Vite port 5183.

## Module layout
- client/views/battle.ts            BattleView: DOM shell, store wiring, input, render loop (orchestrator)
- client/views/battle/layout.ts     pure: hex size/origin from viewport, hex<->pixel, mouse sector -> direction
- client/views/battle/model.ts      pure: per-unit display model from state, forward/rewind event application
- client/views/battle/intent.ts     pure: hover intent (move/melee strike hex/shoot/spell/blocked) + estimates
- client/views/battle/text.ts       pure: combat-log lines, unit names
- client/views/battle/order.ts      pure: turn-order bar entries (current round + predicted next round)
- client/views/battle/fx.ts         particles, projectiles, floating text, spell effects (grid units)
- client/views/battle/director.ts   event -> animation steps, queue, speed, skip
- client/views/battle/scene.ts      canvas drawing (board cache, highlights, units, plates, hero figures, fx)
- client/views/battle/sprites.ts    unit sprite state (position, pose, facing, fade, death time)
- client/views/battle/cursors.ts    procedural CSS cursors (boots, wing, sword x6, bow, spell, forbidden, info)
- client/views/battle/hud.ts        DOM: hero panels, status, turn bar, log, buttons, tooltip, dialogs
- client/views/battle/battle.css    styles (bv- prefix)

## Done
- All modules above; tsc clean for my files; `npx vitest run tests/client/` passes (battle-model, battle-intent).
- Playwright checks on :5183 (all without console errors): start banner, hover path/boots, flying arc, melee
  strike hex from mouse sector + damage tooltip, shoot tooltip (long range / shots) + arrow flight, spellbook
  (ui-modals) and fallback picker, targeting for firebolt / frost lance / mire / enfeeble / ironhide / storm
  chain (numbered chain preview) / starfall (area preview, friendly-fire warning), cast animations, melee lunge,
  death -> corpse, Victory / Defeat / Retreat banners and result dialogs, close -> overlay hidden, PvP-style turn
  timer (turn=20000), retreat confirmation, hero figure rides off on retreat, wait/defend, 2x speed (persisted),
  click/Space to skip, auto battle, reconnect (net.simulateDisconnect: view stays, input disabled while offline,
  resumes), resize at 1024x640 / 1280x720 / 1440x900 / 1920x1080.
- Frame timing: idle ~60 fps (frame() ~4 ms); action animations p50 16.7 ms.
- Last polish: auto flag read from the newest message (status "Auto battle" and the Auto button update at once,
  second press turns auto off during long animations), input blocked while disconnected, snappier frost lance with
  frost mist, curses (mire / enfeeble) fly as a dark swirling hex instead of a light streak.

## In progress
- nothing.

## Next (optional)
- more spell flourishes (mending revive sparkle on revived count), log text unit tests.

## Known problems
- Long frames (100-230 ms) right after an auto battle ends come from the adventure map renderer / minimap re-baking
  terrain under the battle overlay (render/terrain.ts paintGround, map/mountains.ts), not from the battle view.
- Debug hook: window.__battleView (the live BattleView), like window.__game.
