# ui-modals progress log

Agent "ui-modals" — all modal dialogs. Vite port 5185. Files owned: client/ui/modals.ts, client/ui/modals/*.ts,
client/ui/modals.css.

## Done
- (predecessor) All dialog modules written: manager, widgets, context, art, creature, transfer, town, hero, exchange,
  dwelling, spellbook, market, alliance, leaderboard, kingdom, levelup, info. Imports fixed by the lead; typechecks.
- 2026-12-12: wrote client/ui/modals.css (was an empty placeholder): carved-wood frames with gold trim and corner
  rivets, leather headers/footers, parchment cards, custom range/number inputs, every dialog layout, short-screen
  rules (max-height 800px) and prefers-reduced-motion.
- Verified every dialog in Chromium at 1440x900 and 1280x720 with the offline harness (screenshots/ui-modals-*.png).
  No console errors from the dialogs.
- Click-through test of every intent passes against the offline server: build (confirm), recruit (hero/garrison),
  transfer, split (count prompt), hire, NPC trade, order post / accept (confirm) / cancel, level-up, alliance
  create / invite / leave (confirm), equip / unequip, dwelling recruit, leaderboard request, adventure cast,
  battle spellbook onPick. Auto-open on townEntered / meet / dwelling passes. Keyboard: Esc closes only the top
  dialog, Tab / Shift+Tab stay inside the top dialog, focus returns to the opener, info popup closes on Esc and
  outside click, bridge.isModalOpen() is correct.
- Polish pass: creature sprites zoomed to fill their frames (widgets.fittedSprite), town treasury box beside the
  army rows, tavern gossip panel, full-width rule under the town tabs, guild mana alignment, hero title no longer
  repeats the name ("Hero 1 of 2" / "Allied Hero" / "Foreign Hero"), hero spell strip, sticky leather footer for
  hero actions, compact hero sheet on short screens (fits 1280x720), exchange headers keep full names, leaderboard
  self row, public town and public hero views shrink to their content (public hero shows a threat estimate),
  spellbook keeps its height between tabs, recruit cards use two stat columns (no overflow), dash instead of a
  cost when 0 creatures are selected, inline "Trading Post" text link, no doubled "(you)" when a player is named You.

## In progress
- nothing

## Next
- When the real server is up: re-run the same click-through against it (ids/classes are listed at the top of
  client/ui/modals.ts).

## Known problems
- Console shows a Chromium "Canvas2D: Multiple readback operations using getImageData" warning even with no dialog
  open: it comes from the adventure-map renderers, not from client/ui/modals* (the dialogs read pixels through one
  willReadFrequently scratch canvas).
- While testing, another agent's half-saved client/views/battle.ts briefly raised vite's error overlay (missing
  ./battle/battle.css); not a modal problem.
- Pre-existing type errors in other agents' files (client/ui/hud.ts, client/views/battle/hud.ts, tests/server) — the
  modal files typecheck clean.
