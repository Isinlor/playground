# client-integration progress log

Agent "client-integration": makes the client modules work together and fixes what a player hits.
Vite port 5186. Owns client/views/**, client/ui/**, client/main.ts (minimal), client/dev/offline*.ts +
offline.html (real harness bugs only). NOT mine: client/render/** (art-polish), server/**, tests/server/**.
Screenshots: screenshots/ci-*.png. Playwright scripts live in the scratchpad (not in the repo).

## Done
- (round 1, cut off) items 1 + 2 implemented (battle.ts deferReveal/armReveal/reveal; adventure.ts
  mapHidden/pause/resume, prebakeQuietUntil; minimap.ts battleShown; hud.ts battleVisible).
- (round 2) Verified 1 + 2 in Chromium: the click on a monster 5 tiles away walks for ~700 ms, the overlay
  shows ~150 ms after the walk ends (screenshots ci-v1-*.png); the adventure view draws 0 frames under the
  overlay; no long tasks during a 26 s auto battle nor in the 3 s after closing the result.

- 3a creature scale: battle/sprites.ts unitSize(artScale) = 2.9 * scale^-0.35 hex radii (was 2.0 flat): a foot
  soldier stands ~2 rows tall, dragons/giants overlap neighbours; feet stay on the hex (hit testing unchanged),
  depth sort by row was already there; bodyPoint/headPoint/prewarm/chain marks follow the per-sprite size.
- 3b combat log: text.ts lines carry parts with side-tagged names (coloured with the side's light colour in the
  log); when a creature fights on both sides: "Your 5 Longbowmen shoot the enemy Longbowmen ..." (spectators:
  "Ravenna's ..."). tests/client/battle-text.test.ts (6 tests).
- 3c status pill: "Your turn · X" only while input is open; while the own order plays: "Carrying out your
  orders…" / "Your 6 Longbowmen advance|attack|shoot|defend|wait" / "<hero> casts <spell>".
- 6 fast auto battles: when the viewer's side is on auto (or side null = watching) playback is max(4, 2.5 x
  chosen) x; director steps for death (1.6x), end (1x), retreat (1.5x), round (2.5x) are capped (never below the
  chosen speed); floating numbers age at <= 2x. "Skip to result" button (#battle-btn-skip, under the status
  pill, Space) completes everything and keeps skipping until the end. 18 brigands: 14 s instead of ~70 s.
- Result dialog no longer shows the fading "Victory!" banner behind its title (hud.hideBanner()).

- 4 map cosmetics: new adventure/artbox.ts measures each sprite variant's painted box once (drawn by the
  real renderer into a scratch canvas, alpha scan, cached per town faction+fort / mine resource / dwelling
  creature / monster creature / hero class). The path's target badge floats centred over the target's art,
  just above its top (town roof, sawmill trees, dragon wings, hero banner), clamped on screen at the top edge.
  Monster word plaques: under the feet as before when the tile below is clear; when something there reaches
  up into that spot (a troll, a hero, a gold pile...) the plaque moves above the monster's head if that space
  is clear (the target badge then floats above the plaque); boxed in on both sides it sits over the
  monster's own feet. Screenshots ci-b4-*-after.png (town, mine, dwelling, plaques, wisp, dragon).

- 5 full play-loop QA in the offline harness at 1440x900 and 1280x720 (Playwright, console errors captured:
  none). Covered: hero select (list / map / N / Space), path preview + march, resource / chest / artifact
  (slot and backpack) pickups, mine capture + kingdom income, dwelling recruit, shrine / statue / well /
  portal, hero screen equip / unequip, adventure spells (Farsight, Waygate), town (build, recruit to hero /
  garrison, move / split stacks, tavern hire, mage guild), battles vs monster / hero / garrison (move, shoot,
  melee with direction, wait, defend, spells, auto, skip, speed, retreat, W D S A R Space Enter Esc), level-ups,
  market NPC trade, trading post (post / accept / cancel), alliance (create / invite / leave, alliance chat),
  Hall of Renown, kingdom, help (?), chat (global / whisper / alliance, C), arrows / WASD scroll, disconnect
  on the map and in battle. Bugs found and fixed:
  - level-up dialog: an option made obsolete by an earlier pick (skill already Expert, no free slot) is shown
    disabled with the reason; with no usable option a Continue button takes the stat only. A refused answer
    no longer leaves the dialog busy forever (server error or 5 s timeout re-enables it).
  - melee tooltip: retaliation range now counts the strike killing part of the stack; "Only if the stack
    survives your strike" when the strike may destroy it.
  - result dialog no longer repeats "Victory!" / the xp line / the raised line in its paragraph
    (battle/text.ts resultText); wait / defend / morale log lines name the stack with its count.
  - C focuses the chat even while the (disabled) alliance tab is selected: it switches to Global.
  - camera: after Waygate or a retreat home the map shows the selected hero again (it stayed on the old
    spot; adventure.ts followTeleport); a walk into a portal was already settled by onWalkFinished.
  - toasts: the stack moves below the top dialog's title bar / close button when it would cover them (at
    1440x900 it covered the X of the hero and help dialogs); world news (new day, herald, level-up...) that
    arrives while the battle overlay is up waits until it closes instead of covering the enemy's top ranks
    and the result dialog; error toasts still show at once.
  - harness parity (client/dev/offline.ts): build / hire / trade / dismiss notices like the server sends; the
    messages queued during simulateDisconnect are delivered on reconnect (like the real Net).

- 7 final check: npm run build && npm run e2e pass (screenshots/e2e-*.png looked at).

## In progress
- (none)

## Next
- (none planned)

## Known problems (not in my files, for art-polish)
- Chrome warned "Multiple readback operations using getImageData are faster with willReadFrequently" from
  client/render/* (objects.ts / town.ts / map/sprite.ts / map/textures.ts) when last checked (08:49);
  art-polish has since marked AP-3 (this warning) done — not re-checked by me.
- First load without ?explore: chunk bakes give frame spikes of 200-290 ms (cpuMax) in the first seconds
  (art-polish AP-2). The paintGround crash seen mid-edit earlier (terrain.ts) is gone.
