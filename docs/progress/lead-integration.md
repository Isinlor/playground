# Lead integration notes

Bugs found by the two-browser e2e run against the real server (tests/e2e/run.cjs):

1. Battle view: a click on Auto during the opening animation of a battle sends nothing (the server already
   handed the turn to the player; the view was still animating the AI's opening 'wait' events). A second
   click after the animation works. Every action button must work, or queue, during animations.
   FIXED (lead): onAction('auto') no longer needs the adopted board state; autoOn() falls back to the latest
   state. The e2e run passes against the production build.
2. The fuzz suite (tests/server/e2e-fuzz.test.ts, written by server-harden before it was cut off) had three test
   bugs, now fixed: B's arena could erase A's dwelling (findArenaSite ignores non-town objects, paintArena deletes
   them), a lone surrogate in chat is repaired rather than rejected, and the unauthenticated probe loop exceeded
   the per-connection rate limit. 39/39 pass; the full suite has 697 tests.
3. Open: an auto battle takes ~70 s to animate at 1x (148 events) - too slow when the player chose Auto.

## Session 3 (Dec 13, after the weekly limit reset)
Done and pushed (branch claude/busy-darwin-10fg2r; pushing works again):
- Offline demo artifact published: https://claude.ai/artifact/9jCMmqULUvTuvoaY3ZmBEq
  (slug 46ad58ea-c0cf-44c8-acfe-a2be8bba2eea; build with `npm run demo`, publish dist-demo/index.html with
  publish_files; republish = same slug + base_version from get_artifact).
- Map tooltip fix (empty box after an overlay closes), favicon, help dialog (menu + ?), narrow-window top bar,
  chat folded under 900 px, notifications below the reconnect banner, Dockerfile (tested with a real build).
- Server: dormant realm recycling (DORMANT_DAYS), notice for realm-less players, restart announcement,
  retired realms leave their alliance.
- Checks: reconnect after restart OK; 33-bot load p99 11 ms; 61-day soak OK; e2e PASSED (auto battle ~20 s).

Polish workflow (ww988pzod) finished; everything below is committed and pushed:
- Agents' final work: mountains drawn as peaks, terrain bakes ~35% faster, readback warning gone, camera follows
  teleports, toasts clear of dialogs and battles, level-up and battle text fixes.
- Lead: camera for a player with no hero/town (explored centre, moves to the new town after Begin anew); the
  no-realm notice is dropped once a realm exists (text now in shared/protocol.ts); dead patchSeam removed.
- Review workflow (find -> adversarial verify -> fix, render and UI areas): no regressions in the agents' work;
  fixed a level-up double pick (5 s timer), server notices held during battles, and the dark line along
  chunk-row joins at dpr > 1.5 (bottom chunk margin). Lead: on a kick the battle overlay and dialogs close, no
  reconnect banner without a session, toasts in the corner on the login screen; reopening a dialog runs the
  replaced spec's onClose.
- Checks at 1ccfc8a: tsc clean, 727 tests, build OK, e2e PASSED; kick/reconnect scenario passes against the real
  server; demo republished (version 3) with no console errors at 1440x900 and 1280x720.

Known limits: warm chunk bakes ~30-34 ms (target 20 ms met on light chunks only; per-pixel ground is the floor),
cold start-up bakes ~77 ms, first creature frame ~15 ms of JIT warm-up.
