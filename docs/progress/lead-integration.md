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
