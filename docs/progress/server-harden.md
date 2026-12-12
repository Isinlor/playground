# server-harden progress

## Done
- Read SPEC, contracts and all server code (session, sync, game/*, battles, battleResults, social, market, leaderboard, persistence).
- tests/server/e2e-fixtures.ts: shared helpers (joinPlayer, unthrottle, arena, invariantProblems, worldSnapshot, driveBattle,
  recordErrors, fogProblems, settle).
- tests/server/e2e-scenario.test.ts: 13 green multi-client scenario tests.
- Fixes (all with regression tests in tests/server/e2e-exploits.test.ts, verified to fail without the fix):
  1. server/game/movement.ts: an enemy hero with an empty army could not be attacked (battles refuse empty defenders), so it
     blocked town gates / passages forever -> it now flees (respawnDefeatedHero, no battle/plunder/stats, attacker pays the step).
  2. server/game/heroes.ts respawnDefeatedHero: a hero beaten/retreating on its own town gate respawned on that same gate ->
     now placed on a free tile beside the town.
  3. server/game/movement.ts sendHeroPath: non-allied observers got the full path (destination in fog) -> now only the stretch
     they see plus one step at each end.
- tests/server/e2e-exploits.test.ts: 14 green tests (blockers, fog, duplication, races, leaks/growth).
- Full suite green after the fixes (33 files).

## In progress
- tests/server/e2e-fuzz.test.ts (hostile inputs for every C2S message type).

## Next
- Optional: per-address connection cap, failed-login throttle per address, forwarded-loopback exemption in session.ts.

## Known problems
- none open in the test suites.
