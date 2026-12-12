# server-harden progress

## Done
- Read SPEC, contracts and all server code (session, sync, game/*, battles, battleResults, social, market, leaderboard, persistence).
- tests/server/e2e-fixtures.ts: shared helpers (joinPlayer, unthrottle, arena, invariantProblems, worldSnapshot, driveBattle).
- tests/server/e2e-scenario.test.ts: 13 green multi-client scenario tests (3 players, explore, pickups, monster battles auto/manual,
  build/recruit over days, hire, transfers, chat, alliance, trading, PvP, town capture, leaderboard, reconnect mid-battle,
  restart with persistence, real-time day rollover).

## In progress
- Server fixes for exploits found by reading:
  1. Enemy hero with an empty army cannot be attacked -> blocks town gates / passages forever (fix: rout in movement.ts).
  2. Defeated/retreated hero respawns on the very gate it was beaten on (fix: respawn next to the town in heroes.ts).
  3. heroPath leaks the full destination path to non-allied observers through fog (fix: trim to visible part).

## Next
- tests/server/e2e-exploits.test.ts (regressions for the fixes above + authorization/fog/duplication/race/leak checks).
- tests/server/e2e-fuzz.test.ts (hostile inputs for every C2S message type).
- Optional: per-address connection cap and login throttling in session.ts.

## Known problems
- none open in the test suites (full suite was green: 31 files / 631 tests before my changes).
