# server-core progress log

Agent: server-core (second instance; resumed the predecessor's work, no restart).

## Done
- (predecessor) all modules exist: server/main.ts config.ts context.ts auth.ts persistence.ts session.ts
  sync.ts game.ts server/game/*.ts; tests/server/helpers.ts; core-zz-smoke.test.ts passes.
- Reviewed predecessor code. Fixes: kicked connection also gets authError (client Net auto-resumes on
  close -> two tabs kicked each other forever); GameApi helpers used by battles never throw (log);
  interact() tolerates missing player; newcomer protection also checked when a town gate is reached
  through a guard fight; game.interact warns when called for a hero still in battle.
- helpers.ts extended: TestClient.view (client-store mirror) + until() + act(); connect(url, headers);
  findArenaSite/paintArena/setTile (deterministic terrain), setArmy, makeVeteran, ally, rollDay.
- Test suites, all green: core-auth (mapSize 128: a 64 map has only 6 start sites), core-sync,
  core-movement, core-interactions, core-towns, core-army, core-heroes, core-time, core-persistence,
  core-http, core-robustness (seeded fuzz of every intent; also clean on 8 extra seeds offline).
- persistence.ts hardened: malformed entities dropped on load, hero armies / player resources
  normalized, temp file removed when a write fails, directory fsync, refuses to start if a corrupt file
  cannot be moved aside (never overwrites it), unused sync writer removed.
- main.ts: hidden files (".env", ".git") are never served from the static dir.
- session.ts: X-Forwarded-For only trusted from a loopback peer (clientAddress); at most
  MAX_REGISTRATIONS_PER_HOUR (10) new accounts per client address and hour (loopback exempt).
- Reviewed intents against SPEC 2.1-2.9 and section 4: no other missing rule found.
- Final check: `npx tsc --noEmit` clean for server/, shared/, tests/ (only client/ errors of other
  agents); `npx vitest run` 31 files / 630 tests green (incl. battles-* and social-*).

## In progress
- (nothing)

## Next
- (handed over in the final result: apiNotes for server-battles and client agents)

## Known problems
- Accounts/players never expire: abandoned players keep their start site forever (design limit).
- The registration limit is in memory (per process); it resets on restart.
