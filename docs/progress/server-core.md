# server-core progress log

Agent: server-core (second instance; resumed the predecessor's work, no restart).

## Done
- (predecessor) all modules exist: server/main.ts config.ts context.ts auth.ts persistence.ts session.ts
  sync.ts game.ts server/game/*.ts; tests/server/helpers.ts; core-zz-smoke.test.ts passes.

## In progress
- Reviewing predecessor code; running tests/server/core-auth.test.ts.

## Next
- core test suites: sync/fog, movement, interactions, towns, army, heroes/level-up, time, persistence,
  robustness. Fix bugs found. Review intents against SPEC 2.1-2.9.

## Known problems
- (none recorded yet)
