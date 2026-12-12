# Contract changes log

Additive changes to contract files made by agents, one line each:
`- <file>: <change> — <reason> (<agent>)`

- shared/types.ts: optional `BattleState.killedHp?: [number, number]` (engine-maintained hp of enemy creatures killed per side) — SPEC 2.8 killedHp is "hp of creatures killed by each side"; deriving it from net losses credited friendly-fire kills (Starfall, breath) to the opponent and dropped kills later revived (battle)
- server/types.ts: `GameApi.interact(heroId)` and optional `keepArmy` parameter of `GameApi.respawnDefeatedHero` — battle results must run the visit-tile interaction after a won guard fight (SPEC 2.8) and move a retreating hero home without emptying its army (server-core)
