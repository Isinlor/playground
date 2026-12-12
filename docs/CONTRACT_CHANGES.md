# Contract changes log

Additive changes to contract files made by agents, one line each:
`- <file>: <change> — <reason> (<agent>)`

- shared/types.ts: optional `BattleState.killedHp?: [number, number]` (engine-maintained hp of enemy creatures killed per side) — SPEC 2.8 killedHp is "hp of creatures killed by each side"; deriving it from net losses credited friendly-fire kills (Starfall, breath) to the opponent and dropped kills later revived (battle)
