# Banners of Aethra

A browser-based fantasy strategy MMO in the style of the classic 1990s turn-based strategy games.
Players share one persistent world map. Each player builds up towns, leads heroes with creature
armies across the map, and fights turn-based battles on a hex grid against neutral monsters, other
players and their towns. Players can chat, form alliances and trade resources.

The game is original: its factions, creatures, heroes, names and rules were made for this project, and
all of its art is drawn procedurally in code. There are no image or sound assets.

## Running it

Requires Node 22 or newer.

```bash
npm install
```

### Development

```bash
npm run dev
```

This starts the game server (`tsx watch`, port 8080) and the Vite dev server (port 5173), which proxies
the WebSocket at `/ws` to the game server. Open http://localhost:5173, register an account, pick a
faction and play. To see the multiplayer side, open a second browser profile or a private window and
register a second account.

### Offline single-player sandbox

http://localhost:5173/offline.html runs the full client against an in-browser simulation of the server
with three bot rivals. You don't need an account and nothing is saved. Query parameters such as
`?battle=1`, `?open=town`, `?rich=1` and `?explore=1` jump straight to a feature; see
[docs/dev-harness.md](docs/dev-harness.md).

```bash
npm run demo
```

builds the same sandbox as one self-contained page, `dist-demo/index.html`, with every script and style
inline. It needs no server and can be hosted as a single static file.

### Production

```bash
npm run build
```

```bash
npm start
```

`npm run build` puts the client in `dist/client` and bundles the server into `dist/server.mjs`.
`npm start` serves both from one port (default 8080): static files, the WebSocket at `/ws`, and a
health check at `/healthz`. The world and accounts are saved as JSON in `./data` every 30 seconds and
on shutdown (SIGINT or SIGTERM).

### Docker

```bash
docker build -t aethra .
```

```bash
docker run -p 8080:8080 -v aethra-data:/data aethra
```

The image builds the client and server, runs as an unprivileged user, keeps the world in the `/data`
volume, and saves it on `docker stop`. Pass settings with `-e`, for example `-e MAP_SIZE=128`.

### Configuration

The server reads these environment variables:

| Variable | Default | Meaning |
|---|---|---|
| `PORT` | `8080` | HTTP and WebSocket port |
| `DATA_DIR` | `./data` | where `world.json` and `accounts.json` are stored |
| `DAY_MS` | `180000` | real-time length of one game day in ms (3 minutes) |
| `MAP_SIZE` | `96` | world size in tiles (64 to 192) for a newly generated world |
| `SEED` | random | world generation seed for a new world |
| `MAX_HEROES` | `4` | heroes per player |
| `TURN_MS` | `45000` | turn time limit in player-versus-player battles |
| `DORMANT_DAYS` | `14` | when the world is full, a realm whose owner has been away this many days makes room for a newcomer (`0` turns this off) |
| `STATIC_DIR` | `dist/client` | directory of the built client |

The world is generated on first start and kept afterwards. Delete `DATA_DIR` to start a fresh world.

### World capacity

Every player starts in a start-site town, and a world has a fixed number of them:

| `MAP_SIZE` | 64 | 96 | 128 | 160 | 192 |
|---|---|---|---|---|---|
| Players | 6 | 12 | 21 | 33 | 48 |

When every start site is taken, a newcomer takes over the realm of the player who has been away the
longest, if that is at least `DORMANT_DAYS`. That player's heroes leave the map, their mines and
dwellings become free, their trade orders are cancelled and their towns turn neutral. Their account
stays: when they come back they can start over from the game menu wherever a start site is free. A
player who is online, fighting a battle or defending a town is never retired. If nobody qualifies, the
registration is refused with "The world is full". For more players, run several worlds (one server
process and `DATA_DIR` each).

### Limits against abuse

Every message is limited to 16 KB, checked against a schema for its type, and rate-limited per
connection (30 per second, bursts of 60); chat has its own limit of a few lines in a row. Per client
address, the server accepts at most 10 new accounts an hour, 32 open connections, and 30 failed logins
in 15 minutes; a connection that has not logged in after 10 minutes is closed. Connections from the
same machine (loopback) are exempt, so tests and a local reverse proxy are not throttled. Behind a
reverse proxy on the same machine, the server takes the client address from `X-Forwarded-For`; it
ignores that header from anyone else.

## How to play

- **Your realm.** You start with one town, one hero and a small army. The world runs on a real-time
  clock: every game day (3 minutes by default) heroes regain their movement points and every player,
  online or not, collects income from towns and mines. Each week, creatures grow in the dwellings.
- **Adventure map.** Click your hero to select it, click a tile to preview the path (green is
  reachable today, red is beyond today's movement), and click the same tile again to go. Walk onto
  resources, chests and artifacts to pick them up. Capture mines for daily income, visit shrines,
  statues and wells, and use portals. Monsters guard the tiles around them. The map stays dark until
  your heroes, towns or allies have seen it.
- **Towns.** Build one structure per town per day: the hall raises income, the fort strengthens
  defenders and creature growth, dwellings unlock creatures, the mage guild teaches spells, the tavern
  hires heroes, and the marketplace trades resources.
- **Heroes.** Heroes gain experience in battle, raise a primary stat at each level, and choose new
  secondary skills or improve old ones. They carry up to seven creature stacks, wear artifacts and cast
  spells.
- **Battles.** Battles are fought on a 15×11 hex field. Creatures act in order of speed. Each creature
  can move, attack, shoot, wait or defend. Defenders retaliate, and many creatures have special
  abilities. Your hero can cast one spell per round. Battles against monsters can be played manually or
  left to the computer; a battle on auto plays at four times the speed, and Skip to result jumps to the
  end. In player-versus-player battles each turn has a time limit, and an offline defender is played by
  the computer.
- **Other players.** Chat on the global, alliance and whisper channels. Found or join an alliance:
  allies share vision and cannot attack each other. Post or accept offers on the trading post (the
  goods are held in escrow). Climb the leaderboard. New players are protected from attacks for their
  first three game days.

Keyboard shortcuts: `H` hero, `T` town, `M` market, `K` kingdom overview, `L` leaderboard, `C` chat,
`N` or `Space` next hero, arrow keys or `WASD` to scroll the map, `?` how to play, `Esc` to close a
dialog. In battle: `W` wait, `D` defend, `S` spellbook, `A` auto, `R` retreat, `Space` skip the
animation (on auto: skip to the result).

## Architecture

```
shared/   game rules used by both server and client (pure TypeScript, no I/O)
server/   authoritative Node server: HTTP, WebSocket sessions, game logic, persistence
client/   browser client: state store, canvas views, DOM interface, procedural art
tests/    vitest suites for shared logic and the server, plus a Playwright end-to-end run
docs/     specification and module notes
```

- **One source of rules.** Movement costs, pathfinding, vision, the battle engine, the battle AI,
  economy and world generation live in `shared/` and are used by both sides. The client uses them to
  preview paths, costs and damage. The server re-checks every request and is the only authority.
- **Server.** A single Node process (`server/main.ts`) owns the world in memory and applies player
  intents received over WebSocket (`shared/protocol.ts`). Every message is validated and rate-limited.
  Each player receives only what they may see: the server keeps a per-player fog-of-war bitset and sends
  per-entity diffs. Battles are deterministic and seeded; they survive reconnects and server restarts.
  Persistence is atomic JSON snapshots.
- **Client.** The adventure map and battles are drawn on a Canvas 2D element. The interface panels
  are DOM. All art, from terrain, towns and creatures to portraits and icons, is drawn procedurally and
  cached in offscreen canvases.

[docs/SPEC.md](docs/SPEC.md) contains the full rules and module contracts.

## Tests

```bash
npm test
```

```bash
npm run typecheck
```

```bash
npm run e2e
```

`npm test` runs the vitest suites. They cover the battle engine and AI, rules, pathfinding, vision and
world generation, and the server over real WebSocket connections: authentication, movement,
economy, battles, chat, alliances, the trading post, persistence and malformed input. `npm run e2e`
builds nothing on its own. It expects `npm run build` to have run first; it then starts the production
server and plays through registration, movement, a town and a battle with two browsers.
