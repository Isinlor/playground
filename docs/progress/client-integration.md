# client-integration progress log

Agent "client-integration": makes the client modules work together and fixes what a player hits.
Vite port 5186. Owns client/views/**, client/ui/**, client/main.ts (minimal), client/dev/offline*.ts +
offline.html (real harness bugs only). NOT mine: client/render/** (art-polish), server/**, tests/server/**.
Screenshots: screenshots/ci-*.png. Playwright scripts live in the scratchpad (not in the repo).

## Done
- (starting) read SPEC 1/2/5, dev-harness, progress logs of client-adventure, client-battle, ui-core, ui-modals.

## In progress
1. Battle overlay waits for the attacker's walk (viewState.walkRemainingMs, cap 2.5 s).
2. Pause adventure view + minimap while #battle-root is shown / a full modal covers the map.
3. Battle readability: creature scale, side-named combat log, status pill during own animation.
4. Map cosmetics: target badges on multi-tile buildings, monster word badges.
5. Full play-loop QA at 1440x900 and 1280x720.

## Next
- see "In progress"

## Known problems
- (none recorded yet)
