# ui-core progress log

Agent "ui-core": login screen, HUD, chat, toasts, global theme, icons. Vite port 5184.
Files owned: client/ui/styles.css, login.ts, hud.ts, chat.ts, icons.ts, dom.ts, client/dev/preview-ui.{html,ts}.

## Done
- Round 1 (first agent, cut off): styles.css, dom.ts, icons.ts (stable APIs used by ui-modals), login.ts, chat.ts, hud.ts.
- Round 2:
  - hud.ts: fixed 6 TS errors; literal "null" text (native Element.append stringifies null -> use dom.ts append()).
  - Hero card restructured: 72px portrait (frame no longer stretches), name / class / primary stats (heroTotalStats,
    tooltip explains each stat) / status line (town, battle, resting, terrain+coords); full-width movement bar,
    mana + xp bars; army strip with scale-normalized creature sprites.
  - Town rows: visiting hero portrait + hammer when a building can still be raised today. Ticker/chronicle use a
    scroll icon. Toasts: accent stripe per kind, uniform min width. Resource deltas float below the box.
  - Chronicle: identical text+kind within 10 s collapses into one row with a "×N" chip (ticker shows "(×N)");
    row icons sit in a fixed 20px column (toast icons are 22-26px).
  - Menu: hamburger glyph CSS (was invisible at <1366px); "Begin anew" restart (faction picker, #btn-restart) shown
    only when the player holds no town (no other UI sent {t:'restart'}). Narrow-screen label hiding now targets
    only the bar buttons (it was also blanking #btn-logout inside the dropdown at 1280px); logout label centered.
  - Chat: sender colors refreshed when players sync (were grey after a reconnect); re-render on alliances.
  - Renamed HUD classes that collided with modals.css: .hero-stats->.hc-stats, .status-dot->.conn-dot,
    .ally-tag->.pl-tag, .you-tag->.pl-you. Re-checked: every class shared with modals.css is scoped there.
  - Login backdrop: castles now stand on hills running to the bottom edge (were floating flat-bottomed crags),
    rim light fades downward, low mist band in front.
  - icons.ts (additive): MiscIconName += power, knowledge, hammer, castle, scroll.
  - client/dev/preview-ui.html (+ .ts): all icons at UI sizes on wood/parchment + widgets.
  - Playwright behaviour script (scratchpad, not in repo): 60 checks pass — toasts, chronicle (+collapse), menu,
    hotkeys H/T/M/K/L/C/N/Space/Esc, chat send/whisper//w/collapse/unread, hero/town row clicks, reconnect banner,
    level-up prompt + dialog, restart without towns, logout ({t:'logout'}, token cleared, reload), tooltips,
    login via Enter, 1280 top bar overflow. Login at 1440x900 / 1280x720: no overflow, validation + auth errors.

## In progress / next
- Nothing open on the ui-core side. Re-checked over the live adventure map + minimap (landed late in this
  round): toasts, reconnect banner, chronicle and chat stay legible (screenshots ui-core-overmap*.png).

## Known problems
- Most behaviour shots were taken while the adventure view was still a stub (black map); only hud-1440,
  side-zoom and overmap* show the real map.
- Not mine: client/views/battle/hud.ts(156) passes a nullable child to native Element.append (TS error, and it
  would print "null"); dom.ts append() skips null. tests/server/core-interactions.test.ts(238) TS error.
