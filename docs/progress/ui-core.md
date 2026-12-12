# ui-core progress log

Agent "ui-core": login screen, HUD, chat, toasts, global theme, icons. Vite port 5184.
Files owned: client/ui/styles.css, login.ts, hud.ts, chat.ts, icons.ts, dom.ts, client/dev/preview-ui.*.

## Done (by the first ui-core agent, cut off by a usage limit)
- styles.css (global theme), dom.ts, icons.ts (stable APIs, imported by ui-modals), login.ts, chat.ts, hud.ts.

## Round 2 (resumed agent)
- [in progress] Fix hud.ts TypeScript errors + literal "null" text in rows (native Element.append stringifies null;
  use dom.ts append()).
- [next] Visual verification with Playwright: login (1440x900, 1280x720), HUD, chat, toasts, reconnect banner,
  keyboard shortcuts, level-up prompt. Iterate on polish.

## Known problems
- (none recorded yet)
