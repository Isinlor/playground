// Server core: hero intents and helpers (SPEC 2.5): level-up flow, equip / unequip, adventure spells
// (Farsight, Waygate), respawnDefeatedHero, captureTown.
import { afterAll, beforeAll, beforeEach, describe, expect, it } from 'vitest';
import type { Hero, SkillId, TownObj } from '../../shared/types';
import { BACKPACK_MAX } from '../../shared/constants';
import { bitGet } from '../../shared/grid';
import { FARSIGHT_RADIUS, SPELLS, WAYGATE_MOVE_COST } from '../../shared/data/spells';
import { SKILL_LIST } from '../../shared/data/skills';
import { xpForLevel } from '../../shared/rules';
import {
  TestClient, firstHero, freeTiles, heroesOf, homeTown, placeHero, setArmy, sleep, startTestServer, uniqueName,
  type AuthResult, type TestServer,
} from './helpers';

let srv: TestServer;
let a: { c: TestClient; auth: AuthResult };
let heroA: Hero;
let town: TownObj;

async function expectError(msg: unknown, re: RegExp | string): Promise<void> {
  await a.c.act(msg);
  const err = await a.c.next('error');
  if (typeof re === 'string') expect(err.error).toBe(re);
  else expect(err.error).toMatch(re);
}

beforeAll(async () => {
  srv = await startTestServer();
  const c = await TestClient.connect(srv.url);
  a = { c, auth: await c.register(uniqueName('heA'), 'covenant') };
  heroA = firstHero(srv.ctx, a.auth.playerId);
  town = homeTown(srv.ctx, a.auth.playerId);
});

afterAll(async () => {
  await a.c.close();
  await srv.close();
});

beforeEach(async () => {
  heroA.inBattle = null;
  placeHero(srv.ctx, heroA.id, town.x, town.y);
  await sleep(120);
  a.c.drain();
});

describe('level-up flow', () => {
  it('grantXp queues one choice per level; levelUp answers the oldest with an offered skill', async () => {
    heroA.xp = 0;
    heroA.level = 1;
    heroA.levelUps = [];
    heroA.skills = [];
    const stats = heroA.attack + heroA.defense + heroA.power + heroA.knowledge;
    srv.ctx.game.grantXp(heroA.id, xpForLevel(3));
    expect(heroA.level).toBe(3);
    expect(heroA.levelUps.length).toBe(2);
    expect(heroA.attack + heroA.defense + heroA.power + heroA.knowledge).toBe(stats + 2);
    await a.c.next('event', (m) => m.event.type === 'levelUp');
    await a.c.next('event', (m) => m.event.type === 'levelUp');
    const first = heroA.levelUps[0];
    expect(first.skillOptions.length).toBeGreaterThan(0);

    const notOffered = SKILL_LIST.map((s) => s.id).find((id) => !first.skillOptions.includes(id)) as SkillId;
    await expectError({ t: 'levelUp', heroId: heroA.id, skill: notOffered }, 'That skill was not offered');
    await expectError({ t: 'levelUp', heroId: heroA.id, skill: 'juggling' }, 'Unknown skill');
    await expectError({ t: 'levelUp', heroId: heroA.id, skill: null }, 'Choose one of the offered skills');

    const pick = first.skillOptions[0];
    await a.c.act({ t: 'levelUp', heroId: heroA.id, skill: pick });
    expect(heroA.skills.find((s) => s.id === pick)?.level).toBe(1);
    expect(heroA.levelUps.length).toBe(1);
    await a.c.act({ t: 'levelUp', heroId: heroA.id, skill: heroA.levelUps[0].skillOptions[0] });
    expect(heroA.levelUps.length).toBe(0);
    await expectError({ t: 'levelUp', heroId: heroA.id, skill: pick }, /no pending level-up/);
    await a.c.until((v) => (v.heroes.get(heroA.id) as Hero | undefined)?.levelUps.length === 0, 2000, 'level-ups synced');
  });

  it('grantXp ignores invalid amounts and unknown heroes', () => {
    const xp = heroA.xp;
    for (const v of [NaN, -100, 0, Infinity]) srv.ctx.game.grantXp(heroA.id, v);
    srv.ctx.game.grantXp('h-none', 1000);
    expect(heroA.xp).toBe(xp);
  });
});

describe('artifacts', () => {
  it('equip swaps a backpack item into its slot; unequip moves it to the backpack', async () => {
    heroA.artifacts = { weapon: 'ironbound_blade' };
    heroA.backpack = ['sunforged_saber', 'ring_of_vigor'];
    await a.c.act({ t: 'equip', heroId: heroA.id, backpackIndex: 0 });
    expect(heroA.artifacts.weapon).toBe('sunforged_saber');
    expect(heroA.backpack).toEqual(['ironbound_blade', 'ring_of_vigor']);
    await a.c.act({ t: 'equip', heroId: heroA.id, backpackIndex: 1 });
    expect(heroA.artifacts.ring).toBe('ring_of_vigor');
    expect(heroA.backpack).toEqual(['ironbound_blade']);
    await a.c.act({ t: 'unequip', heroId: heroA.id, slot: 'ring' });
    expect(heroA.artifacts.ring).toBeUndefined();
    expect(heroA.backpack).toEqual(['ironbound_blade', 'ring_of_vigor']);
  });

  it('validates indices, slots and backpack space', async () => {
    heroA.artifacts = { weapon: 'ironbound_blade' };
    heroA.backpack = [];
    await expectError({ t: 'equip', heroId: heroA.id, backpackIndex: 0 }, 'The backpack is empty');
    heroA.backpack = ['ring_of_vigor'];
    await expectError({ t: 'equip', heroId: heroA.id, backpackIndex: 1 }, 'Invalid backpack slot');
    await expectError({ t: 'unequip', heroId: heroA.id, slot: 'boots' }, 'Nothing is equipped in that slot');
    await expectError({ t: 'unequip', heroId: heroA.id, slot: 'tail' }, 'Unknown artifact slot');
    await expectError({ t: 'unequip', heroId: heroA.id, slot: '__proto__' }, 'Unknown artifact slot');
    heroA.backpack = new Array<string>(BACKPACK_MAX).fill('ring_of_vigor');
    await expectError({ t: 'unequip', heroId: heroA.id, slot: 'weapon' }, 'The backpack is full');
    expect(heroA.artifacts.weapon).toBe('ironbound_blade');
    heroA.backpack = ['not_an_artifact'];
    await expectError({ t: 'equip', heroId: heroA.id, backpackIndex: 0 }, 'Unknown artifact');
    heroA.backpack = [];
  });
});

describe('adventure spells', () => {
  it('Farsight costs mana and explores a wide disc around the hero', async () => {
    heroA.spells = ['farsight'];
    heroA.mana = 50;
    const w = srv.ctx.world.map.width;
    const dx = heroA.x + FARSIGHT_RADIUS < w ? FARSIGHT_RADIUS : -FARSIGHT_RADIUS;
    await a.c.act({ t: 'castAdventure', heroId: heroA.id, spell: 'farsight' });
    expect(heroA.mana).toBe(50 - SPELLS.farsight.mana);
    expect(bitGet(srv.ctx.core.explored.get(a.auth.playerId), heroA.y * w + heroA.x + dx)).toBe(true);
    expect((await a.c.next('notice')).kind).toBe('good');
  });

  it('rejects unknown, battle-only, unknown-to-the-hero and unaffordable spells', async () => {
    heroA.spells = ['farsight', 'firebolt'];
    heroA.mana = 2;
    await expectError({ t: 'castAdventure', heroId: heroA.id, spell: 'meteor' }, 'Unknown spell');
    await expectError({ t: 'castAdventure', heroId: heroA.id, spell: 'firebolt' }, /can only be cast in battle/);
    await expectError({ t: 'castAdventure', heroId: heroA.id, spell: 'waygate' }, /does not know/);
    await expectError({ t: 'castAdventure', heroId: heroA.id, spell: 'farsight' }, 'Not enough mana');
    expect(heroA.mana).toBe(2);
  });

  it('Waygate teleports to the nearest other own town for mana and movement', async () => {
    const neutral = Object.values(srv.ctx.world.objects).find((o): o is TownObj => o.kind === 'town' && o.owner === null && !o.startSite);
    if (!neutral) throw new Error('no neutral town');
    srv.ctx.game.captureTown(neutral.id, a.auth.playerId, null);
    expect(neutral.owner).toBe(a.auth.playerId);
    await a.c.next('event', (m) => m.event.type === 'townCaptured');

    heroA.spells = ['waygate'];
    heroA.mana = 30;
    heroA.movement = WAYGATE_MOVE_COST - 1;
    await expectError({ t: 'castAdventure', heroId: heroA.id, spell: 'waygate' }, /movement points/);
    heroA.movement = 1000;
    // From the home town gate the nearest OTHER town is the captured one.
    await a.c.act({ t: 'castAdventure', heroId: heroA.id, spell: 'waygate' });
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: neutral.x, y: neutral.y });
    expect(heroA.mana).toBe(30 - SPELLS.waygate.mana);
    expect(heroA.movement).toBe(1000 - WAYGATE_MOVE_COST);
    expect((await a.c.next('event', (m) => m.event.type === 'townEntered')).event).toMatchObject({ townId: neutral.id });
    neutral.owner = null;
  });
});

describe('defeat and capture helpers', () => {
  it('respawnDefeatedHero empties the army and moves the hero to the nearest own town with 0 movement', async () => {
    const spot = freeTiles(srv.ctx, town.x + 6, town.y + 6, 6)[0];
    placeHero(srv.ctx, heroA.id, spot.x, spot.y);
    setArmy(srv.ctx, heroA.id, [['thrall', 9]]);
    heroA.inBattle = 'b-lost';
    heroA.mana = 7;
    heroA.movement = 900;
    srv.ctx.game.respawnDefeatedHero(heroA.id);
    expect(heroA.army.every((s) => s === null)).toBe(true);
    expect(heroA.inBattle).toBeNull();
    expect(heroA.movement).toBe(0);
    expect(heroA.mana).toBe(7);
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: town.x, y: town.y });
  });

  it('the retreat variant keeps the army; without towns the hero goes to a safe free tile', async () => {
    setArmy(srv.ctx, heroA.id, [['thrall', 9]]);
    placeHero(srv.ctx, heroA.id, town.x, town.y + 3);
    heroA.inBattle = 'b-fled';
    srv.ctx.game.respawnDefeatedHero(heroA.id, true);
    expect(heroA.army[0]).toEqual({ creature: 'thrall', count: 9 });
    expect(heroA.movement).toBe(0);
    expect(heroA.inBattle).toBeNull();

    town.owner = null;
    try {
      srv.ctx.game.respawnDefeatedHero(heroA.id);
      for (const o of Object.values(srv.ctx.world.objects)) {
        if (o.kind === 'monster') expect(Math.max(Math.abs(o.x - heroA.x), Math.abs(o.y - heroA.y))).toBeGreaterThan(3);
        expect(o.x === heroA.x && o.y === heroA.y).toBe(false);
      }
    } finally {
      town.owner = a.auth.playerId;
    }
    expect(heroesOf(srv.ctx, a.auth.playerId).length).toBe(1);
  });

  it('captureTown moves the capturing hero onto the gate and keeps the faction and available creatures', async () => {
    const neutral = Object.values(srv.ctx.world.objects).find((o): o is TownObj => o.kind === 'town' && o.owner === null && !o.startSite);
    if (!neutral) throw new Error('no neutral town');
    const faction = neutral.faction;
    const available = { ...neutral.available };
    neutral.builtToday = true;
    placeHero(srv.ctx, heroA.id, neutral.x, neutral.y + 1);
    srv.ctx.game.captureTown(neutral.id, a.auth.playerId, heroA.id);
    expect(neutral.owner).toBe(a.auth.playerId);
    expect(neutral.faction).toBe(faction);
    expect(neutral.available).toEqual(available);
    expect(neutral.builtToday).toBe(false);
    expect({ x: heroA.x, y: heroA.y }).toEqual({ x: neutral.x, y: neutral.y });
    await a.c.next('event', (m) => m.event.type === 'townCaptured');
    neutral.owner = null;
    // Unknown ids are ignored without throwing.
    srv.ctx.game.captureTown('o-none', a.auth.playerId, null);
    srv.ctx.game.respawnDefeatedHero('h-none');
    srv.ctx.game.removeObject('o-none');
  });
});
