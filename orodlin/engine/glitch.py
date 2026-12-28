"""Tries the shortcuts the code leaves open. Run on a scratch server (setup.sh start): it changes the players."""
from game import *


def town(p, place="Altara", **cols):
    p.set(miejsce=place, fight=0, hp=p.read("max_hp"), **cols)


def free_fights(p):
    """battle.php skips the energy check when the request already names an action, so energy goes below zero."""
    town(p, energy=0)
    before = p.read("exp", "level", "energy")
    for _ in range(3):
        page = p.post("battle.php?action=monster&fight1=1", write="Y", razy="20", action="nattack", monster="0")
        for _ in range(40):
            if p.read("fight") == 0:
                break
            page = p.post("battle.php?action=monster&fight1=1", action="nattack", monster="0")
        town(p)
    print("fights without energy: exp, level, energy", before, "->", p.read("exp", "level", "energy"))
    print("   ", message(page)[-300:])


def portal(p):
    """The reward page of the portal does not ask whether the Guardian is dead."""
    p.login()
    town(p, "Portal", energy=1)
    page = p.get("portal.php?action1=fight&step=sword")
    print("reward without a fight:", message(page)[-300:])
    print("   hero of the land:", sql("select setting,value from settings where setting in ('player','item')"), sql("select heroid,herorace,age from halloffame"))
    sql(f"update settings set value='' where setting in ('player','item'); delete from halloffame where heroid={p.id}; delete from updates where starter='Herold'")
    town(p)


def swapped_guardian(p):
    """The portal keeps a fight that is already going on in the session, so a weak opponent can stand in for the Guardian."""
    p.login()
    town(p, energy=100)
    p.post("battle.php?action=monster&fight1=1", write="Y", razy="1")
    p.set(fight=0, miejsce="Portal")
    page = p.get("portal.php?action1=fight")
    print("portal after an unfinished arena fight:", message(page)[-400:])
    for k in range(10):
        page = p.post("portal.php?action1=fight", action="nattack", monster="0")
        if p.read("fight") == 0:
            break
    print("   after", k + 1, "blows:", message(page)[-500:])
    town(p)


def rich_goblins(p):
    """A fight by turns that is left open stays in the session, and later quick fights are against that monster, whoever is met."""
    import validate
    validate.setup(p, 130, (1, 417, 70, 85, 5400, 5600), 700, 11000, 2000, spell=100, staff=100, town="beach")
    p.set(**p.full)
    p.login()
    met = 0
    while met != 51:                                                  # a Cyclops, level 230
        while p.read("fight"):
            p.get("explore.php?step=run")
        p.login()
        p.set(energy=100, hp=700)
        p.post("explore.php?action=beach", amount=40)
        met = int(p.read("fight"))
    p.get("explore.php?step=battle")
    p.get("explore.php?step=battle&type=N")
    paid = []
    while len(paid) < 12:
        p.set(energy=100, exp=0, level=130, ap=0, max_hp=700, hp=700, pm=11000)
        p.post("explore.php?action=beach", amount=40)
        met = int(p.read("fight"))
        if met:
            p.get("explore.php?step=battle&type=N")
            paid.append((int(sql(f"select level from monsters where id={met}")[0][0]), int(p.read("exp"))))
    print("after an open fight against a Cyclops: (level of the monster met, experience paid)", paid)
    town(p)


def whole_game():
    """Three new accounts look for 10 maps with all their energy, one gets them all, walks through the portal and
    takes the reward without a fight. Needs a fresh server; only page requests, time moves with the game's resets."""
    import argparse
    import random
    from play import Game
    g = Game(argparse.Namespace(verbose=False, file=os.path.join(os.path.dirname(os.path.abspath(__file__)), "../strategies/best.txt"), log=None, gift=0, hands=0, days=9, resume=False))
    hours, day, k = (0, 8, 10, 12, 14, 16, 18, 20, 21, 22, 23), 0, random.randrange(11)
    start = hours[k]
    while True:
        for i in range(3):
            g.maps(i, 1e6)
        found = [int(a.maps) for a in g.p]
        now = (24 * day + hours[k] - start) / 24
        print(f"{now:.2f} days after the start: maps {found}, clicks {[a.clicks for a in g.p]}", flush=True)
        if sum(found) >= 10:
            break
        k += 1
        if k == len(hours):
            k, day = 0, day + 1
        g.reset("main" if k == 0 else "small")
    for i in 1, 2:
        if g.p[i].maps:
            g.give(i, g.p[i].maps)
    hero = g.p[0]
    hero.sync()
    if hero.energy <= 0:                                              # the portal lets nobody in without energy
        print("waits for the next reset")
        k += 1
        if k == len(hours):
            k, day = 0, day + 1
        g.reset("main" if k == 0 else "small")
    hero.go("Altara")
    hero.do("travel.php?akcja=tak")
    print("the hero is in:", hero.miejsce, "level", hero.level)
    print(message(hero.request("portal.php?action1=fight&step=sword"))[-250:])
    print(f"hero of the land after {(24 * day + hours[k] - start) / 24:.2f} days:", sql("select setting,value from settings where setting in ('player','item')"), sql("select heroid,herorace,age from halloffame"))


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["whole_game"]:
        whole_game()
        sys.exit()
    todo = sys.argv[2:] or ["free_fights", "portal", "swapped_guardian", "rich_goblins"]
    who = Player(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
    if not who.read("klasa"):
        who.create("dwarf", "warrior")
    for name in todo:
        globals()[name](who)
