#!/usr/bin/env python3
"""Fastest possible Guardian kill: one new character, plain HTTP form posts, no waiting.

battle.php only checks that the number of monsters in a turn fight ("razy") is not above 20.
With a negative number
  * the energy cost is negative, so opening the fight ADDS energy;
  * the fight contains no monsters, so the next action wins it. The number stays in the session
    until a fight ends, and the Guardian's fight reads the same session variable.

Usage: VALLHERU_SOCKET=/path/db.sock python3 glitch.py
SQL is used only to create the account (the INSERT of aktywacja.php, since a local server sends no
e-mail) and to print the character's state.
"""
import time

from game import Player, message, sql


class Speedrun:
    def __init__(self):
        name = f"run{int(time.time() * 1000)}"
        sql(f"insert into players (user,email,pass,refs,ip) values ('{name}','{name}@x.invalid',md5('test'),0,'127.0.0.1')")
        self.p = Player(int(sql(f"select id from players where user='{name}'")[0][0]))
        self.start, self.requests = time.time(), 0

    def get(self, path):
        self.requests += 1
        return self.p.get(path)

    def post(self, path, **data):
        self.requests += 1
        return self.p.post(path, **data)

    def log(self, what):
        energy, maps, level, hp, place = self.p.read("energy", "maps", "level", "hp", "miejsce")
        print(f"{time.time() - self.start:6.1f}s {self.requests:4d} requests | energy {energy:9.1f} maps {maps:3.0f} "
              f"level {level:.0f} hp {hp:.0f} {place:10s} | {what}")

    def run(self):
        self.log("new account")
        self.get("rasa.php?rasa=hobbit&step=wybierz")
        self.get("klasa.php?klasa=mag&step=wybierz")
        self.log("race and class chosen")

        self.post("battle.php?action=monster&fight1=2", razy=-20000, mid=2, write="Y")
        self.log("opened a fight against -20000 monsters")
        self.get("stats.php")                         # walking away from a fight kills the character...
        self.get("hospital.php?action=ressurect")     # ...and a level 1 revival costs 50 of the 1000 starting gold
        self.log("walked away, died, revived; the -20000 stays in the session")

        # A fifth of the 10s rolled in the labyrinth point to a quest and end the request. The quest
        # starts only if the player follows it, so just search again.
        searches = 0
        while self.p.read("maps")[0] < 20:
            if searches == 2000 or self.p.read("energy")[0] < 3:
                raise RuntimeError("labyrinth: no maps; the pool is refilled at the next small reset")
            self.post("grid.php?action=explore", amount=1000)
            searches += 1
        self.log(f"labyrinth searched {searches} times")

        self.get("travel.php?akcja=tak")
        self.log("portal opened")
        self.get("portal.php?action1=fight")
        page = self.post("portal.php?action1=fight", action="nattack", monster=1)
        self.log("Guardian attacked")
        self.get("portal.php?action1=fight&step=portal")
        self.log("back home with the treasure")
        return page


if __name__ == "__main__":
    page = message(Speedrun().run())
    start = page.find("przeciwko")
    print("\nThe Guardian's page:", page[max(0, start - 100):start + 900])
