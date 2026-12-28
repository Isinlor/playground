// The turn fight of includes/turnfight.php + includes/battle.php (doattack), roll by roll.
#pragma once
#include "rules.hpp"

struct Piece { int level = 0; double power = 0, zr = 0; };             // body armour, shield, legs, helmet

struct Fighter {                                                      // one player as class/fighter.php sees him (rings and blessing included)
    int cls = MAGE, level = 1;
    std::array<double, NSTAT> st{};
    double atak = 0, dodge = 0, magic = 0, shoot = 0;
    int weaponLevel = 0; double weaponPower = 0, weaponSpeed = 0, poison = 0;
    int staff = 0;                                                    // level of the staff, 0 = none
    int bLevel = 0; double bObr = 0;                                  // active spells
    int oLevel = 0; double oObr = 0;
    std::array<Piece, 4> armour{};
    double maxHp = 15;

    double noArmour() const { double f = 1; for (auto& p : armour) f *= 1 - p.level / 100.; return f; }
    double staffBonus(Rng& r) const { if (!staff) return 0; int n = 6 - staff / 20; return 10. / n * level * r.in(1, n); }
    double spellDamage(Rng& r) const { return (st[INT] * bObr + staffBonus(r)) * noArmour(); }
    double meleeDamage() const {
        double d = st[STR] + weaponPower;
        if (cls == WARRIOR || cls == BARBARIAN) d += level;
        return cls == ARTISAN ? d * .75 : d;
    }
    double defence(Rng& r, bool spell) const {
        double d = st[END];
        if (spell && oObr) d = (d + st[WIS] * oObr + staffBonus(r)) * noArmour();
        for (auto& p : armour) d += p.power;
        if (cls == WARRIOR || cls == BARBARIAN) d += level;
        return cls == ARTISAN ? d * .75 : d;
    }
    double agiWorn() const { double a = st[AGI]; for (int i : {0, 2}) if (armour[i].level) a -= armour[i].zr > -1 ? a * armour[i].zr / 100 : armour[i].zr; return a; }
    double hitMod(bool spell) const { return agiWorn() + (weaponLevel ? atak : spell ? magic : 0) + (cls <= BARBARIAN ? level : 0); }
    double missMod() const { return (agiWorn() + speed() + (weaponLevel ? weaponSpeed : 0)) / 2 + (weaponLevel ? atak : 0) + dodge + (cls <= BARBARIAN ? level : 0); }
    double speed() const { return std::max(3., st[SPD]); }
    int missCost() const { double c = 0; for (int i = 0; i < 4; i++) c += i == 0 ? 2 * armour[i].level : armour[i].level / 4.; return std::max(1., c); }
};

inline int extraTurns(double a, double d) {                           // calculateTurnsBonus
    if (a < d) return 0;
    double q = a / d;
    return q <= 1.3 ? 1 : q <= 1.6 ? 2 : q <= 1.9 ? 3 : 4;
}

struct Foe {                                                          // class/monster.php rolls this once per fight
    int level, exp, gold; double hp, base, def, dmg, hit, miss, spd;
    Foe() {}
    static Monster pirate(int L, Rng& r) {                            // the cave's pirates copy the player's level
        int x = (10 + L) * 15; Monster m{131, L, 0, 0, 0, 0, 0, 5 * L, 5 * L, 10, 100, 2};
        m.str = r.in(x / 2, x); m.agi = r.in(x / 2, x); m.spd = r.in(x / 2, x); m.end = r.in(x / 2, x); m.hp = int(m.end * 1.5);
        return m;
    }
    Foe(const Monster& m, Rng& r) {
        auto k = [&] { return (r.in(0, 20) - 10) / 100. + 1; };
        level = m.level; hp = base = m.hp; exp = r.in(m.exp1, m.exp2); gold = r.in(m.gold1, m.gold2);
        def = m.end * k(); dmg = m.str * k(); double q = k(); hit = m.agi * q; miss = (m.agi + m.spd) * q / 2; spd = m.spd * k();
    }
};

struct Outcome { bool won = false; double hp = 0, mana = 0, gainMagic = 0, gainAtak = 0, gainDodge = 0, exp = 0, gold = 0; int actions = 0, rounds = 0; };
enum Style { CAST, NORMAL, HARD, BERSERK, QUICK };                           // cast, nattack, aattack, battack

inline double skillGain(int monsterLevel) { return .01 * (1 + monsterLevel / 5.) * (1 + monsterLevel / 150.); }

// n monsters of one kind; arena = turns and order come from the raw speed (battle.php) instead of the rolled one (explore.php).
inline Outcome turnFight(const Fighter& f, const Monster& m, int n, Style style, double hp, double mana, bool arena, Rng& r, int potions = 0, double potion = 0) {
    Foe foe[20];
    for (int i = 0; i < n; i++) foe[i] = Foe(m, r);
    double mspd = arena ? m.spd : foe[0].spd;
    const double spd = f.speed();
    const int points = 1 + extraTurns(spd, mspd), mpoints = 1 + extraTurns(mspd, spd);
    const bool first = spd >= mspd;                                   // equal speeds: usort order, practically never happens
    Outcome o;
    double exhaust = 0; int alive = n, target = 0;
    const bool spell = style == CAST;
    const double ap = f.st[END] * 1.5, hitMod = f.hitMod(spell) * (style == HARD ? 1.1 : 1), missMod = f.missMod();
    const double critStat = f.weaponLevel ? f.atak : f.bObr ? f.magic : 0, crit = std::min(50., std::cbrt(2 * critStat));
    const int misfire = f.bObr ? std::max(3., f.bLevel - f.magic) : 0;
    const int use = f.bLevel + f.staff;
    const double castCost = std::max(1., std::ceil(use - f.magic / 100)), hitCost = std::max(1., std::ceil(f.oLevel / 2. - f.magic / 50));
    const double melee = f.meleeDamage() * (style == HARD ? 1.15 : style == BERSERK ? 2 : 1);
    int mod = 0;                                                      // 1 after a hard blow, 2 after a berserk one: my next defence suffers

    auto mine = [&] {
        double left = points;
        while (left > 0 && alive && hp > 0) {
            Style s = style;
            if (s == BERSERK && left < 2) s = NORMAL;
            if (potions > 0 && hp < f.maxHp * .5) { left--; potions--; o.actions++; hp = std::min(f.maxHp, hp + potion); continue; }
            left -= s == BERSERK ? 2 : 1; o.actions++;
            Foe& e = foe[target];
            const bool magicNow = spell && mana > 0;
            const bool bare = !magicNow && !f.weaponLevel;
            double base = magicNow ? f.spellDamage(r) : bare ? 0 : s == BERSERK ? melee : style == BERSERK ? melee / 2 : melee, d = base;
            if (bare) d += r.in(int(f.st[STR] / 4), int(f.st[STR] / 2)) * (style == HARD ? 1.15 : s == BERSERK ? 2 : 1);
            d += r.in(1, 10 * f.level);
            bool done = false;
            if (!bare && r.in(1, 1000) / 10. < crit) {
                int k = r.in(1, 100);
                if (k < 60) d += 2 * critStat;
                else if (k < 90) d += 2 * critStat + base;
                else if (k < 100) d += e.def;
                else { e.hp = 0; done = true; (magicNow ? o.gainMagic : o.gainAtak) += skillGain(e.level); }
            }
            if (!done && magicNow && r.in(1, 100) < misfire) { mana -= use; o.mana += use; done = true; }
            if (!done) {
                d = std::max(0., d - e.def - r.in(1, 10 * e.level)) + (f.weaponLevel ? f.poison : 0);
                d = std::floor(std::max(1., std::min(d, e.hp)));
                double ch = std::clamp(100 * hitMod / (hitMod + e.miss), 5., 97.);
                if (r.in(1, 100) < ch) {
                    e.hp -= d;
                    if (magicNow) { if (d > 1) o.gainMagic += skillGain(e.level); }
                    else if (!bare && d > 1) o.gainAtak += skillGain(e.level);
                }
            }
            if (magicNow) { mana -= castCost; o.mana += castCost; }
            else exhaust += bare ? 1 : f.weaponLevel;
            mod = s == HARD ? 1 : s == BERSERK ? 2 : 0;
            if (e.hp <= 0) { alive--; target++; }
        }
    };
    auto theirs = [&] {
        for (int i = target; i < n && hp > 0; i++) {
            if (foe[i].hp <= 0) continue;
            double left = ap - exhaust;
            for (int k = 0; k < mpoints && hp > 0; k++) {
                double def = f.defence(r, mana > 0), miss = missMod;
                if (mod == 1) def *= .85, miss *= .9; else if (mod == 2) def = 0;
                double d = foe[i].dmg + r.in(1, 10 * foe[i].level), ch;
                if (left > 0) { d -= def + r.in(1, 10 * f.level); ch = std::clamp(100 * foe[i].hit / (foe[i].hit + miss), 5., 97.); } else ch = 97;
                if (r.in(1, 100) < ch) {
                    hp -= std::floor(std::max(1., d));
                    if (f.oObr && mana > 0) { mana -= hitCost; o.mana += hitCost; } else left--;
                } else { if (left > 0) o.gainDodge++; left -= f.missCost(); exhaust += f.missCost(); }
            }
            mod = 0;
        }
    };
    for (; o.rounds < 24 && hp > 0 && alive; o.rounds++) {
        if (first) { mine(); if (alive) theirs(); }
        else { theirs(); if (hp > 0) mine(); }
    }
    o.hp = std::max(0., hp); o.won = hp > 0 && !alive;
    if (o.won) for (int i = 0; i < n; i++) {
        double span = std::min(2., double(m.level) / f.level);
        o.exp += std::ceil(span * (n + 37) / 38. * foe[i].exp * (1 + m.level / 5.));
        o.gold += std::ceil(foe[i].gold * (1 + m.level / 5.));
    }
    return o;
}

// The quick fight (pvmfastfight + dofight) against n monsters of one kind that share one pool of health.
inline Outcome fastFight(const Fighter& f, const Monster& m, int n, double hp, double mana, Rng& r) {
    Foe e(m, r); Outcome o;
    double pool = double(m.hp) * n, eap = e.def * n, ap = f.st[END] * 1.5;
    const double spd = f.speed() + (f.weaponLevel ? f.weaponSpeed : 0);
    const bool meFirst = spd >= e.spd;
    const int repeat = std::min(5., std::floor(meFirst ? spd / e.spd : e.spd / spd));
    const double critStat = f.weaponLevel ? f.atak : f.bObr ? f.magic : 0, crit = std::min(50., std::cbrt(2 * critStat));
    const int misfire = f.bObr ? std::max(3., f.bLevel - f.magic) : 0, use = f.bLevel + f.staff;
    const double castCost = std::max(1., std::ceil(use - f.magic / 100)), hitCost = std::max(1., std::ceil(f.oLevel / 2. - f.magic / 50));
    bool magic = f.bObr && mana > 0 && !f.weaponLevel, shield = f.oObr && mana > 0;
    const double spellBase = magic ? f.spellDamage(r) : 0, melee = f.weaponLevel ? f.meleeDamage() : 0;
    double def = f.defence(r, shield); const double hitMod = f.hitMod(magic), missMod = f.missMod();
    int start = n;
    auto alive = [&] { return int(std::ceil(pool / m.hp)); };
    auto shrink = [&] { int k = alive(); if (k < start) { eap -= std::max(0., eap / start); start = k; } return std::max(1, k); };
    auto mine = [&] {
        o.actions++;
        double base = magic ? spellBase : melee, d = base; const bool bare = !magic && !f.weaponLevel;
        if (bare) d = r.in(int(f.st[STR] / 4), int(f.st[STR] / 2));
        d += r.in(1, 10 * f.level); bool done = false;
        auto gain = [&] { (magic ? o.gainMagic : f.weaponLevel ? o.gainAtak : o.exp) += bare ? 0 : skillGain(m.level); };
        if (!bare && r.in(1, 1000) / 10. < crit) {
            int k = r.in(1, 100);
            if (k < 60) d += 2 * critStat; else if (k < 90) d += 2 * critStat + base; else if (k < 100) d += e.def;
            else { pool -= m.hp; gain(); done = true; }
        }
        if (!done && magic && r.in(1, 100) < misfire) { mana -= use; o.mana += use; done = true; }
        if (!done) {
            if (eap > 0) d -= e.def + r.in(1, 10 * m.level);
            d = std::max(0., d) + (f.weaponLevel ? f.poison : 0);
            d = std::floor(std::max(1., std::min(d, double(m.hp))));
            double ch = eap > 0 ? std::clamp(100 * hitMod / (hitMod + e.miss), 5., 97.) : 97;
            if (r.in(1, 100) < ch) { pool -= d; if (d > 1) gain(); } else eap -= 1;
        }
        if (magic) { mana -= castCost; o.mana += castCost; if (mana <= 0) magic = false; }
        else ap -= bare ? 1 : f.weaponLevel;
    };
    auto theirs = [&] {
        double d = e.dmg + r.in(1, 10 * m.level), ch = 97;
        if (ap > 0) { d -= def + r.in(1, 10 * f.level); ch = std::clamp(100 * e.hit / (e.hit + missMod), 5., 97.); }
        if (r.in(1, 100) < ch) {
            hp -= std::floor(std::max(1., d));
            if (shield) { mana -= hitCost; o.mana += hitCost; if (mana <= 0) { shield = false; magic = false; def = f.defence(r, false); } } else ap -= 1;
        } else { if (ap > 0) o.gainDodge++; ap -= f.missCost(); }
        eap -= 1;
    };
    for (; o.rounds < 24 && hp > 0 && pool > 0; o.rounds++) {
        if (meFirst) {
            for (int i = 0; i < repeat && hp > 0 && pool > 0 && (magic || ap > 0); i++) mine();
            for (int i = 0, k = shrink(); i < k && hp > 0 && pool > 0 && eap > 0; i++) theirs();
        } else {
            for (int i = 0, k = shrink() * repeat; i < k && hp > 0 && pool > 0 && eap > 0; i++) theirs();
            if (hp > 0 && pool > 0 && (magic || ap > 0)) mine();
        }
    }
    o.hp = std::max(0., hp); o.won = hp > 0 && pool <= 0;
    if (o.won) {
        o.exp = std::ceil(n * (n + 37) / 38. * std::min(2., double(m.level) / f.level) * e.exp * (1 + m.level / 5.));
        o.gold = std::ceil(double(e.gold) * n * (1 + m.level / 5.));
    }
    return o;
}

// Exploring: what each place throws at the player. Two rolls per energy; the walk stops at an encounter.
struct Place { const char* name; double energy; std::vector<int> weak, strong; double strongShare; };
inline const std::vector<Place>& places() {
    static const std::vector<Place> P = {
        {"beach", 1.75, {2, 4, 66, 127}, {31, 41, 51}, .25},
        {"forest", 2.67, {2, 4, 8, 10, 15, 19, 22, 25}, {35, 40, 46, 55}, .20},
        {"mountains", 9.9, {65, 67, 69, 71, 73, 74, 75, 77, 82}, {88, 92, 99, 114}, .20},
        {"cave", 7.5, {131}, {}, 0}};
    return P;
}
