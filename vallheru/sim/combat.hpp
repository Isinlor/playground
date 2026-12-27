// Combat: line-by-line Monte Carlo ports of the PHP code and fast closed-form estimates.
#pragma once
#include "rules.hpp"

struct Fighter {
    int cls = MAGE, level = 1;
    double stat[NSTAT] = {3, 3, 3, 3, 3, 3};  // with gear and blessing applied
    double skill = 0.01;                      // magic (mage) or attack (melee)
    double miss = 0.01;                       // dodge skill
    double hp = 15, mana = 0;
    int spell = 0; double power = 0;          // equipped offensive spell: level, multiplier
    int guard = 0; double gpower = 0;         // equipped defensive spell: level, multiplier
    int staff = 0;                            // staff level, 0 = none
    double w1 = 0, w2 = 0; int w1lev = 0, w2lev = 0;  // weapon power and required level (w2: barbarian only)
    int block = 0;                            // shield block chance in percent
    double armor = 0;

    bool mage() const { return cls == MAGE; }
    int staffN() const { return staff ? 6 - staff / 20 : 0; }
    double manaCost() const { return std::max(1.0, std::ceil(spell / 2.5) - int(skill / 25)); }
    // damage absorbed by the defensive spell; k is the staff's roll, 1..staffN()
    double ward(double k) const { return guard ? stat[WIS] * gpower + (staff ? 10.0 / staffN() * level * k : 0) : 0; }
    double guardCost() const { return guard ? std::max(1.0, std::ceil(guard / 2.5) - int(skill / 25)) : 0; }
    double fizzle() const { return std::min(1.0, (5 - std::min(0.0, std::floor(skill - spell))) / 100); }
    // damage before the enemy's endurance, the level roll and the staff roll
    double base() const {
        if (mage()) return power * stat[INT];
        double d = stat[STR] + w1 + level;
        if (w2lev) d += stat[STR] + w2 + level;
        return d;
    }
    double dodge(double enemyAgi) const { return stat[AGI] - enemyAgi + miss + (mage() ? 0 : level); }
    double enemyDodge(double enemyAgi) const {
        double e = enemyAgi - stat[AGI] - skill - level;
        if (w2lev) e -= skill / 5;
        return std::max(1.0, e);
    }
    double critChance() const {  // percent; needs two rolls
        if (skill < 1) return mage() || w1lev ? 1 : 1;
        return skill > 5 ? 5 + std::ceil(skill / 100) : skill;
    }
};

struct FightResult { bool win = false, dead = false; double mana = 0; int hits = 0, dodges = 0, rounds = 0; double hp = 0; };

// ---------------------------------------------------------------- fast arena fight
// fightmonster(), playerattack(), monsterattack2() in includes/funkcje.php
inline FightResult arenaFight(const Fighter& p, const Monster& m, int r, Rng& rng) {
    FightResult out;
    double hp = p.hp, mana = p.mana;
    double ehp = m.hp * r, one = m.hp;
    double raw = p.base();
    if (p.mage() && p.staff) { int n = p.staffN(); raw += 10.0 / n * p.level * rng.roll(1, n); }
    double roll = rng.roll(1, p.level * 10);
    double dmg = raw - m.end + roll;
    if (dmg < 1) dmg = 0;
    if (dmg > one) dmg = one;
    double ward = p.ward(rng.roll(1, std::max(1, p.staffN())));
    double edmg = m.str - p.stat[CON] - p.armor - ward - (p.mage() ? 0 : p.level) + rng.roll(1, m.level * 10);
    if (edmg < 1) edmg = 1;
    int as = std::min(5.0, std::ceil(p.stat[SPD] / m.spd)), es = std::min(5.0, std::ceil(m.spd / p.stat[SPD]));
    double eunik = p.enemyDodge(m.agi), myunik = std::max(1.0, p.dodge(m.agi));
    double crit = p.critChance(), tired = 0, cond = p.stat[CON];
    double wear = p.mage() ? 0 : p.w1lev + p.w2lev;
    int round = 1;
    auto playerAttack = [&]() -> bool {
        if (tired > cond) return true;
        int s = rng.roll(1, 100);
        if (eunik >= s && s < 97) { tired += wear; return true; }
        double rz = rng.roll(1, 1000) / 10.0; int ir = rng.roll(1, 100);
        bool cancast = !p.mage() || mana > p.spell;
        if (crit >= rz && ir <= crit) {
            if (!cancast) return false;
            if (p.mage()) { mana -= p.manaCost(); }
            out.hits++; ehp -= one;
            return true;
        }
        if (!p.mage()) {
            ehp -= dmg; tired += wear;
            if (dmg > 0) out.hits++;
            return true;
        }
        if (!cancast) return true;
        double pech = std::min(0.0, std::floor(p.skill - p.spell)) + rng.roll(1, 100);
        if (pech > 5) {
            mana -= p.manaCost(); ehp -= dmg;
            if (dmg > 0) out.hits++;
            return true;
        }
        int b = rng.roll(1, 100);
        if (b <= 25) mana -= p.spell;
        else if (b <= 45) {}
        else if (b <= 50) mana = 0;
        else if (b <= 55) hp -= raw + roll;
        else if (b <= 85) { ehp -= std::floor(dmg * (b < 65 ? .75 : b < 75 ? .5 : .25)); mana -= p.spell; }
        else { double d = std::floor(dmg * (b < 90 ? .25 : b < 95 ? .5 : .75)); ehp -= d; hp -= d; mana -= p.spell; }
        return false;
    };
    auto monsterAttack = [&](double dodge) {
        int s = rng.roll(1, 100);
        bool miss = false;
        if (dodge >= s && tired <= cond && s < 97) { out.dodges++; tired += 1; miss = true; }
        s = rng.roll(1, 100);
        if (s <= p.block && !miss) { tired += 1; miss = true; }
        if (!miss) { hp -= edmg; if (p.guard && mana >= p.guard) mana -= p.guardCost(); }
    };
    while (hp > 0 && ehp > 0 && round < 25) {
        if (tired > cond) edmg = mana >= p.guard ? std::max(1.0, m.str - ward) : m.str;
        if (mana < p.guard) edmg = m.str;
        if (p.mage() && mana < p.spell) dmg = 0;
        bool first = as > es;
        if (first) for (int i = 0; i < as; i++) if (ehp > 0 && hp > 0 && !playerAttack()) break;
        double n = es, d = myunik;
        if (r > 1) {
            n = ehp / one * es;
            if (first && n < 1) n = 1;
            d = n < 6 ? std::ceil(myunik / n) : 1;
        }
        for (int i = 1; i <= n; i++) if (hp > 0 && ehp > 0) monsterAttack(d);
        if (!first) for (int i = 0; i < as; i++) if (ehp > 0 && hp > 0 && !playerAttack()) break;
        round++;
    }
    out.dead = hp <= 0;
    out.win = !out.dead && ehp <= 0;
    out.mana = p.mana - mana;
    out.rounds = round - 1;
    out.hp = std::max(0.0, hp);
    return out;
}

struct ArenaEstimate { double win = 0, dead = 0, casts = 0, hits = 0, dodges = 0, hpLoss = 0, taken = 0; };

inline double poissonBelow(double lambda, int n) {  // P(X < n)
    double t = std::exp(-lambda), s = 0;
    for (int k = 0; k < n; k++) { s += t; t *= lambda / (k + 1); }
    return std::min(1.0, s);
}

// Deterministic estimate of arenaFight(): exact in the number of successful hits, mean-field in
// the damage taken. `spread` damage quantiles are averaged.
inline ArenaEstimate arenaEstimate(const Fighter& p, const Monster& m, int r, int spread = 3) {
    ArenaEstimate out;
    double eunik = p.enemyDodge(m.agi);
    double hit = 1 - std::min(96.0, std::floor(eunik)) / 100;
    double fz = p.mage() ? p.fizzle() : 0;
    double h = hit * (1 - fz);
    if (h <= 0.02) return out;
    double cr = p.critChance() / 100; cr *= cr;
    double base = p.base() - m.end, top = 10.0 * p.level;
    int n = p.mage() ? p.staffN() : 0;
    if (base + top + (n ? 10.0 * p.level : 0) < 1) return out;
    int as = std::min(5.0, std::ceil(p.stat[SPD] / m.spd)), es = std::min(5.0, std::ceil(m.spd / p.stat[SPD]));
    bool first = as > es;
    double myunik = std::max(1.0, p.dodge(m.agi));
    double con = p.stat[CON];
    double wear = p.mage() ? 0 : p.w1lev + p.w2lev;
    int maxAtk = wear > 0 ? int(con / wear) + 1 : 1000;
    double e0 = m.str - con - p.armor - p.ward((p.staffN() + 1) / 2.0) - (p.mage() ? 0 : p.level);
    int hmax[4];
    for (int q = 0; q < 4; q++) hmax[q] = int(std::ceil(p.hp / std::max(1.0, e0 + (q + .5) / 4 * 10 * m.level)));
    double meanE = std::max(1.0, e0 + 5.0 * m.level);
    int nk = n > 2 ? 2 : std::max(1, n);  // staff roll: exact for 1-2 outcomes, two-point otherwise
    double wq = 1.0 / (nk * spread);
    double selfKill = fz * hit * 0.2;  // backfires that hurt the caster
    static thread_local double pr[130], lam[130];
    for (int k = 1; k <= nk; k++) for (int q = 0; q < spread; q++) {
        double D = base + (n > 2 ? 10.0 / n * p.level * ((n + 1) / 2.0 + (k == 1 ? -.5 : .5) * std::sqrt((n * n - 1) / 3.0)) : n ? 10.0 / n * p.level * k : 0) + (q + .5) / spread * top;
        D = D < 1 ? 0 : std::min(D, m.hp);
        // critical hits remove a whole monster; fold them into the hit chance
        double hh = h + (1 - h) * 0;
        double eff = D > 0 ? D : 0;
        eff = eff * (1 - cr) + m.hp * cr;
        // too weak to finish in 24 rounds: the fight is still fought, and usually lost
        int K = eff * 120 < r * m.hp ? 124 : std::max(1, int(std::ceil(r * m.hp / eff - 1e-9)));
        for (int j = 0; j <= K; j++) pr[j] = lam[j] = 0;
        pr[0] = 1;
        double won = 0, wonAlive = 0, atk = 0, casts = 0, taken = 0, dodged = 0;
        auto strike = [&](int cnt) {
            for (int a = 0; a < cnt; a++) {
                if (atk >= maxAtk) return;
                atk++;
                double act = 0;
                for (int j = K - 1; j >= 0; j--) if (pr[j] > 1e-9) {
                    act += pr[j];
                    double mv = pr[j] * hh;
                    if (j + 1 == K) {
                        won += mv;
                        double s = 0;
                        for (int z = 0; z < 4; z++) s += poissonBelow(lam[j], std::min(hmax[z], 40));
                        wonAlive += mv * s / 4;
                    } else {
                        double t = pr[j + 1] + mv;
                        lam[j + 1] = (lam[j + 1] * pr[j + 1] + lam[j] * mv) / t;
                        pr[j + 1] = t;
                    }
                    pr[j] -= mv;
                }
                casts += act * hit;
                if (act < 1e-3) return;
            }
        };
        auto suffer = [&]() {
            for (int j = 0; j < K; j++) if (pr[j] > 1e-9) {
                double alive = r - j * eff / m.hp;
                double cnt = es, d = myunik;
                if (r > 1) {
                    cnt = alive * es;
                    if (first && cnt < 1) cnt = 1;
                    d = cnt < 6 ? std::ceil(myunik / cnt) : 1;
                    cnt = std::floor(cnt + 1e-9);
                }
                double pd = std::min(96.0, std::floor(d)) / 100;
                if (dodged > con) pd = 0;
                double hitp = (1 - pd) * (1 - p.block / 100.0);
                lam[j] += cnt * (hitp < .999 ? (hmax[0] == 1 ? -std::log1p(-hitp) : hitp) : 7) + selfKill;
                taken += pr[j] * cnt * hitp;
                dodged += pr[j] * cnt * pd;
            }
        };
        for (int round = 1; round < 25; round++) {
            if (first) { strike(as); if (won > .999) break; suffer(); }
            else { suffer(); strike(as); if (won > .999) break; }
            if (atk >= maxAtk) break;
        }
        out.win += wq * wonAlive;
        double lost = won - wonAlive;  // killed before the last blow, or still fighting and dead by now
        for (int j = 0; j < K; j++) if (pr[j] > 1e-9) {
            double s = 0;
            for (int z = 0; z < 4; z++) s += poissonBelow(lam[j], std::min(hmax[z], 40));
            lost += pr[j] * (1 - s / 4);
        }
        out.dead += wq * std::max(0.0, lost);
        out.casts += wq * casts;
        out.hits += wq * casts * (1 - fz) * (wonAlive * .5 + .5);
        out.dodges += wq * dodged;
        out.taken += wq * taken;
        out.hpLoss += wq * std::min(p.hp, taken * meanE);
    }
    return out;
}

// ---------------------------------------------------------------- the Guardian
// portal.php + includes/turnfight.php. The Guardian: 5000 in every stat, 50000 hp, level 1.
struct GuardianResult { bool win = false; int casts = 0; int dodges = 0; };
inline GuardianResult guardianFight(const Fighter& p, Rng& rng) {
    GuardianResult out;
    double hp = p.hp, mana = p.mana, ghp = 50000, tired = 0, cond = p.stat[CON];
    int perRound = std::min(5.0, std::ceil(p.stat[SPD] / 5000)), attacks = std::min(5.0, std::ceil(5000 / p.stat[SPD]));
    double eunik = p.enemyDodge(5000), myunik = std::ceil(std::max(1.0, p.dodge(5000)));
    if (!p.mage()) myunik /= 2;  // the melee plan uses aggressive attacks
    double wear = p.mage() ? 0 : p.w1lev + p.w2lev;
    int round = 1, points = perRound;
    auto guardian = [&](double dodge, double def) {
        def += p.ward(rng.roll(1, std::max(1, p.staffN())));
        for (int i = 0; i < attacks && hp > 0; i++) {
            double d = 5000 - cond - def - (p.mage() ? 0 : p.level) + rng.roll(1, 10);
            if (d < 1) d = 1;
            if (tired > cond || mana < p.guard) d = 5000 + rng.roll(1, 10);
            int s = rng.roll(1, 100);
            bool miss = false;
            if (dodge >= s && tired < cond && s < 97) { out.dodges++; tired += 1; miss = true; }
            s = rng.roll(1, 100);
            if (s <= p.block && !miss) { tired += 1; miss = true; }
            if (!miss) { hp -= d; if (p.guard && mana >= p.guard) mana -= p.guardCost(); }
        }
    };
    if (attacks > points) { guardian(std::ceil(std::max(1.0, p.dodge(5000))), p.armor); round++; }  // he strikes when the fight is opened
    while (hp > 0 && round <= 24) {
        points--;
        out.casts++;
        double raw = p.base();
        if (p.mage()) {
            if (p.staff) { int n = p.staffN(); raw += 10.0 / n * p.level * rng.roll(1, n); }
        } else raw *= 1.5;
        double dmg = raw + rng.roll(1, p.level * 10) - 5000;
        if (dmg < 1) dmg = 0;
        int s = rng.roll(1, 100);
        double eu = p.mage() ? eunik : eunik * 0.9;
        bool missed = eu >= s && s < 97;
        if (p.mage()) {
            if (mana < p.spell) dmg = 0;
            if (!missed && mana > p.spell) {
                double pech = std::min(0.0, std::floor(p.skill - p.spell)) + rng.roll(1, 100);
                if (pech > 5) { mana -= p.manaCost(); ghp -= dmg; }
                else {
                    int b = rng.roll(1, 100);
                    if (b <= 25) mana -= p.spell;
                    else if (b <= 45) {}
                    else if (b <= 50) mana = 0;
                    else if (b <= 55) hp -= dmg;
                    else if (b <= 85) { ghp -= std::floor(dmg * (b < 65 ? .75 : b < 75 ? .5 : .25)); mana -= p.spell; }
                    else { double d = std::floor(dmg * (b < 90 ? .25 : b < 95 ? .5 : .75)); ghp -= d; hp -= d; mana -= p.spell; }
                }
            }
        } else if (tired <= cond) {
            if (!missed) ghp -= dmg;
            tired += wear;
        }
        if (hp <= 0) break;
        if (ghp <= 0) { out.win = true; break; }
        if (attacks > points) {
            guardian(myunik, p.mage() ? p.armor : p.armor * 1.5);
            round++;
            points = perRound;
        }
    }
    return out;
}
// Analytic win chance (mage or melee), a few hundred nanoseconds.
inline double guardianChance(const Fighter& p) {
    double hit = 1 - std::min(96.0, std::floor(p.enemyDodge(5000) * (p.mage() ? 1 : .9))) / 100;
    double fz = p.mage() ? p.fizzle() : 0;
    double raw = p.base() * (p.mage() ? 1 : 1.5) - 5000;
    double lo = raw + 1, hi = raw + 10.0 * p.level, mean, var;
    double staff = 0, svar = 0;
    if (p.mage() && p.staff) {
        int n = p.staffN();
        double unit = 10.0 / n * p.level;
        staff = unit * (n + 1) / 2; svar = unit * unit * (n * n - 1) / 12.0;
    }
    lo += staff; hi += staff;
    if (hi <= 0) return 0;
    if (lo >= 0) { mean = (lo + hi) / 2; var = (hi - lo) * (hi - lo) / 12 + svar; }
    else { double q = hi / (hi - lo); mean = q * hi / 2; var = q * hi * hi / 3 - mean * mean + svar; }
    double ph = hit * (1 - fz), partial = hit * fz * .3 * .49;
    double m1 = mean * (ph + partial);
    double m2 = (var + mean * mean) * (ph + hit * fz * .3 * .3);
    double v = m2 - m1 * m1;
    double fatal = hit * fz * .25;  // backfire or mana loss
    int a = std::min(5.0, std::ceil(5000 / p.stat[SPD])), per = std::min(5.0, std::ceil(p.stat[SPD] / 5000));
    double u0 = std::ceil(std::max(1.0, p.dodge(5000))), u = p.mage() ? u0 : u0 / 2;
    auto surv = [&](double d) { return 1 - (1 - std::min(96.0, std::floor(d)) / 100) * (1 - p.block / 100.0); };
    double q0 = surv(u0), q = surv(u);
    // hits the character survives; with a weak staff the ward is taken at its lowest roll
    double left = 5000 - p.stat[CON] - p.ward(1) - p.armor * (p.mage() ? 1 : 1.5) - (p.mage() ? 0 : p.level), dmg = 0;
    for (int r = 1; r <= 10; r++) dmg += std::max(1.0, left + r) / 10;
    int spare = int(std::ceil(p.hp / dmg)) - 1;
    double wear = p.mage() ? 0 : p.w1lev + p.w2lev;
    double P = 0, prev = 0, lucky = a > per ? std::pow(q0, a) : 1, blows = a > per ? a : 0;
    double tired = blows * (spare > 0 ? q0 : 1), taken = blows * (1 - q0);
    auto alive = [&] {  // P(at most `spare` hits), binomial; `lucky` = no hit at all
        if (spare >= blows) return 1.0;
        double t = lucky, sum = t;
        for (int k = 1; k <= spare; k++) { t *= (blows - k + 1) / k * (1 - q) / q; sum += t; }
        return std::min(1.0, sum);
    };
    int maxCasts = (a > per ? 23 : 24) * per;
    double A = alive();
    for (int n = 1; n <= maxCasts; n++) {
        if (tired > p.stat[CON]) break;
        if (p.mage() && p.mana - (n - 1) * p.manaCost() - (spare > 0 ? taken * p.guardCost() : 0) <= std::max(p.spell, p.guard)) break;
        double z = (n * m1 - 50000) / std::sqrt(n * v + 1);
        double c = 0.5 * std::erfc(-z / 1.4142135623730951);
        if (c > prev) { P += (c - prev) * A * std::pow(1 - fatal, n); prev = c; }
        tired += wear;
        if (n % per == 0) { lucky *= std::pow(q, a); blows += a; taken += a * (1 - q); tired += a * (spare > 0 ? q : 1); A = alive(); }
    }
    return P;
}
