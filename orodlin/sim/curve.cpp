// curve: the best stat split and hunting spot for a lone hunter at each level (an upper bound that guides the plan search).
#include "fight.hpp"
#include <cstdio>
#include <cstring>
#include <thread>
#include <mutex>

struct Rate { double exp = 0, gold = 0; int id = 0, n = 0; bool quick = false; int place = -1; std::string kills; };

static Outcome fight(const Fighter& f, const Monster& m, int n, Style s, double mana, bool arena, Rng& r) {
    return s == QUICK ? fastFight(f, m, n, f.maxHp, mana, r) : turnFight(f, m, n, s, f.maxHp, mana, arena, r);
}
// Experience per energy of the best arena pack and of each place to explore (running from what is not worth it).
static Rate best(const Fighter& f, double mana, int fights, uint64_t seed, bool full) {
    Rate b; const double rest = 50. * f.level;                         // mana per energy when resting
    auto styles = f.cls == MAGE ? std::vector<Style>{CAST, QUICK} : std::vector<Style>{NORMAL, BERSERK, QUICK};
    int F = full ? fights : 6;
    for (Style s : styles) for (auto& m : MONSTERS) {
        if (m.town == 2 || m.level < f.level * .7 || m.level > f.level * 4 + 10) continue;
        for (int n : {1, 3, 7, 13, 20}) {
            double cost = n * (1 + m.level / 5.), e = 0, g = 0, mn = 0; Rng r(seed + m.id * 31 + n);
            for (int i = 0; i < F; i++) { auto o = fight(f, m, n, s, mana, true, r); e += o.exp; g += o.gold; mn += o.mana; }
            double en = cost + std::max(0., mn / F / rest);
            if (e / F / en > b.exp) b = {e / F / en, g / F / en, m.id, n, s == QUICK};
            if (e == 0) break;
        }
    }
    for (size_t p = 0; p < places().size(); p++) {
        auto& P = places()[p]; struct K { int id; double w, e, g, c, p; }; std::vector<K> k;
        for (int g = 0; g < 2; g++) { auto& v = g ? P.strong : P.weak; for (int id : v) {
            double w = (g ? P.strongShare : 1 - P.strongShare) / v.size(); K best{id, w, 0, 0, 0, 0};
            if (id != 131 && monster(id).level < f.level * .3) continue;
            for (Style s : styles) { Rng r(seed + id); double e = 0, gg = 0, mn = 0, wins = 0;
                for (int i = 0; i < F * 2; i++) { auto o = fight(f, id == 131 ? Foe::pirate(f.level, r) : monster(id), 1, s, mana, false, r); e += o.exp; gg += o.gold; mn += o.mana; wins += o.won; }
                if (e / F / 2 > best.e) best = {id, w, e / F / 2, gg / F / 2, 1 + mn / F / 2 / rest, wins / F / 2}; }
            if (best.p > .5) k.push_back(best); } }
        std::sort(k.begin(), k.end(), [](auto& a, auto& b) { return a.e / a.c > b.e / b.c; });
        double E = 0, G = 0, C = P.energy; std::string t;
        for (auto& x : k) { if (E > 0 && x.e / x.c < E / C) break; E += x.w * x.e; G += x.w * x.g; C += x.w * x.c; t += " " + std::to_string(x.id == 131 ? f.level : monster(x.id).level) + "(" + std::to_string(int(x.p * 100)) + "%)"; }
        if (E / C > b.exp) { b = {E / C, G / C, 0, 1, false, int(p), t}; }
    }
    return b;
}

static Fighter build(int race, int cls, int L, const double* w, double ring, double magic, int gear) {
    Fighter f; f.cls = cls; f.level = L;
    double ap = 10, s = 0; for (int i = 1; i < L; i++) ap += apGain(i);
    for (int i = 0; i < NSTAT; i++) s += w[i];
    for (int i = 0; i < NSTAT; i++) f.st[i] = 3 + ap * w[i] / s * perAp(race, cls, i);
    f.maxHp = 15 + hpPerLevel(race, cls) * (L - 1);
    auto spell = [&](int cap) { Spell k = SPELLS[0]; for (auto& x : SPELLS) if (x.level <= L && x.level <= cap) k = x; return k; };
    if (cls == MAGE) {
        auto k = spell(gear); f.bLevel = f.oLevel = k.level; f.bObr = f.oObr = k.obr;
        for (auto& x : STAFFS) if (x.level <= L && x.level <= gear) f.staff = x.level;
    } else {
        f.weaponLevel = 1; f.weaponPower = 1; f.atak = magic;
        static const int LV[] = {1, 3, 5, 10, 15, 20, 25, 30, 40, 50, 60, 70, 80, 90, 100};
        int l = 1; for (int x : LV) if (x <= L && x <= gear) l = x;
        f.armour[0] = {l, 3. * l, l / 2.}; for (int i = 1; i < 4; i++) f.armour[i] = {l, double(l), i == 2 ? l / 5. : 0};
    }
    f.magic = magic; f.st[cls == MAGE ? INT : STR] += ring;
    return f;
}

int main(int argc, char** argv) {
    double ring = argc > 1 ? atof(argv[1]) : 0; int gear = argc > 2 ? atoi(argv[2]) : 100; double skill = argc > 3 ? atof(argv[3]) : 0;
    std::vector<int> Ls = {5, 10, 15, 20, 30, 40, 50, 60, 80, 100};
    struct Job { int race, cls, L; }; std::vector<Job> jobs;
    for (auto [r, c] : std::vector<std::pair<int, int>>{{GNOME, MAGE}, {HOBBIT, MAGE}, {DWARF, BARBARIAN}}) for (int L : Ls) jobs.push_back({r, c, L});
    std::vector<std::string> out(jobs.size()); std::mutex mu; size_t next = 0;
    auto work = [&] { for (;;) { size_t j; { std::lock_guard<std::mutex> l(mu); if (next >= jobs.size()) return; j = next++; }
        auto [race, cls, L] = jobs[j]; Rng r(j + 7); double bw[6] = {1, 1, .2, .6, 1, .6}; if (cls != MAGE) { double t[6] = {1.5, 1, .3, .8, .01, .01}; memcpy(bw, t, sizeof t); } else bw[STR] = .01;
        double bs = -1; double sk = skill * (L / 100.) * (L / 100.);
        for (int it = 0; it < 1200; it++) {
            double w[6]; double sig = it < 400 ? 1.2 : it < 800 ? .5 : .15;
            for (int i = 0; i < 6; i++) w[i] = bw[i] * std::exp(sig * (r.u() + r.u() + r.u() - 1.5) * 1.4);
            auto f = build(race, cls, L, w, ring, sk, gear);
            double mana = f.st[INT] + f.st[WIS]; auto b = best(f, mana, 0, it % 16, false);
            if (b.exp > bs * .98) { b = best(f, mana, 40, 99, true); if (b.exp > bs) { bs = b.exp; memcpy(bw, w, sizeof w); } }
        }
        auto f = build(race, cls, L, bw, ring, sk, gear); auto b = best(f, f.st[INT] + f.st[WIS], 400, 5, true);
        char t[600]; if (b.place >= 0) snprintf(t, sizeof t, "%-6s %-9s L%3d %7.0f exp/en %6.0f gold/en  %s%s", RACE[race], CLASS[cls], L, b.exp, b.gold, places()[b.place].name, b.kills.c_str());
        else snprintf(t, sizeof t, "%-6s %-9s L%3d %7.0f exp/en %6.0f gold/en  arena %2d x level %d%s", RACE[race], CLASS[cls], L, b.exp, b.gold, b.n, monster(b.id).level, b.quick ? " quick" : "");
        out[j] = t; out[j].resize(std::max<size_t>(out[j].size(), 100), ' '); for (int i = 0; i < 6; i++) { snprintf(t, sizeof t, " %.0f", f.st[i]); out[j] += t; } } };
    std::vector<std::thread> T; for (int i = 0; i < 4; i++) T.emplace_back(work); for (auto& t : T) t.join();
    for (auto& s : out) puts(s.c_str());
}
