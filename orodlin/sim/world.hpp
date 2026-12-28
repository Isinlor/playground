// A whole game of Orodlin for three players, reset by reset and fight by fight.
//   0 = the mage who faces the Guardian, 1 and 2 = helpers.  Gold is shared (bank transfers are free).
#pragma once
#include "fight.hpp"
#include <cstdarg>
#include <functional>
#include <map>
#include <sstream>

struct Param { const char* name; double lo, hi, def; const char* help; };
inline const std::vector<Param>& params() {
    static const std::vector<Param> P = [] {
        std::vector<Param> p;
        static const char* names[] = {"int1", "int30", "int60", "int90", "int120", "agi1", "agi30", "agi60", "agi90", "agi120",
                                      "spd1", "spd30", "spd60", "spd90", "spd120", "end1", "end30", "end60", "end90", "end120"};
        static const double d[] = {1, 1, 1, .7, .2, .3, .3, .3, .2, .05, .1, .1, .2, .2, .05, .2, .1, .05, .03, .02};
        for (int i = 0; i < 20; i++) p.push_back({names[i], 0, i < 5 ? 2.5 : 1.2, d[i], "ability points of the mage per point of wisdom, by level"});
        for (Param q : std::vector<Param>{
                 {"cap", 10, 100, 45, "level at which helper 1 stops levelling and feeds the mage"},
                 {"cap2", 10, 100, 45, "the same for helper 2"},
                 {"carry", 0, 77, 3, "a helper lets an equal win when it has this many resets of energy more"},
                 {"spare", 0, 1, .7, "how readily the helpers kill the mage (deaths cost ability points)"},
                 {"hunt", .2, 4, 1, "the mage hunts instead of waiting for a victim when hunting pays this share of a duel"},
                 {"bet", .001, .06, .026, "casino: stake as a share of the bank"},
                 {"modest", 0, 3, 0, "the mage only attacks helpers at least this many levels ahead, so that they are never level and turn on it"},
                 {"lead", 0, 25, 0, "levels the mage may be ahead before the helpers climb after them"},
                 {"wait", 1, 12, 2, "levels the helpers may be ahead of the mage, who has to beat them"},
                 {"loss", 0, 1.5, .3, "largest loss of experience by the victim, as a share of what the winner gets"},
                 {"potShare", .02, .5, .15, "casino: largest stake as a share of the house's money"},
                 {"spendPoor", .005, 1, .1, "share of the bank spent on revivals per reset below 200,000 gold"},
                 {"spendRich", .005, 1, .2, "the same above"},
                 {"reserve", 5, 400, 40, "smallest stakes the bank must always keep for the casino"},
                 {"landfill", 0, 8, 1, "last day of working at the landfill"},
                 {"hold", 4, 7, 5, "the gambler stays at level 1 until the bank holds 10^x gold"},
                 {"buy", .02, 1, .3, "share of the bank a new pair of spells may cost"},
                 {"house", 0, 1, .2, "share of the bank a house extension may cost"},
                 {"house2", 0, 1, .5, "size of helper 2's own house compared with the shared one"},
                 {"toil", 15, 200, 60, "level of the mage at which helper 1 goes mining for the house and the rings"},
                 {"toil2", 15, 200, 60, "level of the mage at which helper 2 starts to cut wood and make rings"},
                 {"jewels", 0, 450, 160, "skill at which helper 2 makes the rings for the mage; below 20 there are none"},
                 {"mapsLevel", 20, 130, 80, "level of the mage at which the helpers look for maps"},
                 {"short", 0, 400, 60, "defence the mage may lack against the Guardian"},
                 {"strike", -1, .98, .5, "spell damage the mage may lack, as a share of the random 10 * level"},
                 {"hagi", 0, 3, .5, "agility points of a helper per point of strength"},
                 {"hspd", 0, 1, 0, "speed points of a helper per point of strength"},
                 {"hend", 0, 1, .15, "endurance points of a helper per point of strength"}}) p.push_back(q);
        return p;
    }();
    return P;
}
inline int paramIndex(const std::string& n) { for (size_t i = 0; i < params().size(); i++) if (n == params()[i].name) return int(i); return -1; }

struct Strategy {
    int race[3] = {HOBBIT, HUMAN, GNOME}, cls[3] = {MAGE, ARTISAN, ARTISAN};
    std::vector<double> x;
    Strategy() { for (auto& p : params()) x.push_back(p.def); }
    double operator[](const char* n) const { return x[paramIndex(n)]; }
};

// A click takes a second: a day has room for 20,000 hands of blackjack (4.3 clicks each); playing ends when the bank is full.
struct Options { int maxDays = 200, hands = 20000, firstDay = 1, firstReset = 0; double clickSeconds = 1, rich = 3e8; bool house = true, duels = true, log = false; };

struct Person {
    int race = 0, cls = 0, level = 1, age = 1, maps = 0;
    double exp = 0, energy = 50, maxE = 7, ap = 10, hp = 15, maxHp = 15, mana = 6, atak = 0, dodge = 0, magic = 0;
    std::array<double, NSTAT> st{3, 3, 3, 3, 3, 3};
    double mining = .01, logging = .01, jewels = .01;                 // skills of the artisans
};
struct Result {
    double days = 0, fightClicks = 0; int level = 0; bool won = false; std::string log;
    std::map<std::string, double> exp, energy; double gambled = 0, bank = 0; int deaths = 0, paid = 0, hands = 0;
};

// What one casino hand does to the bank and to the house, in stakes; measured by casino.cpp for the best play.
struct HandOdds { double p, win, pot; };
inline const std::vector<HandOdds>& handOdds() {
    static const std::vector<HandOdds> H = {
#include "hands.inc"
    };
    return H;
}

#define SET(name) ([&] { static const int k = paramIndex(name); return S.x[k]; }())
class World {
public:
    World(const Strategy& s, const Options& o, uint64_t seed) : S(s), opt(o), r(seed) {
        for (int i = 0; i < 3; i++) { auto& p = P[i]; p.race = s.race[i]; p.cls = s.cls[i]; if (p.cls == ARTISAN) p.maxE = 10; }
        caps[1] = SET("cap"); caps[2] = SET("cap2"); bet = SET("bet"); huntShare = SET("hunt"); hagi = SET("hagi"); hend = SET("hend"); hspd = SET("hspd"); mapsLevel = SET("mapsLevel");
        for (int i = 0; i < 3; i++) spendPoints(i);
    }
    Result run() {
        static const int H[] = {0, 8, 10, 12, 14, 16, 18, 20, 21, 22, 23};
        if (live) send("state");
        for (day = opt.firstDay; day <= opt.maxDays; day++) for (int k = day == opt.firstDay ? opt.firstReset : 0; k < 11; k++) {
            hour = H[k];
            if (day > opt.firstDay || k > opt.firstReset) reset(k == 0);
            shop(); const bool won = act(); if (!won) casino((k < 10 ? H[k + 1] : 24) - hour);
            if (opt.log && k == 10) logDay();
            if (live && k == 10) { std::fputs(out.str().c_str(), stderr); out.str(""); }
            if (won) { res.won = true; res.level = P[0].level; res.bank = bank; return res; }
        }
        res.days = opt.maxDays + (150 - std::min(150, P[0].level)) * .5; res.level = P[0].level; res.bank = bank; return res;
    }

    // For validate.py: many duels or fights between fresh opponents. Prints chances of either side and the health left.
    void tryDuel(const Person& a, const Person& v, int bow, bool victimFights, int spells, int n) {
        P[0] = a; P[1] = v; bLevel = spells; if (v.cls == MAGE) std::swap(P[0], P[1]);
        const int i = v.cls == MAGE ? 1 : 0; double win = 0, lose = 0, hp = 0, mana = 0;
        for (int k = 0; k < n; k++) { Duelist A = duelist(i, !victimFights, bow), D = duelist(1 - i, victimFights, 1); clash(A, D); win += A.hp > 0 && D.hp <= 0; lose += D.hp > 0 && A.hp <= 0; hp += std::max(0., A.hp) + std::max(0., D.hp); mana += (a.cls == MAGE ? P[i].mana - A.mana : P[1 - i].mana - D.mana); }
        printf("%.4f %.4f %.2f %.2f\n", win / n, lose / n, hp / n, mana / n);
    }
    void trySeries(const Person& a, const Person& v, int bow, int duels, int n) {      // both in full health every time, but what they learn stays
        double shoot = 0, dodge = 0, dodgeV = 0, draws = 0;
        for (int k = 0; k < n; k++) {
            P[1] = a; P[2] = v;
            for (int q = 0; q < duels; q++) { P[1].hp = a.hp; P[2].hp = v.hp; Duelist A = duelist(1, true, bow), D = duelist(2, false, 1); clash(A, D); draws += A.hp > 0 && D.hp > 0; close(1, A, 2); close(2, D, 1); }
            shoot += P[1].atak; dodge += P[1].dodge; dodgeV += P[2].dodge;
        }
        printf("%.3f %.3f %.3f %.4f\n", shoot / n, dodge / n, dodgeV / n, draws / n / duels);
    }
    void tryHunt(const Person& a, int spells, int st, int id, int n) {
        P[0] = a; bLevel = spells; for (auto& k : SPELLS) if (k.level == spells) obr = k.obr;
        double win = 0, die = 0, hp = 0, mana = 0, exp = 0, magic = 0, gold = 0;
        for (int k = 0; k < n; k++) { auto f = mage(st); auto o = fastFight(f, id == 131 ? Foe::pirate(a.level, r) : monster(id), 1, a.hp, a.mana, r); win += o.won; die += o.hp <= 0; hp += o.hp; mana += o.mana; exp += o.won ? o.exp : 0; gold += o.won ? o.gold : 0; magic += o.gainMagic; }
        printf("%.4f %.4f %.2f %.2f %.2f %.3f %.2f\n", win / n, die / n, hp / n, mana / n, exp / n, magic / n, gold / n);
    }

    // A real game: the decisions stay here, every action goes to play.py as a line of text, and the answer is what the
    // server's database says afterwards.
    std::function<std::string(const std::string&)> live;

private:
    double left[3][NSTAT] = {};                                       // fractions of ability points: the server takes whole ones
    std::string send(const char* f, ...) {
        char t[600]; va_list a; va_start(a, f); vsnprintf(t, sizeof t, f, a); va_end(a);
        std::istringstream in(live(t)); const int L = P[0].level;
        for (auto& p : P) { in >> p.level >> p.exp >> p.ap >> p.energy >> p.maxE >> p.hp >> p.maxHp >> p.mana >> p.age; for (auto& v : p.st) in >> v; in >> p.magic >> p.atak >> p.dodge >> p.maps; }
        in >> bank >> pot >> bLevel >> staff; for (int h : {0, 1}) in >> build[h] >> points[h] >> bedroom[h]; in >> mithril >> pine >> adam >> crystal >> meteor >> blanks; for (int h : {1, 2}) in >> P[h].mining >> P[h].logging; in >> P[2].jewels; int n = 0; in >> n; rings.resize(n); for (auto& v : rings) in >> v; in >> res.hands >> res.deaths >> res.paid;
        std::string rest; in >> rest; if (rest.empty()) { std::fprintf(stderr, "bad answer to %s\n", t); std::exit(1); }
        for (auto& k : SPELLS) if (k.level == bLevel) obr = k.obr;
        if (P[0].level != L) stale = true;
        for (int i = 0; i < 3; i++) if (P[i].ap >= 1) spendPoints(i);
        return rest;
    }
    const Strategy& S; Options opt; Rng r; Person P[3]; Result res; std::ostringstream out;
    double bank = 30000, pot = 10000, budget = 0, now() { return day - 1 + hour / 24.; }
    int day = 1, hour = 0, bLevel = 0, staff = 0; bool released = false; double obr = 0;
    double caps[3], bet, huntShare, hagi, hend, hspd, mapsLevel;
    int build[2] = {0, 0}, points[2] = {10, 10}; bool bedroom[2] = {false, false}; double mithril = 10150, pine = 20000, adam = 2000, crystal = 2000, meteor = 500, blanks = 0;
    std::vector<double> rings; bool ringsDone = false; double ring() const { double s = 0; for (size_t k = 0; k < 2 && k < rings.size(); k++) s += std::floor(rings[k]); return s; }

    // ---- levels
    void gain(int i, double e, const char* why, double en) {
        auto& p = P[i]; p.exp += e; if (i == 0) { res.exp[why] += e; res.energy[why] += en; }
        for (double n; p.exp >= (n = expNeeded(p.level));) {
            p.exp -= n; p.ap += apGain(p.level) * (p.cls == ARTISAN ? .5 : 1); p.level++;
            p.maxHp += hpPerLevel(p.race, p.cls); p.maxE += p.cls == ARTISAN ? .5 : .4; spendPoints(i);
        }
    }
    // Against the Guardian with the best spells and staff: defence = endurance + 2 * wisdom + 10 * level, damage = 2 * intelligence +
    // 10 * level + rand(10 * level), minus his 25,000; a blessing adds 6 * level to the wisdom.
    double wisWanted() const { return (25000 - SET("short") - P[0].st[END]) / 2 - 11 * P[0].level; }
    double intWanted() const { return (25005 - (1 + SET("strike")) * 10 * P[0].level) / 2; }
    void spendPoints(int i) {
        auto& p = P[i]; double w[NSTAT] = {0, 0, 0, 0, 0, 0};
        if (i == 0) {
            double q = std::clamp((p.level - (p.level < 30 ? 1 : 0)) / 30., 0., 4.); int k = std::min(3, int(q)); q -= k;
            auto at = [&](int g) { return S.x[g * 5 + k] * (1 - q) + S.x[g * 5 + k + 1] * q; };
            w[WIS] = 1; w[INT] = at(0); w[AGI] = at(1); w[SPD] = at(2); w[END] = at(3);
            const bool wise = p.st[WIS] >= wisWanted(), clever = p.st[INT] + ring() >= intWanted();
            if (wise || clever) { for (auto& v : w) v = 0; w[!wise ? WIS : !clever ? INT : p.st[END] < 30 ? END : AGI] = 1; }
        } else { w[STR] = 1; w[AGI] = hagi; w[END] = hend; w[SPD] = hspd; }
        double s = 0; for (double v : w) s += v;
        if (live) {
            int n = int(p.ap), give[NSTAT] = {}; for (int k = 0; k < NSTAT; k++) left[i][k] += n * w[k] / s;
            for (; n > 0; n--) { int b = 0; for (int k = 0; k < NSTAT; k++) if (left[i][k] - give[k] > left[i][b] - give[b]) b = k; give[b]++; }
            for (int k = 0; k < NSTAT; k++) left[i][k] -= give[k];
            send("ap %d %d %d %d %d %d %d", i, give[STR], give[AGI], give[SPD], give[END], give[INT], give[WIS]); return;
        }
        for (int k = 0; k < NSTAT; k++) p.st[k] += p.ap * w[k] / s * perAp(p.race, p.cls, k);
        p.ap = 0;
    }
    void die(int i) {                                                 // loststat: a random attribute above 1
        auto& p = P[i]; p.hp = 0; res.deaths++;
        for (int t = 0; t < 40; t++) {                                // speed below 3 counts as 3, so it takes a share of the losses for nothing
            const int k = r.in(0, 5); double& v = p.st[k];
            if (k == SPD) { v = std::max(0., v - p.level * .01); break; }
            if (v > 1) { v = std::max(1., v - p.level * .01); break; }
        }
    }
    bool revive(int i) {
        auto& p = P[i]; if (p.hp > 0) return true;
        double c = 75 * p.level; if (c > budget || c > bank) return false;
        if (live) { budget -= c; send("revive %d", i); return true; }
        bank -= c; budget -= c; p.exp *= .98; p.hp = p.maxHp; res.paid++; return true;
    }

    // ---- resets, casino, shopping
    void heal(int i) {
        auto& p = P[i]; double c = 3 * (p.maxHp - p.hp); if (c >= bank) return;
        if (live) send("heal %d", i); else bank -= c, p.hp = p.maxHp;
    }
    void reset(bool main) {
        if (live) { send("reset %s", main ? "main" : "small"); if (main) for (int i = 0; i < 3; i++) if (bedroom[i == 2] && bank > 4000 && (P[i].hp > 0)) send("sleep %d", i); return; }
        for (auto& p : P) { p.energy = std::min(77 * p.maxE, p.energy + p.maxE); p.hp = p.maxHp; p.mana = p.st[INT] + p.st[WIS]; if (main) p.age++; }
        pot += (main ? day - 1 : day) * 1000.; points[0] += 2; points[1] += 2;
        if (main) for (int i = 0; i < 3; i++) if (bedroom[i == 2]) {  // residents go home once a day and rest: by teleport, or by caravan while poor
            const bool rich = bank > 2e5; double e = std::max(1., r.in(0, 1) * P[i].maxE / 25 + build[i == 2]) - (rich ? 0 : 2); if (e > 0 && bank > 4000) { P[i].energy += e; bank -= rich ? 10000 : 2000; }
        }
    }
    void casino(int hours) {
        auto& H = handOdds(); const double least = P[2].level * 1000, share = SET("potShare");
        if (live) { if (int n = opt.hands * hours / 24; n > 0 && bank < opt.rich) send("casino %d %g %g %g %g", n, least, bet, share, opt.rich); }
        else for (int n = opt.hands * hours / 24; n > 0 && bank < opt.rich; n--) {
            double b = std::floor(std::max(least, std::min({bet * bank, pot * share, 1e8}))); if (b > bank / 3 || b > pot) break;
            double u = r.u(); size_t k = 0; while (k + 1 < H.size() && u >= H[k].p) u -= H[k++].p;
            res.hands++; bank += H[k].win * b; pot = std::min(2e9, std::max(0., pot + H[k].pot * b)); res.gambled += H[k].win * b;
        }
        if (!released && (bank > std::pow(10, SET("hold")) || opt.hands == 0)) released = true;
    }
    void shop() {
        const double free = std::max(0., bank - (opt.hands ? SET("reserve") * 1000 * P[2].level : 0)), before = bank;
        budget = free * (bank < 2e5 ? SET("spendPoor") : SET("spendRich"));
        const int L = P[0].level; const double top = bLevel ? free * SET("buy") : bank;
        for (auto it = SPELLS.rbegin(); it != SPELLS.rend(); ++it)
            if (it->level <= L && it->level > bLevel) { if (2 * it->price <= top) { if (live) { send("spells %d", it->level); stale = true; break; } bank -= 2 * it->price; bLevel = it->level; obr = it->obr; stale = true; } break; }
        for (auto it = STAFFS.rbegin(); it != STAFFS.rend(); ++it)
            if (it->level <= L && it->level > staff) { if (it->price <= top * .7) { if (live) { send("staff %d", it->level); stale = true; break; } bank -= it->price; staff = it->level; stale = true; } break; }
        // Building needs 10 mithril and 20 pine for every storey below; the store has 10,000 and 20,000 and gets no more.
        if (opt.house) for (int h = 0; h < 2; h++) {
            const double top = std::max(0., free - (before - bank)) * SET("house"); int &b = build[h], &p = points[h]; if (h && b + 1 > SET("house2") * build[0]) continue;
            if (live) {                                               // play.py buys the wood and the mithril
                const char* what = !b ? p >= 50 && top > 13000 ? "new" : 0 : !bedroom[h] ? p >= 50 && top > 28000 ? "bedroom" : 0 : "";
                if (what && *what) send("house %d %s", h, what);
                else if (what) { int n = 0; double c = 0, m = 0, q = 0; while (p >= 20 * (n + 1) && c + (b + n) * 15680. < top && mithril >= m + 20 * (b + n) && pine >= q + 20 * (b + n)) c += (b + n) * 15680., m += 20 * (b + n), q += 20 * (b + n), n++; if (n) send("house %d add %d", h, n); }
                continue;
            }
            if (!b) { if (p >= 50 && top > 13000) bank -= 13000, p -= 50, b = 1, mithril -= 70, pine -= 200; }
            else if (!bedroom[h]) { if (p >= 50 && top > 28000) bank -= 28000, p -= 50, bedroom[h] = true, mithril -= 50, pine -= 100; }
            else for (double c = 0; p >= 20 && (c += b * 15680.) < top && mithril >= 20 * b && pine >= 20 * b;) bank -= b * 15680., mithril -= 20 * b, pine -= 20 * b, p -= 20, b++;
        }
    }

    // ---- duels (pvpfight, dofight, doattack). The one who shall lose stands there bare handed. Helpers shoot: a bow
    // costs its level in action points per arrow, but its level is also added to the speed, for up to five arrows a round.
    static double dodging(double n) { double g = 0; for (int i = 1, j = 0; i + j <= n; g += .01) if (j < i) j += i; else i += j; return g; }   // 1, 2, 3, 5, 8, 13... dodges in a fight
    struct Duelist { int kind = 0, level = 0, hits = 0, lessons = 0, dodges = 0, misfire = 0; bool shield = false; double dmg = 0, lo = 0, hi = 0, hit = 0, miss = 0, def = 0, ap = 0, hp = 0, speed = 0, cost = 1, castMana = 0, mana = 0; };
    enum { BARE, BOW, SPELL };
    static constexpr int BOWS[] = {1, 3, 5, 10, 15, 20, 25, 30};
    static constexpr int ARROWS[] = {1, 3, 5, 10, 15, 20, 25, 30, 40, 50, 60};
    static int arrows(int level) { int a = 1; for (int l : ARROWS) if (l <= level) a = l; return a; }
    static double arrowPrice(int level) { double c = 3.75; for (int l : ARROWS) { if (l >= level) break; c *= l == 1 ? 4 : 2; } return c; }
    Duelist duelist(int i, bool fights, int bow) {
        auto& p = P[i]; Duelist d; d.level = p.level; d.hp = p.hp; d.ap = p.st[END] * 1.5; d.speed = std::max(3., p.st[SPD]); d.mana = p.mana;
        d.def = p.st[END] * (p.cls == ARTISAN ? .75 : 1); d.hit = p.st[AGI]; d.miss = (p.st[AGI] + d.speed) / 2 + p.dodge;
        if (!fights || (p.cls == MAGE && !bLevel)) { d.lo = p.st[STR] / 4, d.hi = p.st[STR] / 2; return d; }
        if (p.cls == MAGE) {                                          // the first spells are good enough for this
            d.kind = SPELL; d.dmg = p.st[INT] + ring() + (staff ? 10. / (6 - staff / 20) * p.level * r.in(1, 6 - staff / 20) : 0); d.def += p.st[WIS]; d.hit += p.magic; d.cost = 0;
            d.castMana = spellMana(); d.shield = true; d.misfire = 3;
        } else { d.kind = BOW; d.dmg = arrows(p.level) * (p.cls == ARTISAN ? .75 : 1); d.lo = p.st[AGI] / 2; d.hi = p.st[STR] * 2; d.hit += p.atak; d.speed += bow; d.cost = bow; }
        return d;
    }
    void strike(Duelist& a, Duelist& d) {
        double g = a.dmg + r.in(1, 10 * a.level), ch = 97; if (a.kind != SPELL) g += std::min(a.lo, a.hi) + r.u() * std::fabs(a.hi - a.lo);
        if (a.kind == SPELL && r.in(1, 100) < a.misfire) { a.mana -= a.castMana; return; }
        if (d.ap > 0) { g -= d.def + r.in(1, 10 * d.level); ch = std::clamp(100 * a.hit / (a.hit + d.miss), 5., 97.); }
        if (r.in(1, 100) < ch) { d.hp -= std::floor(std::max(1., g)); a.hits++; a.lessons += g >= 2; if (!d.shield) d.ap -= a.cost; } else { if (d.ap > 0) d.dodges++; d.ap -= 1; }
        a.ap -= a.cost; if (a.kind == SPELL && (a.mana -= a.castMana) <= 0) a.kind = BARE, a.lo = a.hi = 1, a.dmg = 0, a.cost = 1;
    }
    void clash(Duelist& A, Duelist& D) {
        Duelist *f = &A, *s = &D; if (D.speed > A.speed) std::swap(f, s);
        const int rep = std::min(5, int(f->speed / s->speed));
        for (int k = 0; k < 24 && f->hp > 0 && s->hp > 0; k++) { for (int q = 0; q < rep && f->ap > 0 && f->hp > 0 && s->hp > 0; q++) strike(*f, *s); if (f->hp > 0 && s->hp > 0 && s->ap > 0) strike(*s, *f); }
    }
    struct Odds { int la = 0, lv = 0, bow = 1; double win = 0, lose = 0; } odds_[3][3][2];
    const Odds& odds(int a, int v, bool victimFights) {               // tried out once per pair of levels, both in full health; picks the bow
        auto& o = odds_[a][v][victimFights]; if (o.la == P[a].level && o.lv == P[v].level) return o;
        o = {P[a].level, P[v].level, 1, 0, 0};
        for (int bow : BOWS) {
            if (bow > P[a].level) break;
            double win = 0, lose = 0; int N = 16;
            for (int k = 0; k < N; k++) {
                Duelist A = duelist(a, !victimFights, bow), D = duelist(v, victimFights, 1); A.hp = P[a].maxHp; D.hp = P[v].maxHp; A.mana = std::max(A.mana, P[a].st[INT] + P[a].st[WIS]); D.mana = std::max(D.mana, P[v].st[INT] + P[v].st[WIS]);
                clash(A, D); win += D.hp <= 0 && A.hp > 0; lose += A.hp <= 0 && D.hp > 0;
                if (k == 15 && win < 4 && P[a].level < 10) N = 200;       // a small chance matters when there is no other way up
            }
            if (bow == 1 || win / N > o.win) o.win = win / N, o.lose = lose / N, o.bow = bow;
            if (victimFights || P[a].cls == MAGE) break;
        }
        return o;
    }
    void rest() {                                                     // 0.1 energy for 5 * level mana
        auto& p = P[0]; if (live) { send("rest"); return; }
        const double full = p.st[INT] + p.st[WIS], n = std::min(std::ceil((full - p.mana) / (5 * p.level)), std::floor(p.energy * 10 + 1e-6));
        if (n > 0) p.energy -= n * .1, p.mana = std::min(full, p.mana + n * 5 * p.level);
    }
    double spellMana() const { return std::max(1., std::ceil(1 + staff - P[0].magic / 100)); }
    void close(int i, const Duelist& d, int foe) {                    // what a duel leaves behind
        auto& p = P[i]; double g = d.lessons * .01 * (1 + P[foe].level / 10.) * (1 + P[foe].level / 150.);
        if (p.cls == MAGE) { if (d.castMana) p.magic += g; p.mana = std::max(0., d.mana); } else p.atak += g;
        p.dodge += dodging(d.dodges); p.hp = std::max(0., d.hp);
    }
    bool canCast() {                                                  // rests when mana runs low; without energy there is no rest, and no spell
        const double full = P[0].st[INT] + P[0].st[WIS], mana = spellMana(); if (P[0].mana < std::min(full, 12 * mana) - 1) rest();
        return P[0].mana >= std::min(full, 6 * mana) - 1;
    }
    int duel(int a, int v, bool victimFights = false) {               // the attacker pays the energy; returns the winner or -1
        if (P[a].energy < 1 + P[v].level / 10. + .005) return -1;
        if (live) {
            send("duel %d %d %d %d", a, v, victimFights ? 1 : odds(a, v, false).bow, int(victimFights));
            const int w = P[a].hp > 0 && P[v].hp <= 0 ? a : P[v].hp > 0 && P[a].hp <= 0 ? v : -1;
            if (w >= 0 && P[w].hp < P[w].maxHp * .7) heal(w);
            return w;
        }
        P[a].energy -= 1 + P[v].level / 10.;
        Duelist A = duelist(a, !victimFights, victimFights ? 1 : odds(a, v, false).bow), D = duelist(v, victimFights, 1); clash(A, D);
        if (A.kind == BOW) bank -= (A.hits + 1) * arrowPrice(arrows(P[a].level));
        int LA = P[a].level, LV = P[v].level; close(a, A, v); close(v, D, a);
        int w = A.hp > 0 && D.hp <= 0 ? a : D.hp > 0 && A.hp <= 0 ? v : -1; if (w < 0) return w;
        int l = w == a ? v : a, L = w == a ? LV : LA; die(l);
        if (w == 0 && P[l].maps && P[0].maps < 20 && r.in(1, 20) == 20) P[l].maps--, P[0].maps++;
        gain(w, r.in(5, 10) * L * (1 + L / 10.), a == 0 ? "duels" : "fed by helpers", a == 0 ? 1 + LV / 10. : 0);
        if (P[w].hp < P[w].maxHp * .7) heal(w);
        return w;
    }

    // ---- the mage hunts
    struct Prey { int id; double weight, exp = 0, win = 0; Style style = CAST; bool take = false; };
    struct Hunt { double rate = 0; int place = -1, staff = 0; std::vector<Prey> prey; } hunt_;
    bool stale = true; int huntLevel = 0; double huntMagic = 0;
    Fighter mage(int st) const {
        Fighter f; auto& p = P[0]; f.cls = MAGE; f.level = p.level; f.st = p.st; f.st[INT] += ring(); f.magic = p.magic; f.dodge = p.dodge; f.atak = p.atak; f.maxHp = p.maxHp; f.bLevel = f.oLevel = bLevel; f.bObr = f.oObr = obr; f.staff = st; return f;
    }
    double manaEnergy(double m) const { return m / (50. * P[0].level); }
    const Hunt& hunting() {
        auto& p = P[0];
        if (!stale && huntLevel == p.level && p.magic < huntMagic * 1.15 + 1) return hunt_;
        stale = false; huntLevel = p.level; huntMagic = p.magic; hunt_ = Hunt();
        if (p.level < 8 || !bLevel) return hunt_;
        Rng q(p.level * 77 + 5); const double manaMax = p.st[INT] + p.st[WIS], deathCost = .015 * expNeeded(p.level);
        {
            const int st = staff; auto f = mage(st);
            for (int pl : {0, 1, 3}) {                                // the mountains need too much walking
                if ((pl == 0 && p.level > 25 && p.level < 60) || (pl == 1 && p.level > 35)) continue;
                auto& Q = places()[pl]; Hunt h; h.place = pl; h.staff = st;
                for (int g = 0; g < 2; g++) { auto& v = g ? Q.strong : Q.weak; for (int id : v) {
                    Prey y{id, (g ? Q.strongShare : 1 - Q.strongShare) / v.size()}; const int ml = id == 131 ? p.level : monster(id).level;
                    if (ml >= p.level * .4) {
                        const double top = (p.st[INT] + ring()) * obr + 10 * p.level * 2, land = (p.st[AGI] + p.magic) / (p.st[AGI] + p.magic + (id == 131 ? 11. * p.level : monster(id).agi));
                        if (id == 131 || 60 * land * (top - monster(id).end) > monster(id).hp) for (Style s : {QUICK}) {     // one click a fight, and as good as fighting by turns
                            double e = 0; int w = 0, N = 6;
                            for (int k = 0; k < N; k++) {
                                auto o = s == QUICK ? fastFight(f, id == 131 ? Foe::pirate(p.level, q) : monster(id), 1, p.maxHp, manaMax, q) : turnFight(f, id == 131 ? Foe::pirate(p.level, q) : monster(id), 1, s, p.maxHp, manaMax, false, q);
                                e += o.won ? o.exp : 0; if (o.hp <= 0) e -= deathCost; w += o.won; e -= manaEnergy(o.mana) * 7.5 * p.level;
                                if (k == 2 && !w) { N = 3; break; }
                            }
                            if (e / N > y.exp) y.exp = e / N, y.win = double(w) / N, y.style = s;
                        }
                    }
                    h.prey.push_back(y);
                } }
                std::vector<Prey*> o; for (auto& y : h.prey) o.push_back(&y);
                std::sort(o.begin(), o.end(), [](Prey* a, Prey* b) { return a->exp > b->exp; });
                double E = 0, C = Q.energy; for (auto* y : o) { if (y->exp <= 0 || y->exp < E / C) break; E += y->weight * y->exp; C += y->weight; y->take = true; }
                h.rate = E / C; if (h.rate > hunt_.rate) hunt_ = h;
            }
        }
        return hunt_;
    }
    void hunt() {
        auto h = hunting(); auto& p = P[0]; const double e0 = p.energy; const double manaMax = p.st[INT] + p.st[WIS];
        if (live) {
            std::string ids; for (auto& y : h.prey) if (y.take) ids += " " + std::to_string(y.id);
            send("hunt %s %.0f%s", places()[h.place].name, std::min(manaMax, 26. * (bLevel + h.staff)), ids.c_str());
            if (p.hp > 0 && p.hp < p.maxHp * .75) heal(0);
            return;
        }
        const double perRoll = 1 / (2 * places()[h.place].energy); int rolls = 1; while (r.u() > perRoll && rolls < 200) { rolls++; if (rolls * .5 > p.energy) break; if (r.in(1, 1000) == 1 && p.maps < 20) p.maps++; }
        p.energy -= rolls * .5; if (p.energy < 1) { res.energy["hunting"] += e0 - p.energy; return; }
        double u = r.u(); size_t k = 0; while (k + 1 < h.prey.size() && u >= h.prey[k].weight) u -= h.prey[k++].weight;
        const Prey& y = h.prey[k]; Style s = y.style; double won = 0;
        if (!y.take) {
            double ms = y.id == 131 ? (10 + p.level) * 11 : monster(y.id).spd;
            if (r.in(1, 100 * p.level) + p.st[SPD] - ms > 0 || r.in(1, 10) < 3) { gain(0, 2, "hunting", e0 - p.energy); return; }
            s = CAST;
        }
        if (p.mana < std::min(manaMax, 26. * (bLevel + h.staff))) { double m = manaMax - p.mana; p.energy -= std::min(p.energy, manaEnergy(m)); p.mana = manaMax; }
        p.energy -= 1; auto f = mage(h.staff); auto m = y.id == 131 ? Foe::pirate(p.level, r) : monster(y.id);
        auto o = s == QUICK ? fastFight(f, m, 1, p.hp, p.mana, r) : turnFight(f, m, 1, s, p.hp, p.mana, false, r);
        p.mana = std::max(0., p.mana - o.mana); p.magic += o.gainMagic; p.dodge += dodging(o.gainDodge); p.hp = o.hp;
        if (o.won) { won = o.exp; bank += o.gold; }
        if (o.hp <= 0) die(0); else if (p.hp < p.maxHp * .75) heal(0);
        gain(0, won, "hunting", e0 - p.energy);
    }
    bool landfill(int i) {                                            // 25 + 2 * level gold for a point of energy
        auto& p = P[i]; if (now() >= SET("landfill") && bank > P[2].level * 3000) return false; const int keep = i == 2 ? 2 : 0; if (p.energy < 1 + keep || p.hp <= 0) return false;      // the gambler needs energy for the caravans
        double e = std::floor(p.energy) - keep; if (now() >= SET("landfill")) e = std::min(e, 50.); if (live) { send("landfill %d %.0f", i, e); return true; } p.energy -= e; bank += e * (25 + 2 * p.level); if (!i) res.energy["landfill"] += e; return true;
    }
    friend void craftTest(const std::string&, int, double, int); friend void cycleTest(const std::vector<double>&, int);
    // ---- mithril and pine for the house, rings of intelligence for the mage
    static constexpr int PLANS[] = {5, 10, 15, 20, 25, 30, 40, 50, 60, 70, 80, 90, 100};
    static constexpr double PLANBONUS[] = {5, 17, 29, 46, 63, 91, 137, 183, 231, 279, 329, 379, 431};
    double skill(int i, double s) const { return s + std::min(P[i].level * (P[i].race == GNOME ? .3 : .1), 2 * s); }
    void mine(int i, int e) {
        auto& p = P[i]; double s = skill(i, p.mining), s0 = s;
        for (int k = 0; k < e; k++) {
            const int roll = r.in(1, 10); if (roll < 5 || roll > 9) continue;
            s += .1; const double a = std::ceil(r.in(1, 20) * (1 + s / 20)); if (roll == 5) crystal += std::ceil(a / 8); else if (roll == 6) adam += std::ceil(a / 5); else if (roll < 9) mithril += std::ceil(a / 3);
        }
        p.mining += s - s0; p.energy -= e;
    }
    void chop(int i, int e) {
        auto& p = P[i]; double s = skill(i, p.logging), s0 = s;
        for (int k = 0; k < e; k++) if (r.in(1, 8) > 6) pine += std::max(1., std::ceil(r.in(1, 20) / .75 * (1 + s / 20) - .75)), s += .1;
        p.logging += s - s0; p.energy -= e;
    }
    void makeBlanks(int n) {
        auto& p = P[2]; const double c = std::min(95., 100 * skill(2, p.jewels)); int got = 0; for (int k = 0; k < n; k++) got += r.in(1, 100) < c;
        adam -= n; p.energy -= n; blanks += got; p.jewels += (got + n) * .01;
    }
    int ringPlan() const { int b = -1; for (int k = 0; k < 13; k++) if (4 * PLANS[k] <= P[2].jewels) b = k; return b; }   // this skill lets the maker choose the attribute
    void makeRing(int k) {
        auto& p = P[2]; const int l = PLANS[k]; const double s = skill(2, p.jewels); const bool ok = r.in(1, 100) <= std::min(95., 50 * s / l);
        adam -= l; crystal -= (l + 1) / 2; meteor -= (l + 3) / 4; blanks--; p.energy -= 2 * l; p.jewels += .02 * l * (1 + ok);
        if (ok) rings.push_back(std::min(PLANBONUS[k], double(r.in(std::max(1, int(s / 2)), int(s))))), std::sort(rings.rbegin(), rings.rend()), stale = true;
    }
    int plain() const { for (size_t k = 2; k < rings.size(); k++) if (rings[k] == std::floor(rings[k])) return k; return 0; }   // best spare ring not yet ennobled (those end in .5)
    void ennoble(int k) {                                             // a spare ring: 5 to 15% twice, 0.5% four times the power, else it is lost
        auto& p = P[2]; const int l = PLANS[k]; const double s = skill(2, p.jewels); const int w = plain(); const double v = rings[w]; const int c = std::min(15, int(s / 100) + 5), roll = r.in(1, 100);
        const int f = roll == 1 && r.in(1, 2) == 1 ? 4 : roll <= c ? 2 : 0; meteor -= (l + 1) / 2; p.energy -= 1.5 * l; p.jewels += 1.5 * l * (f == 4 ? .28 : f ? .14 : .01);
        rings.erase(rings.begin() + w); if (f) rings.push_back(f * v + .5), std::sort(rings.rbegin(), rings.rend()), stale = true;
    }
    int toil(int i) {                                                 // 1 = did something, 0 = saves energy, -1 = nothing to do
        auto& p = P[i]; const int e = int(p.energy); const double ahead = opt.house ? 60. * (build[0] + 1) : 0, target = SET("jewels");
        const bool jewels = target >= 20 && !ringsDone, short1 = mithril < ahead, short2 = pine < ahead;
        if (i == 2 && !short2 && jewels) {
            if (p.jewels < target && adam >= e) { if (e < 10) return 0; if (live) send("blanks %d", e); else makeBlanks(e); return 1; }
            const int k = ringPlan(); const int l = k < 0 ? 0 : PLANS[k];
            if (p.jewels >= target && l) {
                const int each = (l + 3) / 4, up = (l + 1) / 2, spare = plain() > 0;
                if (blanks < 1) { if (adam < 5 || e < 5) return 0; if (live) send("blanks 5"); else makeBlanks(5); return 1; }
                if (meteor >= each + (rings.size() < 2 ? 0 : (spare + 1) * up)) {
                    if (adam >= l && crystal >= (l + 1) / 2) { if (p.energy < 2 * l) return 0; if (live) { send("ring %d", l); stale = true; } else makeRing(k); return 1; }
                } else if (spare && meteor >= up) { if (p.energy < 1.5 * l) return 0; if (live) { send("ennoble %d", l); stale = true; } else ennoble(k); return 1; }
                else { ringsDone = true; return 1; }
            }
        }
        if (i == 2 && short2) { if (e < 10) return 0; if (live) send("chop 2 %d", e); else chop(2, e); return 1; }
        if (short1 || (jewels && (adam < (target - P[2].jewels) / .0195 + 1000 || crystal < 700))) { if (e < 10) return 0; if (live) send("mine %d %d", i, e); else mine(i, e); return 1; }
        return -1;
    }
    // ---- who does what
    bool canDie(int i) { return P[i].hp > 0 || revive(i); }
    double fightCost(int v) const { return 1.01 + P[v].level / 10.; }
    int victimOf(int i) {                                             // whom to kill: beatable, not below own level, and with little to lose
        auto& p = P[i]; int v = -1; double best = 0;
        bool leads = true; for (auto& q : P) if (q.level == p.level && q.exp > p.exp) leads = false;      // the one closest to the next level need not wait
        for (int j = 0; j < 3; j++) if (j != i && P[j].level >= p.level && P[j].age >= 3 && p.energy >= fightCost(j)) {
            auto& o = odds(i, j, false); if (o.win < (p.energy > 25 * p.maxE ? .05 : .4)) continue;     // rather bad odds than sitting on a pile of energy
            const double L = P[j].level, get = 7.5 * L * (1 + L / 10) * o.win, loss = .02 * P[j].exp;          // paid at the next revival
            if (loss > SET("loss") * get && !leads && p.energy < 70 * p.maxE) continue;
            if (double w = (get - loss) / fightCost(j) * (j ? 1 : SET("spare")); w > best || v < 0) best = w, v = j;
        }
        return v;
    }
    bool helper(int i) {
        auto& p = P[i]; auto& m = P[0];
        if (landfill(i)) return true;
        if (i == 2 && !released) return false;
        if (!revive(i)) return false;
        if (p.age < 3) return false;                                  // no duels in the first two days: energy is saved
        if (m.level >= mapsLevel && m.maps + P[1].maps + P[2].maps < 10 && p.energy > 5) {   // 0.3 energy a click, a map in 183 clicks; the bank hands them over
            if (live) { send("maps %d 5", i); return true; }
            p.energy -= 5; if (r.u() < 5 / 38.3) p.maps++; return true;
        }
        if (m.level >= SET(i == 1 ? "toil" : "toil2")) if (int did = toil(i); did >= 0) return did;
        if (!opt.duels) return false;
        // A helper at the cap feeds the mage. Below it, it climbs; but among equals the one with energy to spare lets the other win.
        const bool full = p.level >= caps[i] || (P[3 - i].level >= caps[3 - i] && P[3 - i].level < p.level && m.level >= p.level), feed = m.level >= p.level && (full || m.level - p.level < SET("lead"));
        if (!full && !feed) {
            auto resets = [&](int k) { return P[k].energy / P[k].maxE; };
            if (p.level >= m.level + SET("wait") && p.energy < 70 * p.maxE) return false;
            if (auto& o = P[3 - i]; o.level < caps[3 - i] && p.level > o.level + std::min(2, (o.level - 1) / 3)) return false;     // nor leave the other helper behind for good: at low levels two are too many
            int poor = -1; for (int j = 0; j < 3; j++) if (j != i && P[j].level == p.level && P[j].age >= 3 && (!j || p.level < caps[j]) && resets(i) > resets(j) + SET("carry") && (poor < 0 || resets(j) < resets(poor))) poor = j;
            if (poor >= 0 && p.energy >= fightCost(poor) && odds(i, poor, true).lose > .5 && canDie(poor) && (poor || canCast())) { duel(i, poor, true); return true; }
            int v = victimOf(i); if (v >= 0 && canDie(v)) { duel(i, v); return true; }
            if (v >= 0 || p.energy < 30 * p.maxE) return false;       // nobody to beat and energy piling up: feed the mage after all
        }
        if (m.level < p.level || p.energy < fightCost(0) || !canDie(0) || odds(i, 0, true).lose < .5 || !canCast()) return false;
        duel(i, 0, true); return true;
    }
    bool stuck() {                                                    // the helpers have run away and the mage beats neither of them
        for (int j : {1, 2}) if (P[j].level < P[0].level || odds(0, j, false).win >= .4) return false;
        return true;
    }
    void arena() {                                                    // a trip to the arena of Altara; the rate is measured in sim/arena.cpp
        auto& p = P[0]; const double e = std::min(p.energy - 2, 15.); if (live) { send("arena %.0f", e); return; } p.energy -= e + 2; bank += e * 30 - 1800; gain(0, e * (1.5 + .8 * p.level), "arena", e + 2);
    }
    bool mageStep() {
        auto& p = P[0]; if (landfill(0)) return true; if (!revive(0)) return false;
        if (p.age < 3) return false;
        const double h = p.energy > 3 ? hunting().rate : 0; int v = opt.duels ? victimOf(0) : -1;
        if (v >= 0 && P[v].level < p.level + SET("modest") && p.energy < 60 * p.maxE && P[v].level < caps[v]) v = -2;
        if (v >= 0 && 7.5 * P[v].level >= h && canDie(v) && canCast()) { duel(0, v); return true; }
        if (v == -1 && h <= 0 && opt.duels && p.energy > 12 && bank > 5000 && stuck()) { arena(); return true; }
        const bool follow = opt.duels && (P[1].level < caps[1] || P[2].level < caps[2]);   // helpers will catch up and be victims again
        if (h > 0 && p.energy > 3 && (!follow || h >= huntShare * 7.5 * p.level)) { hunt(); return true; }
        return false;
    }
    bool act() { for (int guard = 0; guard < 200000; guard++) { if (guardian()) return true; bool a = helper(1), b = helper(2), c = mageStep(); if (!a && !b && !c) break; } return false; }

    // ---- the Guardian: 100,000 health, 25,000 in everything, five blows a round
    bool guardian() {
        auto& p = P[0]; const int L = p.level, R = 10 * L; if (L < 100 || p.energy < 16 || bLevel < 100 || staff < 100 || p.st[WIS] < wisWanted() || p.st[INT] + ring() < intWanted()) return false;
        for (int i : {1, 2}) { int n = std::min(10 - p.maps, P[i].maps); if (n > 0) { if (live) send("give %d %d", i, n); else p.maps += n, P[i].maps -= n; } }
        if (p.maps < 10) { if (live) { while (p.energy > 5 && p.maps < 10) send("maps 0 5"); } else while (p.energy > 5 && p.maps < 10) { p.energy -= 5; res.energy["maps"] += 5; if (r.u() < 5 / 38.3) p.maps++; } if (p.maps < 10) return false; }
        const double x = std::max(0., 25000 - (p.st[END] + 2 * (p.st[WIS] + 6 * L) + 10 * L)), y = 25005 - 2 * (p.st[INT] + ring()) - 10 * L, land = p.st[AGI] + p.magic;
        const double hit = .98 * std::clamp(std::ceil(100 * land / (land + 25000)) - 1, 4., 96.) / 100, blows = 4.8;
        double blow = 0, var = 0, cut = 0; for (int k = 1; k <= R; k++) { const double d = std::max(1., x + 5 - k); blow += d; var += d * d; cut += std::max(1., std::floor(k - y)); }
        blow /= R; cut /= R; var = blows * (var / R - blow * blow);
        // A round is one action: a spell, a potion of 50 health or 100 mana, or a rest that takes a tenth of the endurance off the tiredness. One
        // blow in 25 is dodged, which tires by 1, and beyond 1.5 times the endurance the armour is gone. The shops get 25 of each potion a reset.
        const double hp = blows * blow, castMana = std::max(1., std::ceil(200 - p.magic / 100)), mana = blows * std::max(1., std::ceil(50 - p.magic / 50));
        const double rest = 2 / std::max(1., p.st[END]), c = (1 - hp / 48 - mana / 100 - rest) / (1 + castMana / 100), casts = 1e5 / (cut * hit), rounds = std::max(casts, casts / c - (p.st[INT] + p.st[WIS]) / 100);
        const double heals = rounds * hp / 48, manas = std::max(0., rounds * (1 - rest) - casts - heals), stock = 280 * day;
        if (p.st[END] < 5 || c < .05 || heals > stock || manas > stock || 300 * (heals + manas) > bank || std::exp(-2 * (48 - hp) * p.maxHp / var) > 1e-7) return false;    // a run of heavy hits must not outpace the potions
        if (live) {                                                   // answers "won <rounds>" or "lost <rounds>"
            const std::string a = send("guardian %.0f %.0f", heals, manas); res.fightClicks = std::atof(a.c_str() + (a[0] == 'w' ? 3 : 4));
            res.days = now() + res.fightClicks * opt.clickSeconds / 86400; return a[0] == 'w';
        }
        bank -= 300 * (heals + manas); res.fightClicks = rounds; res.days = now() + rounds * opt.clickSeconds / 86400;
        if (opt.log) { char t[300]; snprintf(t, sizeof t, "Guardian: a blow costs %.1f health, a spell hits in %.0f%% and does %.0f; %.0f rounds: %.0f spells, %.0f potions of health, %.0f of mana\n", blow, hit * 100, cut, rounds, casts, heals, manas); res.log = out.str() + t; }
        return true;
    }
    void logDay() {
        char t[600]; auto& p = P[0]; auto& h = hunting();
        snprintf(t, sizeof t, "day %3d  mage L%3d  helpers L%3d %3d  bank %10.0f  pot %10.0f  hands %6d  int %5.0f wis %5.0f agi %4.0f spd %4.0f end %3.0f  magic %5.0f  spells %3d  hunt %6.0f (%s)  house %2d %2d  maps %d %d %d  energy %.0f %.0f %.0f  pine %.0f mithril %.0f adam %.0f meteor %.0f skills %.0f %.0f %.0f rings %.0f\n", day, p.level, P[1].level, P[2].level, bank, pot, res.hands,
                 p.st[INT], p.st[WIS], p.st[AGI], p.st[SPD], p.st[END], p.magic, bLevel, h.rate, h.place < 0 ? "-" : places()[h.place].name, build[0], build[1], p.maps, P[1].maps, P[2].maps, p.energy, P[1].energy, P[2].energy, pine, mithril, adam, meteor, P[1].mining, P[2].logging, P[2].jewels, ring());
        out << t; res.log = out.str();
    }
};
