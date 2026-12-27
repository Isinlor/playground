// Day-by-day simulation of three cooperating accounts: one "main" that will fight the Guardian
// and two helpers. Fast mode uses expected values for the main character; the helpers' thefts are
// always rolled, so a strategy is scored on a fixed set of seeds.
#pragma once
#include "combat.hpp"
#include "thieves.hpp"
#include <map>

enum Helper { THIEF, CRAFTSMAN, NHELPER };
static const char* HELPER_NAME[] = {"thief", "craftsman"};

// ------------------------------------------------------------------ strategy
// Schedules are piecewise linear in the energy the main character has spent so far.
static const int KNOTS = 9;
static const double KNOT_X[KNOTS] = {0, 250, 800, 2000, 4500, 8000, 12500, 18000, 25000};

struct Param { const char* name; int count; double lo, hi, init; const char* help; };
static const Param PARAMS[] = {
    {"fight", KNOTS, 0, 1, .4, "share of energy spent in the arena (the rest trains)"},
    {"train_agility", KNOTS, 0, 1, .5, "training weight"},
    {"train_damage", KNOTS, 0, 1, .4, "training weight of intelligence (mage) or strength (melee)"},
    {"train_speed", 3, 0, 1, .05, "training weight early / middle / late (levels 1, 40, 100)"},
    {"train_condition", 3, 0, 1, .05, "training weight early / middle / late"},
    {"train_wisdom", KNOTS, 0, 1, .0, "training weight (mage: mana and the defensive spell)"},
    {"ap_agility", 3, 0, 1, .6, "ability point weight early / middle / late"},
    {"ap_damage", 3, 0, 1, .4, "ability point weight early / middle / late"},
    {"ap_speed", 3, 0, 1, .05, "ability point weight early / middle / late"},
    {"ap_condition", 3, 0, 1, .02, "ability point weight early / middle / late"},
    {"ap_wisdom", 3, 0, 1, .0, "ability point weight early / middle / late (mage)"},
    {"gold_value", 3, 0, 1, .2, "how much monster choice favours gold early / middle / late"},
    {"skill_value", 3, 0, 1, .2, "how much monster choice favours skill gain early / middle / late"},
    {"gear_budget", 1, .05, 1, .5, "buy an upgrade once it costs less than this share of all gold"},
    {"spell_ahead", 1, 0, 60, 20, "largest gap between spell level and magic skill"},
    {"jobs_until", 1, 1, 100, 25, "do outpost jobs (7/day, 5 energy) below this level"},
    {"helper_gold", 1, 0, 1, .4, "share of the daily gold the helpers may invest in themselves"},
    {"helper_target", 2, 20, 2500, 500, "agility+intelligence each helper trains to before sparring"},
    {"save_until", 1, 0, 90, 0, "until this day a thief who is still training saves energy he has no gold for, instead of sparring with it"},
    {"helper_agility", 1, 0, 1, .6, "share of helper training that goes to agility"},
    {"reserve", 1, .01, .6, .15, "thieves skip guild jobs paying less than this share of the best job"},
    {"gamble", 1, .3, 5, 1.3, "a thief tries a guild job that needs at most this many times the thefts that crime points and gold allow"},
    {"escape", 1, 0, 300, 300, "with more crime points than this a caught thief escapes from jail (1 point) instead of being bailed out"},
    {"poor", 1, 0, 60, 1, "with less gold than this (millions) thieves accept proportionally smaller jobs"},
    {"bail_fund", 1, 0, 1000, 10, "gold (thousands) kept back from training so that a caught thief can be bailed out"},
    {"bail_ready", 1, 1, 600, 1, "agility+intelligence+thievery at which the thief needs the whole bail fund (less before)"},
    {"house_until", 1, 0, 75, 75, "house value (percent of max energy restored per day) to build with top priority"},
    {"second_house", 1, 0, 90, 25, "day to start a house for the second helper (90 = never)"},
    {"own_house", 1, 0, 90, 90, "day to start a house for the first helper (90 = lodges with the main character)"},
    {"switch_day", 2, 0, 60, 10, "day a craftsman helper resets the account and becomes a thief (60 = never)"},
    {"spar_speed", 1, 1, 3.3, 1, "helpers keep their speed above this multiple of the main character's"},
    {"min_wage", 1, 0, 600, 50, "a craftsman takes jobs paying at least this much gold per energy"},
    {"rich", 1, 0, 100, 100, "a craftsman stops working for gold while the team holds this many million"},
    {"craft_level", 2, 1, 40, 12, "a craftsman spends spare energy on rings (100 XP per energy) up to this level"},
    {"feed_until", 1, 1, 100, 25, "a craftsman loses duels to the main character (XP for the winner) until this level"},
    {"feed_gold", 1, 0, 1, .4, "share of the free gold that may pay for reviving the loser"},
    {"maps_day", 1, 0, 90, 40, "day from which exploring for the 20 maps goes before duels and sparring"},
};
static const int NPARAM_GROUPS = sizeof(PARAMS) / sizeof(PARAMS[0]);

struct Strategy {
    int race = HOBBIT, cls = MAGE;
    int helper[2] = {THIEF, THIEF}, helperRace[2] = {HOBBIT, HOBBIT};
    std::vector<double> x;
    Strategy() { for (auto& p : PARAMS) for (int i = 0; i < p.count; i++) x.push_back(p.init); }
    static int offset(const std::string& n) {
        int o = 0;
        for (auto& p : PARAMS) { if (n == p.name) return o; o += p.count; }
        return -1;
    }
    static std::pair<double, double> bounds(int i) {
        for (auto& p : PARAMS) { if (i < p.count) return {p.lo, p.hi}; i -= p.count; }
        return {0, 1};
    }
    template <class T> static int lookup(const std::string& v, T* names, int n) {
        for (int i = 0; i < n; i++) if (v == names[i]) return i;
        throw std::runtime_error("unknown value: " + v);
    }
    void load(const std::string& path) {
        std::ifstream f(path);
        if (!f) throw std::runtime_error("cannot open strategy " + path);
        std::string line;
        while (std::getline(f, line)) {
            line = line.substr(0, line.find('#'));
            size_t eq = line.find('=');
            if (eq == std::string::npos) continue;
            std::string key, v;
            std::stringstream(line.substr(0, eq)) >> key;
            std::stringstream ss(line.substr(eq + 1));
            if (key == "race") { ss >> v; race = lookup(v, RACE_NAME, NRACE); }
            else if (key == "class") { ss >> v; cls = lookup(v, CLASS_NAME, NCLASS); }
            else if (key == "helpers") for (int i = 0; i < 2 && ss >> v; i++) helper[i] = lookup(v, HELPER_NAME, NHELPER);
            else if (key == "helper_races") for (int i = 0; i < 2 && ss >> v; i++) helperRace[i] = lookup(v, RACE_NAME, NRACE);
            else {
                int o = offset(key);
                if (o < 0) throw std::runtime_error("unknown key: " + key);
                int n = 0;
                for (auto& p : PARAMS) if (key == p.name) n = p.count;
                double d; int i = 0;
                while (i < n && ss >> d) x[o + i++] = d;
                for (; i > 0 && i < n; i++) x[o + i] = x[o + i - 1];  // repeat the last value
            }
        }
    }
    void save(const std::string& path, const std::string& note) const {
        std::ofstream f(path);
        f << "# " << note << "\n# schedule columns = energy spent by the main character:";
        for (double k : KNOT_X) f << " " << k;
        f << "\nrace = " << RACE_NAME[race] << "\nclass = " << CLASS_NAME[cls] << "\nhelpers = " << HELPER_NAME[helper[0]] << " "
          << HELPER_NAME[helper[1]] << "\nhelper_races = " << RACE_NAME[helperRace[0]] << " " << RACE_NAME[helperRace[1]] << "\n";
        int o = 0;
        for (auto& p : PARAMS) {
            f << p.name << " =";
            for (int i = 0; i < p.count; i++) { char b[32]; snprintf(b, 32, " %.4g", x[o + i]); f << b; }
            f << "   # " << p.help << "\n";
            o += p.count;
        }
    }
};

// ------------------------------------------------------------------ simulation
struct DayLog {
    double day; int level; double stat[NSTAT], magic, miss, gold, income, energy, fight, chance; int spell, guard, staff; std::string prey, helper[2]; double maps, house;
};
struct SimResult {
    double days = 1e9;        // expected day of the Guardian's death
    double startDay = 0;      // first attempt
    double chance = 0;        // win chance per attempt at that time
    double perDay = 0;        // attempts per day
    std::vector<DayLog> log;
    Fighter at;               // the main character when the attempts start (blessed)
    double debt = 0;  // gold spent that was not there (a check on the model, should be close to zero)
};

struct Options {
    int maxDays = 150;
    bool log = false;
    bool stochastic = false;  // roll every arena fight and Guardian attempt
    bool spar = true;         // helpers raise the main character's dodge skill (PvP draws)
    bool jobs = true, house = true;
    int goalLevel = 0;        // > 0: stop at this level of the main character instead of the Guardian
    bool ledger = false;
    bool escape = true;       // a caught thief may escape from jail
    char city = 0;            // 'A' (Altara) or 'R' (Ardulith): the main character only fights there
};

static const int RESETS = 7;  // small resets a day: 14, 16, 18, 20, 22 and 0 o'clock and the one inside the main reset at 10

// Where the gold comes from and goes, summed over all games by decade of days until the first big payment (run --ledger).
enum Flow { F_JOBS, F_ORE, F_ARENA, F_HOSPITAL, F_GUILD, F_BAIL, F_RINGS, F_THIEF, F_TRAIN, F_GEAR, F_FEED, F_FIXED, F_DAYS, NFLOW };
static const char* const FLOW_NAME[] = {"craftsman jobs", "ore and goods", "arena", "revivals", "guild", "bail", "rings", "thief training", "own training", "gear", "duel revivals", "travel, tools", "days"};
inline double LEDGER[NFLOW][20];

struct World {
    const Data& data;
    const Strategy& st;
    Options opt;
    Rng rng;
    std::vector<double> x;
    // main character
    int level = 1; double xp = 0, base[NSTAT] = {3, 3, 3, 3, 3, 3}, ap = 5, magic = .01, miss = .01;
    double maxE = 70, maxHp = 15, spent = 0;
    int spell = -1, guard = -1, staff = -1, gear = 0;   // indices into data, gear = level of the melee set
    double gold = 3000;                     // three accounts start with 1000 each
    // helpers
    int job[2]; double hAgi[2] = {}, hInt[2] = {}, hSpd[2] = {3, 3}, hCond[2] = {3, 3}, thievery[2] = {}, hLevel[2] = {1, 1}, hXp[2] = {}, idle[2] = {};  // idle: energy saved from earlier days
    double mapsHeld[2] = {}, maps = 0;      // found by the helpers / handed to the main character
    double chores = 30;                     // labyrinth energy for the mithril that buys the building plot
    double craft[2] = {.01, .01};           // jeweller skill
    int today_ = 0;
    std::string diary[2];                   // what the helpers did today (only filled for the log)
    GuildMarket market;
    double house = 0;                       // shared by the main character and helper 0
    struct House { double value = 0, pts = 0; int stage = 0, rooms = 1; } homes[3];  // main character, helper 1, helper 0
    double incomeDay = 0, meteor = 350;

    World(const Data& d, const Strategy& s, Options o, uint64_t seed) : data(d), st(s), opt(o), rng(seed), x(s.x) {
        for (int i = 0; i < 2; i++) {
            hAgi[i] = 3 + 5 * trainAp(i); hInt[i] = 3; job[i] = s.helper[i];
        }
        for (int k = 0, i = 0; k < NPARAM_GROUPS; k++) for (int j = 0; j < PARAMS[k].count; j++, i++)
            x[i] = std::max(PARAMS[k].lo, std::min(PARAMS[k].hi, x[i]));
    }
    double trainAp(int i) const { return apGain(st.helperRace[i], BARBARIAN, AGI); }
    double knot(int off) const {
        int k = 0;
        while (k < KNOTS - 2 && spent > KNOT_X[k + 1]) k++;
        double t = std::min(1.0, (spent - KNOT_X[k]) / (KNOT_X[k + 1] - KNOT_X[k]));
        return x[off + k] * (1 - t) + x[off + k + 1] * t;
    }
    double phase(int off) const {  // three-point schedule: level 1, 40, 100
        double t = level < 40 ? (level - 1) / 39.0 : 1 + std::min(1.0, (level - 40) / 60.0);
        return t < 1 ? x[off] * (1 - t) + x[off + 1] * t : x[off + 1] * (2 - t) + x[off + 2] * (t - 1);
    }
    int dmgStat() const { return st.cls == MAGE ? INT : STR; }

    Fighter fighter(int spellLimit = 1000) const {
        Fighter f;
        f.cls = st.cls; f.level = level;
        for (int i = 0; i < NSTAT; i++) f.stat[i] = base[i];
        f.skill = magic; f.miss = miss; f.hp = maxHp; f.mana = base[INT] + base[WIS];
        if (st.cls == MAGE) {
            int s = spell;
            while (s > 0 && data.spells[s].level > spellLimit) s--;
            if (s >= 0) { f.spell = data.spells[s].level; f.power = data.spells[s].power; }
            if (staff >= 0) f.staff = data.staffs[staff].level;
            if (guard >= 0) { f.guard = data.spells[guard].level; f.gpower = data.spells[guard].power; }
        } else {
            f.w1 = std::max(1, gear); f.w1lev = std::max(1, gear);
            if (st.cls == BARBARIAN) { f.w2 = f.w1; f.w2lev = f.w1lev; }
            else f.block = std::min(20, int(std::ceil(gear / 5.0)));
            f.armor = gear * (st.cls == BARBARIAN ? 5 : 6);
            f.stat[AGI] -= gear * .7;
        }
        return f;
    }
    void levelUps() {
        while (xp >= xpNeeded(level) && level < 400) {
            xp -= xpNeeded(level); level++;
            ap += 5; maxE += 2.1; maxHp += hpPerLevel(st.race);
        }
        if (ap >= 1) {
            double w[5] = {phase(o_apA), phase(o_apD), phase(o_apS), phase(o_apC), st.cls == MAGE ? phase(o_apW) : 0}, s = 1e-9;
            for (double v : w) s += v;
            int idx[5] = {AGI, dmgStat(), SPD, CON, WIS};
            for (int i = 0; i < 5; i++) {
                double g = ap * w[i] / s * apGain(st.race, st.cls, idx[i]);
                base[idx[i]] += g;
                if (idx[i] == CON) maxHp += g;
            }
            ap = 0;
        }
    }
    int o_f = Strategy::offset("fight"), o_ta = Strategy::offset("train_agility"), o_td = Strategy::offset("train_damage"),
        o_ts = Strategy::offset("train_speed"), o_tc = Strategy::offset("train_condition"), o_tw = Strategy::offset("train_wisdom"),
        o_apA = Strategy::offset("ap_agility"), o_apD = Strategy::offset("ap_damage"), o_apS = Strategy::offset("ap_speed"),
        o_apC = Strategy::offset("ap_condition"), o_apW = Strategy::offset("ap_wisdom"), o_gv = Strategy::offset("gold_value"), o_sv = Strategy::offset("skill_value"),
        o_gb = Strategy::offset("gear_budget"), o_sa = Strategy::offset("spell_ahead"), o_ju = Strategy::offset("jobs_until"),
        o_hg = Strategy::offset("helper_gold"), o_ht = Strategy::offset("helper_target"), o_ha = Strategy::offset("helper_agility"), o_su = Strategy::offset("save_until"),
        o_rv = Strategy::offset("reserve"), o_poor = Strategy::offset("poor"), o_bail = Strategy::offset("bail_fund"), o_gam = Strategy::offset("gamble"), o_esc = Strategy::offset("escape"), o_hu = Strategy::offset("house_until"),
        o_sd = Strategy::offset("switch_day"), o_ss = Strategy::offset("spar_speed"), o_mw = Strategy::offset("min_wage"),
        o_cl = Strategy::offset("craft_level"), o_rich = Strategy::offset("rich"), o_fu = Strategy::offset("feed_until"), o_fg = Strategy::offset("feed_gold"),
        o_md = Strategy::offset("maps_day"), o_h2 = Strategy::offset("second_house"), o_br = Strategy::offset("bail_ready"), o_oh = Strategy::offset("own_house");

    // ---- arena
    struct Prey { int m = -1, r = 1; double score = 0, xp = 0, gold = 0, skill = 0, dodge = 0, mana = 0, energy = 0, win = 0; Fighter f; };
    Prey evaluate(const Fighter& f, int mi, int r, int spread) const {
        const Monster& m = data.monsters[mi];
        Prey p;
        int ef = energyFactor(m.level);
        ArenaEstimate e = arenaEstimate(f, m, r, spread);
        double span = std::min(2.0, double(m.level) / level);
        p.m = mi; p.r = r; p.f = f; p.win = e.win;
        p.energy = r * ef;
        p.xp = e.win * m.exp * span * groupXp(r) * ef - e.dead * .02 * xp;
        // one hit usually kills outright: then survivors need no healing and the dead pay 50 gold per level
        double blow = m.str + 5 * m.level - f.stat[CON] - f.armor - f.ward((f.staffN() + 1) / 2.0);
        double heal = blow >= f.hp ? 0 : std::min(50.0, e.hpLoss) * (1 - e.dead);
        p.gold = e.win * m.gold * span * r * ef - (e.dead * 50 + heal) * level;
        p.skill = .01 * ef * e.hits;
        p.dodge = .01 * ef * dodgeGain(e.dodges);
        p.mana = f.mage() ? e.casts * f.manaCost() + e.taken * f.guardCost() : 0;
        return p;
    }
    double score(const Prey& p) const {
        // everything in "levels per energy": one level of gold is what training a level's worth of energy costs
        double goldLevel = 60 * (base[AGI] + base[dmgStat()] + 20) / 2 / .06 / (std::log10(double(level)) + 1) * .2;
        double s = p.xp / xpNeeded(level) + phase(o_gv) * p.gold / goldLevel + phase(o_sv) * (p.skill + p.dodge) / 2;
        return s / p.energy;
    }
    Prey choose(double manaFree) const {
        Prey best;
        if (st.cls == MAGE && spell < 0) return best;
        Fighter cand[2] = {fighter(int(magic + x[o_sa])), fighter(int(magic) + 3)};
        int nc = st.cls == MAGE && cand[1].spell != cand[0].spell ? 2 : 1;
        for (int c = 0; c < nc; c++) {
            const Fighter& f = cand[c];
            double b = f.base() + 10.0 * level * (1 + (f.staff ? 1 : 0));
            double ward = f.ward((f.staffN() + 1) / 2.0);
            struct C { double ub; int m; }; const int NT = 5;
            C top[NT]; int nt = 0;
            for (int i = 0; i < int(data.monsters.size()); i++) {
                const Monster& m = data.monsters[i];
                if (b <= m.end || (opt.city && m.city != opt.city)) continue;
                double hit = 1 - std::min(96.0, f.enemyDodge(m.agi)) / 100;
                double blows = std::max(1.0, m.hp / std::max(1.0, f.base() + 5.0 * level * (1 + (f.staff ? 1 : 0)) - m.end));
                double dodge = std::min(96.0, std::max(1.0, f.dodge(m.agi))) / 100;
                bool lethal = m.str + 5 * m.level - f.stat[CON] - f.armor - ward > f.hp;
                bool fast = f.stat[SPD] > m.spd;
                double n = blows / (hit * (1 - f.fizzle()) + 1e-3) - (fast ? 1 : 0);
                double ok = n > 23 ? 0 : lethal ? std::pow(dodge, std::max(0.0, n)) : 1;
                double u = m.exp * std::min(2.0, double(m.level) / level) * ok;
                if (nt < NT) { top[nt++] = {u, i}; }
                else { int w = 0; for (int k = 1; k < NT; k++) if (top[k].ub < top[w].ub) w = k; if (u > top[w].ub) top[w] = {u, i}; }
            }
            static const int R[] = {1, 2, 3, 5, 10, 20};
            for (int k = 0; k < nt; k++) if (double last = -1; top[k].ub > 0) for (int r : R) {
                Prey p = evaluate(f, top[k].m, r, 2);
                if (p.win < .05) { if (r > 1) break; continue; }
                if (mustEarn && p.gold < 0) continue;
                double extra = std::max(0.0, p.mana - manaFree * .2) / 10;
                p.score = score(p) * p.energy / (p.energy + extra);
                if (p.score > best.score) best = p;
                if (p.score < last) break;
                last = p.score;
            }
        }
        return best;
    }
    std::string preyName; double chanceNow = 0;
    Prey cached; int cachedLevel = 0;
    bool rich = false;  // a big guild payment has come
    void flow(int k, double v) { if (opt.ledger && !rich) LEDGER[k][std::min(19, today_ / 10)] += v; }
    bool mustEarn = false;  // too poor for prey that costs more in revivals than it pays

    void fightBlock(double energy) {
        if (energy <= 0) return;
        double mana = base[INT] + base[WIS];
        for (int pass = 0; pass < 3 && energy > .5; pass++) {
            if (cached.m < 0 || cachedLevel != level) { cached = choose(mana); cachedLevel = level; }
            Prey p = cached;
            if (p.m >= 0 && p.gold < 0 && -p.gold * energy / p.energy > gold) { mustEarn = true; p = choose(mana); mustEarn = false; }
            // a craftsman of a higher level is worth 5-10 XP per level and does not fight back
            int H = 0;
            for (int i = 0; i < 2; i++) if (job[i] == CRAFTSMAN && hLevel[i] > level) H = std::max(H, int(hLevel[i]));
            if (H && today_ >= 4 && gold >= 50 * H && spell + (st.cls != MAGE) >= 0) {
                Prey d; d.m = 0; d.r = 0; d.energy = 1; d.win = 1; d.xp = 7.5 * H; d.gold = -50 * H; d.skill = .01; d.f = fighter(int(magic) + 3); d.mana = 2;
                d.score = score(d);
                if (d.score > p.score) {
                    double n = std::min({energy, gold / (50.0 * H), 1.05 * (xpNeeded(level) - xp) / d.xp + 1});
                    xp += d.xp * n; gold += d.gold * n; magic += .01 * n; energy -= n; spent += n;
                    preyName = "duels with the level " + std::to_string(H) + " craftsman";
                    pass--; levelUps();
                    continue;
                }
            }
            if (p.m < 0) break;
            const Monster& m = data.monsters[p.m];
            double walks = energy / p.energy;
            if (walks < 1) { if (p.r > 1) { p = evaluate(p.f, p.m, std::max(1, int(energy / energyFactor(m.level))), 2); walks = 1; if (p.energy > energy) walks = energy / p.energy; } }
            // stop at a level-up early in the game so that the choice is revisited
            if (level < 60 && p.xp > 0) walks = std::min(walks, std::max(1.0, 1.05 * (xpNeeded(level) - xp + xpNeeded(level + 1)) / p.xp));
            double manaUse = p.mana * walks, over = std::max(0.0, manaUse - mana);
            double cost = p.energy * walks + over / 10;
            if (cost > energy) { double k = energy / cost; walks *= k; manaUse *= k; over *= k; cost = energy; }
            preyName = m.name + " (" + std::to_string(m.level) + ") x" + std::to_string(p.r);
            if (!opt.stochastic) {
                xp = std::max(0.0, xp + p.xp * walks); gold += p.gold * walks; incomeDay += p.gold * walks; flow(F_ARENA, p.gold * walks);
                magic += p.skill * walks; miss += p.dodge * walks;
            } else {
                double left = walks, hp = p.f.hp;  // wounds stay until the hospital heals them for `level` gold a point
                while (left > 0) {
                    if (left < 1 && rng.u() > left) break;
                    left -= 1;
                    double span = std::min(2.0, double(m.level) / level);
                    Fighter f = p.f; f.mana = std::max(f.mana, 1.0); f.hp = hp;
                    FightResult r = arenaFight(f, m, p.r, rng);
                    int ef = energyFactor(m.level);
                    if (r.win) {
                        double e1 = std::ceil(rng.roll(m.e1, m.e2) * span), e = e1;
                        for (int k = 2; k <= p.r; k++) e += std::ceil(e1 / 5 * (std::sqrt(double(k)) + 4.5));
                        xp += e * ef;
                        double g = std::ceil(rng.roll(m.g1, m.g2) * p.r * span) * ef;
                        gold += g; incomeDay += g; flow(F_ARENA, g);
                    } else if (r.dead) { gold -= 50 * level; flow(F_HOSPITAL, -50 * level); xp -= 2 * std::ceil(xp / 100); if (xp < 0) xp = 0; if (gold < 0) left = 0; hp = p.f.hp; }
                    else hp = std::max(1.0, r.hp);
                    if (double lost = p.f.hp - hp; lost > 5 && lost <= 50 && hp < .8 * p.f.hp && gold >= lost * level) { gold -= lost * level; flow(F_HOSPITAL, -lost * level); hp = p.f.hp; }
                    magic += .01 * r.hits * ef; miss += .01 * ef * dodgeGain(r.dodges);
                }
            }
            mana = std::max(0.0, mana - manaUse);
            energy -= cost; spent += cost;
            levelUps();
        }
        settle();
    }

    // ---- one day
    void buyGear() {
        double cap = x[o_gb];
        if (st.cls == MAGE) {
            while (spell + 1 < int(data.spells.size())) {
                int best = -1;
                for (int s = spell + 1; s < int(data.spells.size()); s++) {
                    const Spell& c = data.spells[s];
                    if (c.level <= level && c.level <= magic + std::max(1.0, x[o_sa]) && c.cost <= (spell < 0 ? gold : gold * cap)) best = s;
                }
                if (best < 0) break;
                gold -= data.spells[best].cost; spell = best;
            }
            // defensive spells cost the same as battle spells; without a staff or wisdom they absorb next to nothing
            for (int s = int(data.spells.size()) - 1; s > guard && staff >= 0; s--)
                if (data.spells[s].level <= level && data.spells[s].cost <= gold * (level >= 90 ? .5 : .1)) { gold -= data.spells[s].cost; guard = s; break; }
            for (int s = int(data.staffs.size()) - 1; s > staff; s--)
                if (data.staffs[s].level <= level && data.staffs[s].cost <= gold * cap) { gold -= data.staffs[s].cost; staff = s; break; }
        } else {
            static const int lv[] = {100, 90, 80, 70, 60, 50, 40, 30, 25, 20, 15, 10, 5, 3, 1};
            double c = 3276800;
            for (int l : lv) {
                double cost = l == 1 ? 100 * 6 : c * 6;
                if (l > gear && l <= level && cost <= gold * cap) { gold -= cost; gear = l; break; }
                c /= 2; 
            }
        }
    }
    // Spending is always checked against the purse, so this should stay near zero; `run` prints it.
    double debt = 0;
    void settle() { if (gold < 0) { debt -= gold; gold = 0; } }
    double bailFund() const {
        double need = 0;
        for (int i = 0; i < 2; i++) if (job[i] == THIEF) need = std::max(need, std::min(1.0, (hAgi[i] + hInt[i] + thievery[i]) / x[o_br]));
        return 1000 * x[o_bail] * need;
    }
    double freeGold() const { return std::max(0.0, gold - reserved - bailFund()); }
    double reserved = 0;  // gold set aside for the house
    // Expected number of 0.01 dodge points the main character gets from one sparring fight
    // (includes/battle.php: 25 exchanges, 89% dodged, helper strikes ceil(speed ratio) times each).
    static double sparGain(double helperSpeed, double helperCond, double mainSpeed, double mainCond) {
        int k = std::min(5.0, std::ceil(helperSpeed / mainSpeed));
        double n = std::min({.89 * 25 * k, .89 * helperCond, mainCond}), sd = std::sqrt(n * .11) + 1e-6, g = 0, edge = 0;
        static const double T[] = {1, 3, 4, 7, 11, 18, 29, 47};
        for (double t : T) { edge += t; g += .5 * std::erfc((edge - .5 - n) / sd / 1.41421356); }
        return g;
    }
    // Mean warehouse price of meteorite (includes/resets.php): 300-400 for ten days; then it slides whenever
    // some is sold, however little, until the first caravans buy up the stock.
    static double meteorPrice(int day) {
        return day < 10 ? 350 : day <= 20 ? 315 * std::pow(.9836, day - 10) : 267 * std::pow(.996, day - 20);
    }
    void helpersDay(int day) {
        double before = gold, spentGold = 0;
        for (int i = 0; i < 2; i++) if (job[i] == CRAFTSMAN && x[o_sd + i] < 59.5 && day >= x[o_sd + i]) {
            job[i] = THIEF; hLevel[i] = 1; hXp[i] = 0; market.bank[i] = 1; thievery[i] = 0; hSpd[i] = hCond[i] = 3; hAgi[i] = 3 + 5 * trainAp(i); hInt[i] = 3;
        }
        for (int b = 0; b < RESETS; b++) {
            Thief th[2];
            for (int i = 0; i < 2; i++) if (job[i] == THIEF) th[i] = {hAgi[i] + hInt[i] + thievery[i], hLevel[i], hXp[i]};
            if (th[0].S + th[1].S == 0) continue;
            double g = market.reset(th, 2, {x[o_rv] * std::min(1.0, gold / (x[o_poor] * 1e6 + 1)), x[o_esc], opt.escape, x[o_gam]}, rng, gold);
            gold += g; flow(g > 0 ? F_GUILD : F_BAIL, g); rich |= gold > 700000;
            for (int i = 0; i < 2; i++) if (job[i] == THIEF) {  // a level is worth 5 ability points
                thievery[i] += th[i].thievery; hLevel[i] = th[i].level; hXp[i] = th[i].xp;
                hAgi[i] += 5 * trainAp(i) * th[i].levels;
            }
        }
        meteor = meteorPrice(day);
        for (int i = 0; i < 2; i++) {
            double e = 70 + 2.1 * (hLevel[i] - 1);
            const House& bed = homes[i ? 1 : x[o_oh] > 89 ? 0 : 2];
            if (bed.stage == 2 && (i || x[o_oh] <= 89 || bed.rooms >= 4)) e *= 1 + .95 * std::min(.75, bed.value / 100);
            if (i == 0) { double u = std::min(e, chores); chores -= u; e -= u; }
            int r = st.helperRace[i];
            e += idle[i]; idle[i] = 0;
            const double e0 = e;
            double mark = e; std::string did;
            auto note = [&](const char* what) {
                if (opt.log && mark - e > .03 * e0) did += (did.empty() ? "" : ", ") + std::string(what) + " " + std::to_string(int(100 * (mark - e) / e0 + .5)) + "%";
                mark = e;
            };
            auto pay = [&](double g, int k) { gold -= g; spentGold += g; flow(k, -g); };
            bool artisan = job[i] == CRAFTSMAN;
            if (artisan) {
                // crafts.php: 7 job lists a day; every meteorite job (14% per list), then the other jobs
                double L = hLevel[i], price = day == 0 ? 0 : meteor;
                double mjob = 50.5 * price + 280 * L, ojob = 700 + 150 * L;
                double wage = gold >= x[o_rich] * 1e6 ? 1e9 : x[o_mw];
                double nm = 0, ore = 0;  // the amount is anything from 1 to 100 pieces, so income swings from day to day
                if (mjob / 28 >= wage) for (int k = 0; k < 7; k++) if (e >= 28 && rng.u() < .1414) { nm++; e -= 28; ore += rng.u() < .95 ? rng.roll(1, 100) : 0; }
                double no = ojob / 15 >= wage ? std::min(6.0, e / 15) : 0; e -= 15 * no;
                ore *= .9;  // a caravan does not come every day, and the price drops with every sale
                gold += ore * price + .95 * (nm * 280 * L + no * ojob);
                flow(F_JOBS, .95 * L * (nm * 280 + no * 150)); flow(F_ORE, ore * price + .95 * no * 700);
                hXp[i] += .95 * (nm * 480 + no * 250);
                note("jobs");
                if (L < x[o_cl + i] && day >= 1 && e > 0) {
                    // jeweller.php: 200 XP per ring level for 2 energy per ring level. The ore comes from the
                    // craftsman's own mining jobs: about a third extra energy and at most 85 ring energy a day.
                    double u = std::min({85.0, e / 1.35, freeGold() / (.3 * meteor + 10)});
                    e -= 1.35 * u; pay(u * (.3 * meteor + 10), F_RINGS);
                    hXp[i] += 100 * u * std::min(.95, (craft[i] + .01 * u) * .5);
                    craft[i] += .02 * u;
                    note("rings");
                }
                while (hXp[i] >= xpNeeded(int(hLevel[i]))) { hXp[i] -= xpNeeded(int(hLevel[i])); hLevel[i]++; }
            } else if (hAgi[i] + hInt[i] < x[o_ht + i]) {
                double budget = freeGold() * x[o_hg] / 2, share = x[o_ha];
                double ea = e * share, ei = e - ea;
                double a2 = std::min(hAgi[i] + ea / helperTrainEnergy(r, AGI) * .06, trainReach(hAgi[i], budget * share, int(hLevel[i]), AGI));
                double i2 = std::min(hInt[i] + ei / .3 * .06, trainReach(hInt[i], budget * (1 - share), int(hLevel[i]), INT));
                e -= (a2 - hAgi[i]) / .06 * helperTrainEnergy(r, AGI) + (i2 - hInt[i]) / .06 * .3;
                pay(trainGold(hAgi[i], a2, int(hLevel[i]), AGI) + trainGold(hInt[i], i2, int(hLevel[i]), INT), F_THIEF);
                hAgi[i] = a2; hInt[i] = i2;
                note("training");
            }
            // Duels (battle.php): the loser's level x 5-10 XP and, once in 20 fights, a map go to the winner.
            // The helper attacks (1 energy), loses and is revived for 50 x level gold, for free after every small reset.
            // Thieves lose 1/200 of a random stat each time, so they only do it to hand over maps.
            bool holder = job[0] == job[1] ? i == 0 : artisan;  // the helper that looks for maps
            auto duel = [&](double fights) {
                int H = int(hLevel[i]);
                if (H > level) return;
                double cost = artisan ? 1 : 1 + (hAgi[i] + hInt[i]) / 1200 / .06 * .25;
                fights = std::min({fights, e / cost, RESETS + freeGold() * x[o_fg] / (50.0 * H)});
                if (fights <= 0) return;
                e -= fights * cost; pay(std::max(0.0, fights - RESETS) * 50 * H, F_FEED);
                xp += fights * 7.5 * H; magic += .01 * fights;
                hXp[i] *= std::pow(.98, fights);  // hospital.php: a revival costs 2% of the experience towards the next level
                double m = std::min(mapsHeld[i], fights / 20); mapsHeld[i] -= m; maps += m;
            };
            auto explore = [&] {
                double u = std::max(0.0, std::min(e, (20 - maps - mapsHeld[i]) * 64));
                mapsHeld[i] += u / 64; e -= u;
            };
            if (holder && day >= x[o_md]) explore();
            note("labyrinth");
            if (artisan && day >= 4 && level < x[o_fu] && hLevel[i] >= x[o_cl + i]) duel(1e9);
            note("losing duels");
            if (holder) explore();
            note("labyrinth");
            if (day >= 4 && mapsHeld[i] > 0) duel((20 - maps) * 20 + 1);
            note("losing duels");
            if (artisan ? level < x[o_fu] : day < x[o_su] && hAgi[i] + hInt[i] < x[o_ht + i]) { idle[i] = e; e = 0; }
            if (e > 0 && opt.spar && day >= 4) {
                auto grow = [&](double& stat, double to, int which) {
                    if (stat >= to || e <= 0) return;
                    double v = std::min({to, stat + e / helperTrainEnergy(r, which) * .06, trainReach(stat, freeGold(), int(hLevel[i]), which)});
                    e -= (v - stat) / .06 * helperTrainEnergy(r, which);
                    pay(trainGold(stat, v, int(hLevel[i]), which), F_THIEF); stat = v;
                };
                grow(hSpd[i], base[SPD] * x[o_ss] * 1.01, SPD);
                grow(hCond[i], 25 * std::ceil(x[o_ss] * 1.005), CON);
                note("speed/condition");
                if (e > 0) miss += .01 * sparGain(hSpd[i], hCond[i], base[SPD], base[CON]) * e;
                if (e > 0) { e = 0; note("sparring"); }
            }
            if (opt.log) diary[i] = std::string(artisan ? "craftsman L" + std::to_string(int(hLevel[i])) : "thief A" + std::to_string(int(hAgi[i])) + "+I" + std::to_string(int(hInt[i])) + "+T" + std::to_string(int(thievery[i]))) + ": " + did;
        }
        // engine/play.py: caravans to Ardulith and swords for the craftsman's duels
        double fixed = day < 10 ? 0 : day < 20 ? 1400 : 2700;
        gold -= std::min(gold, fixed); flow(F_FIXED, -fixed);
        levelUps();
        incomeDay += gold - before + spentGold;
    }
    void train(double energy) {
        int idx[5] = {AGI, dmgStat(), SPD, CON, WIS};
        double w[5] = {knot(o_ta), knot(o_td), phase(o_ts), phase(o_tc), st.cls == MAGE ? knot(o_tw) : 0}, s = 1e-9;
        for (double v : w) s += v;
        double cost = 0, next[5];
        for (int i = 0; i < 5; i++) {
            next[i] = base[idx[i]] + energy * w[i] / s / trainEnergy(st.race, st.cls, idx[i]) * .06;
            cost += trainGold(base[idx[i]], next[i], level, idx[i]);
        }
        double k = cost > freeGold() ? freeGold() / cost : 1;  // not enough gold: train less, keep the energy
        for (int i = 0; i < 5; i++) {
            double to = base[idx[i]] + (next[i] - base[idx[i]]) * k;
            gold -= trainGold(base[idx[i]], to, level, idx[i]);
            if (idx[i] == CON) maxHp += to - base[CON];
            base[idx[i]] = to;
        }
        settle();
        spent += energy * k; bank += energy * (1 - k);
    }
    double bank = 10;

    Fighter blessed() const {
        Fighter best = fighter();
        double top = -1;
        for (int i : {int(AGI), dmgStat(), int(WIS)}) {
            Fighter f = fighter();
            f.stat[i] += 6 * level;
            f.mana = f.stat[INT] + f.stat[WIS];
            double c = guardianChance(f);
            if (c > top) { top = c; best = f; }
        }
        return best;
    }
    // Each attempt needs a prayer (6 energy, 80% success) and burns whatever energy is left, half a 20-minute
    // tick on average. The night's rest pays for faith points and for training back what defeats cost (1/200 of
    // one of the six stats each). engine/play.py manages 30 attempts a day with 278 energy, as computed here.
    double attemptsPerDay() const { return maxE / (6 / .8 + maxE / 144); }

    SimResult run() {
        SimResult res;
        for (int day = 0; day < opt.maxDays; day++) {
            incomeDay = 0; today_ = day; flow(F_DAYS, 1);
            double rest = 0;
            reserved = 0;
            // house.php: 2 building points per small reset, 1000 gold and one point per percent of energy
            for (int h = 0; h < 3 && opt.house; h++) {
                House& b = homes[h];
                bool urgent = h == 0 ? b.value < x[o_hu] : true, lodger = h == 0 && x[o_oh] > 89;
                if (h == 1 && (day < x[o_h2] || x[o_h2] > 89)) continue;
                if (h == 2 && (day < x[o_oh] || x[o_oh] > 89)) continue;
                if (b.stage) b.pts += 2 * RESETS;
                if (b.stage == 0 && gold >= 1000) { gold -= 1000; b.stage = 1; b.pts = 4; b.value = 1; if (h) chores += 30; }
                if (b.stage == 1 && b.pts >= 10 && gold >= 10000) { gold -= 10000; b.pts -= 10; b.stage = 2; }
                // a lodger needs four rooms: 10 points, a bigger plot and a level of value each
                while (b.stage == 2 && lodger && b.rooms < 4 && b.pts >= 10 && gold >= 2000 * b.rooms) { gold -= 2000 * b.rooms++; b.pts -= 10; }
                if (b.stage == 2 && b.value < 75 && !(lodger && b.rooms < 4)) {
                    double up = std::min({std::floor(b.pts), std::floor(gold * (urgent ? 1 : .1) / 1000), 75 - b.value});
                    if (up > 0) { b.value += up; b.pts -= up; gold -= 1000 * up; }
                }
                if (urgent && b.stage < 2) reserved += 10000;
            }
            house = homes[0].value;
            if (homes[0].stage == 2) rest = .95 * std::min(.75, house / 100) * maxE;
            helpersDay(day);
            double purse = gold;
            buyGear(); flow(F_GEAR, gold - purse);
            double today = maxE + rest, energy = today + bank;
            bank = 0;
            if (opt.jobs && level < x[o_ju] && energy >= 35) {
                double g = 7 * 120 * level * .9;
                gold += g; incomeDay += g; xp += 7 * 4.5 * level; energy -= 35; spent += 35;
                levelUps();
            }
            double f = knot(o_f);
            purse = gold;
            train(energy * (1 - f)); flow(F_TRAIN, gold - purse);
            // energy that could not be trained for lack of gold goes to the arena as well
            double arena = energy * f + bank * .8; bank *= .2;
            preyName.clear(); cached.m = -1;
            for (int b = 0; b < RESETS; b++) fightBlock(arena / RESETS);
            if (preyName.empty()) bank += arena;
            levelUps();
            if (opt.goalLevel && level >= opt.goalLevel) { res.days = day + 1 - xp / xpNeeded(level) * .5; res.startDay = day + 1; { res.debt = debt; return res; } }
            // Guardian
            Fighter g = blessed();
            double p = maps >= 19.99 && !opt.goalLevel ? guardianChance(g) : 0;
            chanceNow = p;
            if (opt.log) {
                DayLog l;
                l.day = day + 1; l.level = level; for (int i = 0; i < NSTAT; i++) l.stat[i] = base[i];
                l.magic = magic; l.miss = miss; l.gold = gold; l.income = incomeDay; l.energy = today; l.fight = f; l.chance = p;
                l.spell = spell >= 0 ? data.spells[spell].level : 0; l.staff = staff >= 0 ? data.staffs[staff].level : gear;
                l.guard = guard >= 0 ? data.spells[guard].level : 0;
                l.prey = preyName; l.maps = maps; l.house = house;
                for (int i = 0; i < 2; i++) l.helper[i] = diary[i];
                res.log.push_back(l);
            }
            if (p > 1e-4) {
                double n = attemptsPerDay();
                double t = day + 1 + 1 / (n * p);
                if (t < res.days) { res.days = t; res.startDay = day + 1; res.chance = p; res.perDay = n; res.at = g; }
                if (day + 1 > res.days) break;
            }
        }
        if (res.days > 1e8) {  // never strong enough: grade by how close the build came
            if (opt.goalLevel) { res.days = opt.maxDays + 3 * (opt.goalLevel - level - std::min(1.0, xp / xpNeeded(level))); { res.debt = debt; return res; } }
            Fighter g = blessed();
            double lack = std::max(0.0, 20 - maps) * 20 + std::max(0.0, 96 - g.dodge(5000)) + std::max(0.0, 9500 - g.base() * (st.cls == MAGE ? 1 : 1.5) - (g.staff ? 10 : 5) * level) + std::max(0, 100 - level) * 10;
            res.days = opt.maxDays + 20 + lack / 20;
        }
        { res.debt = debt; return res; }
    }
};
