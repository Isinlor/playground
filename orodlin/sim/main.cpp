// Command line front end: play, compare and optimise strategies. See ../README.md.
#include "world.hpp"
#include "cma.hpp"
#include <atomic>
#include <chrono>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <thread>

static int THREADS = std::max(1u, std::thread::hardware_concurrency());
static void parallelFor(int n, const std::function<void(int)>& f) {
    std::atomic<int> next{0}; std::vector<std::thread> pool;
    for (int t = 0; t < THREADS; t++) pool.emplace_back([&] { for (int i; (i = next++) < n;) f(i); });
    for (auto& t : pool) t.join();
}
struct Args {
    std::map<std::string, std::string> kv; std::vector<std::string> pos;
    Args(int c, char** v) { for (int i = 1; i < c; i++) { std::string a = v[i]; if (a.rfind("--", 0) == 0) { if (i + 1 < c && std::string(v[i + 1]).rfind("--", 0) != 0) kv[a.substr(2)] = v[i + 1], i++; else kv[a.substr(2)] = "1"; } else pos.push_back(a); } }
    double num(const std::string& k, double d) const { auto i = kv.find(k); return i == kv.end() ? d : atof(i->second.c_str()); }
    std::string str(const std::string& k, const std::string& d) const { auto i = kv.find(k); return i == kv.end() ? d : i->second; }
    bool has(const std::string& k) const { return kv.count(k) > 0; }
};
static int find(const char* const* names, int n, const std::string& s) { for (int i = 0; i < n; i++) if (s == names[i]) return i; throw std::runtime_error("unknown name: " + s); }
static void setPlayers(Strategy& s, const std::string& t) {           // "hobbit mage, human artisan, gnome artisan"
    std::istringstream in(t); std::string one; for (int i = 0; i < 3 && std::getline(in, one, ','); i++) { std::istringstream w(one); std::string a, b; w >> a >> b; s.race[i] = find(RACE, NRACE, a); s.cls[i] = find(CLASS, NCLASS, b); }
}
static std::string players(const Strategy& s) { std::string t; for (int i = 0; i < 3; i++) t += std::string(i ? ", " : "") + RACE[s.race[i]] + " " + CLASS[s.cls[i]]; return t; }
static Strategy load(const std::string& f) {
    Strategy s; if (f.empty() || f == "default") return s; std::ifstream in(f); if (!in) throw std::runtime_error("cannot read " + f);
    for (std::string l; std::getline(in, l);) { if (l.empty() || l[0] == '#') continue; auto e = l.find('='); if (e == std::string::npos) continue; std::string k = l.substr(0, l.find_last_not_of(" ", e - 1) + 1), v = l.substr(e + 1);
        if (k == "players") setPlayers(s, v); else { int i = paramIndex(k); if (i < 0) throw std::runtime_error("unknown setting " + k); s.x[i] = atof(v.c_str()); } }
    return s;
}
static void save(const std::string& f, const Strategy& s, const std::string& note) {
    std::ofstream o(f); o << "# " << note << "\nplayers = " << players(s) << "\n"; for (size_t i = 0; i < s.x.size(); i++) { char t[200]; snprintf(t, sizeof t, "%-10s = %-9.4g # %s\n", params()[i].name, s.x[i], params()[i].help); o << t; }
}
static Options options(const Args& a) { Options o; o.maxDays = int(a.num("max-days", o.maxDays)); o.firstDay = int(a.num("first-day", 1)); o.firstReset = int(a.num("first-reset", 0)); o.hands = int(a.num("hands", o.hands)); o.clickSeconds = a.num("click", o.clickSeconds); o.house = !a.has("no-house"); o.duels = !a.has("no-duels"); return o; }

static double RISK = 0;                                               // > 0: slow games count exponentially more
static double summary(const std::vector<double>& d) { double t = 0; for (double v : d) t += RISK > 0 ? std::exp((v - 100) / RISK) : v; return RISK > 0 ? 100 + RISK * std::log(t / d.size()) : t / d.size(); }
static std::vector<double> play(const Strategy& s, const Options& o, int n, uint64_t first) { std::vector<double> d(n); parallelFor(n, [&](int i) { d[i] = World(s, o, first + i).run().days; }); return d; }
static Strategy decode(Strategy s, const std::vector<double>& u, double* pen) {
    double p = 0; for (size_t i = 0; i < u.size(); i++) { double v = std::clamp(u[i], 0., 1.); p += (u[i] - v) * (u[i] - v); s.x[i] = params()[i].lo + v * (params()[i].hi - params()[i].lo); } if (pen) *pen = p; return s;
}
static std::vector<double> encode(const Strategy& s) { std::vector<double> u; for (size_t i = 0; i < s.x.size(); i++) u.push_back((s.x[i] - params()[i].lo) / (params()[i].hi - params()[i].lo)); return u; }

static Strategy optimise(Strategy s, const Options& o, double seconds, int seeds, double sigma, uint64_t seed, bool quiet, double* score) {
    auto t0 = std::chrono::steady_clock::now(); auto elapsed = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
    const int V = 160, QUICK = 32; std::atomic<long> games{0};        // judged on V fixed games; the first QUICK weed out hopeless plans
    auto judge = [&](const Strategy& c, int n) { games += n; return summary(play(c, o, n, 900000 + 1000 * seed)); };
    Strategy best = s; double bestF = judge(s, V), bestQ = judge(s, QUICK), last = 0; int restart = 0; uint64_t next = seed * 1000003;
    while (elapsed() < seconds) {
        Cma es(encode(best), sigma / (1 + restart), 24 + 8 * restart, seed + restart); int stuck = 0; double at = bestF;
        while (elapsed() < seconds && es.sigma > 5e-4 && stuck < 20) {
            auto X = es.ask(); std::vector<double> f(X.size()), pen(X.size()); std::vector<Strategy> C(X.size()); uint64_t first = next; next += seeds;
            std::vector<std::vector<double>> d(X.size(), std::vector<double>(seeds)); for (size_t i = 0; i < X.size(); i++) C[i] = decode(s, X[i], &pen[i]);
            parallelFor(int(X.size()) * seeds, [&](int k) { d[k / seeds][k % seeds] = World(C[k / seeds], o, first + k % seeds).run().days; });
            games += long(X.size()) * seeds; for (size_t i = 0; i < X.size(); i++) f[i] = summary(d[i]) + 20 * pen[i];
            es.tell(X, f);
            if (es.gen % 6 == 0) {
                Strategy c[2] = {decode(s, es.mean, nullptr), C[std::min_element(f.begin(), f.end()) - f.begin()]};
                for (auto& q : c) { double v = judge(q, QUICK); if (v > bestQ + 1) continue; double w = judge(q, V); if (w < bestF) bestF = w, bestQ = v, best = q; }
                if (bestF < at - .03) at = bestF, stuck = 0; else stuck++;
            }
            if (!quiet && elapsed() - last > 10) { last = elapsed(); printf("  %5.0fs  generation %4d  best %7.2f days  sigma %.3f  %.0f games/s\n", last, es.gen, bestF, es.sigma, games / last); fflush(stdout); }
        }
        restart++;
    }
    if (score) *score = bestF;
    return best;
}
static void report(const char* name, std::vector<double> d) {
    std::sort(d.begin(), d.end()); double m = 0; for (double v : d) m += v; auto q = [&](double p) { return d[std::min(d.size() - 1, size_t(p * d.size()))]; };
    printf("%-44s mean %6.1f   50%% %6.1f   90%% %6.1f   95%% %6.1f   99%% %6.1f   slowest %6.1f\n", name, m / d.size(), q(.5), q(.9), q(.95), q(.99), d.back());
}

void craftTest(const std::string& what, int level, double skill, int e) {
    const int n = 4000; double s[4] = {}; Strategy z; setPlayers(z, "hobbit mage, human artisan, gnome artisan");
    for (int k = 0; k < n; k++) {
        World w(z, Options(), k + 1); auto& p = w.P[2]; p.level = level; p.energy = e; p.mining = p.logging = p.jewels = skill; const double m = w.mithril, ad = w.adam, c = w.crystal, w0 = w.pine;
        if (what == "mine") w.mine(2, e), s[0] += w.mithril - m, s[1] += w.adam - ad, s[2] += w.crystal - c, s[3] += p.mining - skill;
        else if (what == "chop") w.chop(2, e), s[0] += w.pine - w0, s[1] += p.logging - skill;
        else if (what == "blanks") w.makeBlanks(e), s[0] += w.blanks, s[1] += p.jewels - skill;
        else w.blanks = 1, w.makeRing(w.ringPlan()), s[0] += w.rings.size(), s[1] += w.ring(), s[2] += p.jewels - skill, s[3] += World::PLANS[w.ringPlan()];
    }
    for (double v : s) printf("%.5g ", v / n);
    puts("");
}

// Hunting at a level that never changes: predicted experience per energy, the same played out, won and lost fights per 100 energy, monsters worth a fight.
void cycleTest(const std::vector<double>& v, int gear) {              // level agi spd end int wis magic hp
    Strategy z; setPlayers(z, "hobbit mage, human artisan, gnome artisan"); World w(z, Options(), 1); auto& p = w.P[0]; auto put = [&] {
        p.level = int(v[0]); p.st[AGI] = v[1]; p.st[SPD] = v[2]; p.st[END] = v[3]; p.st[INT] = v[4]; p.st[WIS] = v[5]; p.magic = v[6]; p.maxHp = v[7]; if (p.hp <= 0 || p.hp > p.maxHp) p.hp = p.maxHp; p.exp = 0; p.ap = 0; };
    put(); p.hp = p.maxHp; p.mana = v[4] + v[5]; p.age = 9; w.bank = 1e9; w.bLevel = w.staff = gear; for (auto& k : SPELLS) if (k.level == gear) w.obr = k.obr;
    w.stale = true; const auto h = w.hunting(); double used = 0, won = 0, lost = 0, e = 0;
    while (used < 4e5) { p.energy = 100; const double q = w.res.exp["hunting"]; const int d = w.res.deaths; w.hunt(); used += 100 - p.energy; const double g = w.res.exp["hunting"] - q; e += g; won += g > 3; lost += w.res.deaths - d; put(); }
    printf("%.6g %.6g %.4g %.4g", h.rate, e / used, won / used * 100, lost / used * 100); for (auto& y : h.prey) if (y.take) printf(" %d", y.id);
    puts("");
}

int main(int argc, char** argv) try {
    Args a(argc, argv); std::string cmd = a.pos.empty() ? "help" : a.pos[0], file = a.pos.size() > 1 ? a.pos[1] : "default";
    RISK = a.num("risk", 0); THREADS = int(a.num("threads", THREADS)); Options o = options(a);
    auto prepare = [&](Strategy s) { if (a.has("players")) setPlayers(s, a.str("players", "")); for (auto& [k, v] : a.kv) { int i = paramIndex(k); if (i >= 0) s.x[i] = atof(v.c_str()); } return s; };
    if (cmd == "run") {
        Strategy s = prepare(load(file)); o.log = true; auto r = World(s, o, uint64_t(a.num("seed", 1))).run(); std::istringstream in(r.log); int n = 0, every = int(a.num("every", 5));
        for (std::string l; std::getline(in, l); n++) if (n % every == every - 1 || l[0] == 'G') puts(l.c_str());
        printf("%s: %s after %.1f days at level %d; %d deaths (%d paid), %.1fM gold won in the casino, %.1fM left\nexperience of the mage:", players(s).c_str(), r.won ? "Guardian dead" : "NOT FINISHED", r.days, r.level, r.deaths, r.paid, r.gambled / 1e6, r.bank / 1e6);
        for (auto& [k, v] : r.exp) printf("  %s %.1fM (%.0f energy)", k.c_str(), v / 1e6, r.energy[k]);
        puts("");
    } else if (cmd == "compare") {
        int n = int(a.num("games", 400)); for (size_t i = 1; i < a.pos.size(); i++) { auto s = prepare(load(a.pos[i])); auto t0 = std::chrono::steady_clock::now(); auto d = play(s, o, n, uint64_t(a.num("seed", 1))); report(a.pos[i].c_str(), d); if (a.has("speed")) printf("  %.0f games/s\n", n / std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count()); }
    } else if (cmd == "optimize") {
        double f; Strategy s = optimise(prepare(load(file)), o, a.num("seconds", 60), int(a.num("seeds", 6)), a.num("sigma", .15), uint64_t(a.num("seed", 1)), a.has("quiet"), &f);
        char note[200]; snprintf(note, sizeof note, "%.1f days on average%s, %d casino hands a day", summary(play(s, o, 400, 1)), RISK > 0 ? " (risk weighted)" : "", o.hands);
        save(a.str("out", "optimised.txt"), s, note); printf("%-60s %s\n", players(s).c_str(), note);
    } else if (cmd == "play") {                                       // decisions for a real game, see engine/play.py
        o.log = true; Strategy s = prepare(load(file)); World w(s, o, uint64_t(a.num("seed", 1)));
        w.live = [](const std::string& c) { std::puts(c.c_str()); std::fflush(stdout); std::string l; if (!std::getline(std::cin, l)) std::exit(1); return l; };
        auto z = w.run(); std::fprintf(stderr, "%s after %.1f days at level %d\n", z.won ? "The Guardian is dead" : "Guardian NOT beaten", z.days, z.level); std::puts("end");
    } else if (cmd == "duel" || cmd == "hunt") {                      // class level str agi spd end int wis hp mana atak dodge magic, twice for a duel
        size_t k = 1; auto next = [&] { return k < a.pos.size() ? atof(a.pos[k++].c_str()) : 0.; };
        auto person = [&] { Person p; p.cls = int(next()); p.level = int(next()); for (auto& v : p.st) v = next(); p.hp = p.maxHp = next(); p.mana = next(); p.atak = next(); p.dodge = next(); p.magic = next(); p.age = 9; return p; };
        World w(Strategy(), o, 1); Person x = person(); int n = int(a.num("n", 20000));
        if (cmd == "duel") { Person y = person(); if (a.has("series")) w.trySeries(x, y, int(a.num("bow", 1)), int(a.num("series", 100)), 2000); else w.tryDuel(x, y, int(a.num("bow", 1)), a.has("fed"), 1, n); } else w.tryHunt(x, int(a.num("spell", 1)), int(a.num("staff", 0)), int(a.num("monster", 131)), n);
    } else if (cmd == "craft") {                                      // craft mine|chop|blanks|ring LEVEL SKILL ENERGY: average yields of a gnome
        craftTest(a.pos.at(1), atoi(a.pos.at(2).c_str()), atof(a.pos.at(3).c_str()), atoi(a.pos.at(4).c_str()));
    } else if (cmd == "cycle") {                                      // for engine/validate.py
        std::vector<double> v; for (size_t i = 1; i < a.pos.size(); i++) v.push_back(atof(a.pos[i].c_str()));
        cycleTest(v, int(a.num("gear", 100)));
    } else puts("run|compare|optimize FILE");
} catch (std::exception& e) { fprintf(stderr, "%s\n", e.what()); return 1; }
