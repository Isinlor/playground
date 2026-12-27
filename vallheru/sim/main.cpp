// Command line front end: run, compare and optimise strategies. See ../README.md.
#include "world.hpp"
#include <atomic>
#include <chrono>
#include <functional>
#include <iostream>
#include <mutex>
#include <thread>

static Data DATA;
static int THREADS = std::max(1u, std::thread::hardware_concurrency());

static void parallelFor(int n, const std::function<void(int)>& f) {
    std::atomic<int> next{0};
    std::vector<std::thread> pool;
    for (int t = 0; t < THREADS; t++) pool.emplace_back([&] { for (int i; (i = next++) < n;) f(i); });
    for (auto& t : pool) t.join();
}

struct Args {
    std::map<std::string, std::string> kv;
    std::vector<std::string> pos;
    Args(int c, char** v) {
        for (int i = 1; i < c; i++) {
            std::string a = v[i];
            if (a.rfind("--", 0) == 0) {
                std::string k = a.substr(2);
                if (i + 1 < c && std::string(v[i + 1]).rfind("--", 0) != 0) kv[k] = v[++i]; else kv[k] = "1";
            } else pos.push_back(a);
        }
    }
    double num(const std::string& k, double d) const { auto i = kv.find(k); return i == kv.end() ? d : atof(i->second.c_str()); }
    std::string str(const std::string& k, const std::string& d) const { auto i = kv.find(k); return i == kv.end() ? d : i->second; }
    bool has(const std::string& k) const { return kv.count(k) > 0; }
};
static Options options(const Args& a) {
    Options o;
    o.maxDays = int(a.num("max-days", o.maxDays));
    o.spar = !a.has("no-spar"); o.jobs = !a.has("no-jobs"); o.house = !a.has("no-house"); o.goalLevel = int(a.num("goal-level", 0)); o.stochastic = a.has("roll"); o.ledger = a.has("ledger"); o.escape = !a.has("no-escape");
    std::string city = a.str("city", "R");  // living in one city saves the caravans and costs 0.2 days of worse prey
    o.city = city == "any" ? 0 : city[0];
    return o;
}
static void overrides(Strategy& s, const Args& a) {
    if (a.has("race")) s.race = Strategy::lookup(a.str("race", ""), RACE_NAME, NRACE);
    if (a.has("class")) s.cls = Strategy::lookup(a.str("class", ""), CLASS_NAME, NCLASS);
    if (a.has("helpers")) {
        std::stringstream ss(a.str("helpers", "")); std::string v;
        for (int i = 0; i < 2 && std::getline(ss, v, ','); i++) s.helper[i] = Strategy::lookup(v, HELPER_NAME, NHELPER);
    }
    if (a.has("set")) {  // --set "name=v1 v2;name2=v"
        std::stringstream ss(a.str("set", "")); std::string item;
        while (std::getline(ss, item, ';')) {
            size_t eq = item.find('=');
            std::string k = item.substr(0, eq);
            int o = Strategy::offset(k), n = 0, i = 0;
            if (o < 0) throw std::runtime_error("unknown parameter " + k);
            for (auto& p : PARAMS) if (k == p.name) n = p.count;
            std::string values = item.substr(eq + 1);  // separated by commas or, as in the files, by spaces
            for (char& c : values) if (c == ',') c = ' ';
            std::stringstream vs(values); double v;
            while (vs >> v) { if (i == n) throw std::runtime_error("too many values for " + k); s.x[o + i++] = v; }
            if (!vs.eof() || !i) throw std::runtime_error("cannot read the value of " + k);
            for (; i > 0 && i < n; i++) s.x[o + i] = s.x[o + i - 1];
        }
    }
}

// What the optimizer minimizes: the average, or with --risk R the days d for which exp(d/R) is average. A smaller R
// cares more about the unlucky games: with 10, one game 23 days slower than the rest weighs as much as ten others.
static double RISK = 0;
static double summary(const std::vector<double>& d) {
    double t = 0;
    for (double v : d) t += RISK > 0 ? std::exp((v - 100) / RISK) : v;
    return RISK > 0 ? 100 + RISK * std::log(t / d.size()) : t / d.size();
}
static double fitness(const Strategy& s, const Options& o, int seeds, uint64_t first) {
    std::vector<double> d(seeds);
    for (int i = 0; i < seeds; i++) d[i] = World(DATA, s, o, first + i).run().days;
    return summary(d);
}

// ---------------------------------------------------------------- CMA-ES on [0,1]^n
struct Cma {
    int n, lam, mu; double sigma, cc, cs, c1, cmu, damps, chi, mueff;
    std::vector<double> w, mean, pc, ps, D; std::vector<std::vector<double>> C, B;
    Rng rng; int gen = 0;
    Cma(std::vector<double> m, double s, int lambda, uint64_t seed) : n(m.size()), lam(lambda), mu(lambda / 2), sigma(s), mean(m), rng(seed) {
        double sw = 0, sq = 0;
        for (int i = 0; i < mu; i++) { w.push_back(std::log(mu + .5) - std::log(i + 1.)); sw += w[i]; }
        for (auto& v : w) { v /= sw; sq += v * v; }
        mueff = 1 / sq;
        cc = (4 + mueff / n) / (n + 4 + 2 * mueff / n); cs = (mueff + 2) / (n + mueff + 5);
        c1 = 2 / ((n + 1.3) * (n + 1.3) + mueff);
        cmu = std::min(1 - c1, 2 * (mueff - 2 + 1 / mueff) / ((n + 2.) * (n + 2.) + mueff));
        damps = 1 + 2 * std::max(0., std::sqrt((mueff - 1) / (n + 1)) - 1) + cs;
        chi = std::sqrt(double(n)) * (1 - 1. / (4 * n) + 1. / (21. * n * n));
        pc.assign(n, 0); ps.assign(n, 0); D.assign(n, 1);
        C.assign(n, std::vector<double>(n, 0)); for (int i = 0; i < n; i++) C[i][i] = 1; B = C;
    }
    void eigen() {  // cyclic Jacobi
        auto A = C; B.assign(n, std::vector<double>(n, 0)); for (int i = 0; i < n; i++) B[i][i] = 1;
        for (int sweep = 0; sweep < 12; sweep++) {
            double off = 0; for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) off += A[i][j] * A[i][j];
            if (off < 1e-16) break;
            for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) {
                if (std::fabs(A[p][q]) < 1e-14) continue;
                double th = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = (th >= 0 ? 1 : -1) / (std::fabs(th) + std::sqrt(th * th + 1));
                double c = 1 / std::sqrt(t * t + 1), s = t * c;
                for (int k = 0; k < n; k++) { double a = A[k][p], b = A[k][q]; A[k][p] = c * a - s * b; A[k][q] = s * a + c * b; }
                for (int k = 0; k < n; k++) { double a = A[p][k], b = A[q][k]; A[p][k] = c * a - s * b; A[q][k] = s * a + c * b; }
                for (int k = 0; k < n; k++) { double a = B[k][p], b = B[k][q]; B[k][p] = c * a - s * b; B[k][q] = s * a + c * b; }
            }
        }
        for (int i = 0; i < n; i++) D[i] = std::sqrt(std::max(1e-14, A[i][i]));
    }
    std::vector<std::vector<double>> ask() {
        std::vector<std::vector<double>> X(lam, std::vector<double>(n));
        std::vector<double> z(n);
        for (auto& x : X) {
            for (int i = 0; i < n; i++) z[i] = D[i] * rng.gauss();
            for (int i = 0; i < n; i++) { double y = 0; for (int j = 0; j < n; j++) y += B[i][j] * z[j]; x[i] = mean[i] + sigma * y; }
        }
        return X;
    }
    void tell(const std::vector<std::vector<double>>& X, const std::vector<double>& f) {
        std::vector<int> id(lam); for (int i = 0; i < lam; i++) id[i] = i;
        std::sort(id.begin(), id.end(), [&](int a, int b) { return f[a] < f[b]; });
        auto old = mean;
        for (int i = 0; i < n; i++) { mean[i] = 0; for (int k = 0; k < mu; k++) mean[i] += w[k] * X[id[k]][i]; }
        std::vector<double> y(n), t(n);
        for (int i = 0; i < n; i++) y[i] = (mean[i] - old[i]) / sigma;
        for (int j = 0; j < n; j++) { t[j] = 0; for (int i = 0; i < n; i++) t[j] += B[i][j] * y[i]; t[j] /= D[j]; }
        double norm = 0, a = std::sqrt(cs * (2 - cs) * mueff);
        for (int i = 0; i < n; i++) { double v = 0; for (int j = 0; j < n; j++) v += B[i][j] * t[j]; ps[i] = (1 - cs) * ps[i] + a * v; norm += ps[i] * ps[i]; }
        norm = std::sqrt(norm); gen++;
        bool h = norm / std::sqrt(1 - std::pow(1 - cs, 2. * gen)) / chi < 1.4 + 2. / (n + 1);
        double b = std::sqrt(cc * (2 - cc) * mueff);
        for (int i = 0; i < n; i++) pc[i] = (1 - cc) * pc[i] + (h ? b * y[i] : 0);
        for (int i = 0; i < n; i++) for (int j = 0; j <= i; j++) {
            double v = (1 - c1 - cmu) * C[i][j] + c1 * (pc[i] * pc[j] + (h ? 0 : cc * (2 - cc) * C[i][j]));
            for (int k = 0; k < mu; k++) v += cmu * w[k] * (X[id[k]][i] - old[i]) * (X[id[k]][j] - old[j]) / (sigma * sigma);
            C[i][j] = C[j][i] = v;
        }
        sigma *= std::exp(std::min(1.0, (cs / damps) * (norm / chi - 1)));
        sigma = std::min(sigma, 0.5);
        if (gen % std::max(1, int(1 / (c1 + cmu) / n / 10)) == 0) eigen();
    }
};

static Strategy decode(Strategy s, const std::vector<double>& u, double* penalty) {
    double pen = 0;
    for (size_t i = 0; i < u.size(); i++) {
        double v = std::max(0.0, std::min(1.0, u[i]));
        pen += (u[i] - v) * (u[i] - v);
        auto b = Strategy::bounds(i);
        s.x[i] = b.first + v * (b.second - b.first);
    }
    if (penalty) *penalty = pen;
    return s;
}
static std::vector<double> encode(const Strategy& s) {
    std::vector<double> u;
    for (size_t i = 0; i < s.x.size(); i++) { auto b = Strategy::bounds(i); u.push_back((s.x[i] - b.first) / (b.second - b.first)); }
    return u;
}
// Every generation plays its candidates on the same few seeds and the next generation on new ones;
// the search centre and the best candidate are then judged on a fixed set of validation seeds.
static Strategy optimise(Strategy s, const Options& o, double seconds, int seeds, double sigma, uint64_t seed, bool quiet, double* score) {
    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
    // A plan is kept when it beats the best one on V seeds; the first few of them weed out hopeless ones.
    // The seeds differ from run to run, so that a plan does not live on having been lucky with one set.
    const int V = 400, QUICK = 48;
    std::atomic<long> sims{0};
    auto validate = [&](const Strategy& c, int V) {
        std::vector<double> d(V);
        parallelFor(V, [&](int i) { d[i] = World(DATA, c, o, 900000 + 1000 * seed + i).run().days; });
        sims += V;
        return summary(d);
    };
    Strategy best = s; double bestF = validate(s, V), bestQ = validate(s, QUICK), lastPrint = 0;
    int restart = 0; uint64_t next = seed * 1000;
    while (elapsed() < seconds) {
        Cma es(encode(best), sigma / (1 + restart), 24 + 12 * restart, seed + restart);
        double stuckAt = bestF; int stuck = 0;
        while (elapsed() < seconds && es.sigma > 2e-4 && stuck < 25) {
            auto X = es.ask(); std::vector<double> f(X.size()); std::vector<Strategy> S(X.size());
            uint64_t first = next; next += seeds;
            parallelFor(X.size(), [&](int i) { double p; S[i] = decode(s, X[i], &p); f[i] = fitness(S[i], o, seeds, first) + 20 * p; });
            sims += X.size() * seeds;
            es.tell(X, f);
            if (es.gen % 8 == 0) {
                Strategy c[2] = {decode(s, es.mean, nullptr), S[std::min_element(f.begin(), f.end()) - f.begin()]};
                for (auto& q : c) {
                    double v = validate(q, QUICK);
                    if (v > bestQ + 1) continue;
                    double w = validate(q, V);
                    if (w < bestF) { bestF = w; bestQ = v; best = q; }
                }
                if (bestF < stuckAt - .02) { stuckAt = bestF; stuck = 0; } else stuck++;
            }
            if (!quiet && elapsed() - lastPrint > 5) {
                lastPrint = elapsed();
                printf("  %5.0fs  gen %4d  best %7.2f days  sigma %.3f  %.0f games/s\n", elapsed(), es.gen, bestF, es.sigma, sims / elapsed());
                fflush(stdout);
            }
        }
        restart++;
    }
    if (score) *score = bestF;
    return best;
}

static void printLog(const SimResult& r, const Strategy& s, int every) {
    printf("main: %s %s, helpers: %s + %s\n", RACE_NAME[s.race], CLASS_NAME[s.cls], HELPER_NAME[s.helper[0]], HELPER_NAME[s.helper[1]]);
    printf("%4s %4s %5s %5s %5s %4s %4s %5s %5s | %6s %5s %5s | %8s %9s | %-16s | %4s %5s  %-38s | %s\n", "day", "lvl", "agi", s.cls == MAGE ? "int" : "str", "wis", "spd", "con",
           "skill", "dodge", "energy", "arena", "house", "income", "gold", "spell/ward/staff", "maps", "win%", "arena opponent", "helpers (share of their energy)");
    for (size_t i = 0; i < r.log.size(); i++) {
        auto& l = r.log[i];
        if (i % every && i + 1 != r.log.size() && l.day != r.startDay) continue;
        char gear[32]; snprintf(gear, 32, "%d/%d/%d", l.spell, l.guard, l.staff);
        size_t wide = 0; for (unsigned char c : l.prey) wide += (c & 0xC0) == 0x80;  // UTF-8 continuation bytes
        printf("%4.0f %4d %5.0f %5.0f %5.0f %4.0f %4.0f %5.1f %5.1f | %6.0f %5.2f %5.0f | %8.0f %9.0f | %-16s | %4.0f %5.1f  %-*s | %s; %s\n", l.day, l.level, l.stat[AGI], l.stat[s.cls == MAGE ? INT : STR],
               l.stat[WIS], l.stat[SPD], l.stat[CON], l.magic, l.miss, l.energy, l.fight, l.house, l.income, l.gold, gear, l.maps, l.chance * 100, int(38 + wide), l.prey.c_str(), l.helper[0].c_str(), l.helper[1].c_str());
    }
}

// Decision service for engine/play.py: one line "key=value ..." with the state of the real game in, one line of
// JSON with the plan's decisions for that state out. The rules are the ones the simulator itself uses.
static void advise(const Strategy& s, Options o) {
    std::string line;
    while (std::getline(std::cin, line)) {
        std::map<std::string, double> v;
        std::stringstream ss(line);
        std::string item;
        while (ss >> item) { size_t eq = item.find('='); if (eq != std::string::npos) v[item.substr(0, eq)] = atof(item.c_str() + eq + 1); }
        auto get = [&](const char* k, double d) { auto it = v.find(k); return it == v.end() ? d : it->second; };
        o.city = char(get("city", 0));
        World w(DATA, s, o, 1);
        w.level = int(get("level", 1)); w.xp = get("xp", 0); w.magic = get("magic", .01); w.miss = get("miss", .01);
        const char* names[NSTAT] = {"agi", "str", "int", "wis", "spd", "con"};
        for (int i = 0; i < NSTAT; i++) w.base[i] = get(names[i], 3);
        w.maxE = get("max_energy", 70); w.maxHp = get("max_hp", 15); w.spent = get("spent", 0); w.gold = get("gold", 0); w.today_ = int(get("day", 0));
        auto owned = [&](double lv, auto& table) { int k = -1; for (int i = 0; i < int(table.size()); i++) if (table[i].level <= lv) k = i; return k; };
        w.spell = owned(get("spell", 0), DATA.spells); w.guard = owned(get("guard", 0), DATA.spells); w.staff = owned(get("staff", 0), DATA.staffs);
        double tw[5] = {w.knot(w.o_ta), w.knot(w.o_td), w.phase(w.o_ts), w.phase(w.o_tc), w.knot(w.o_tw)};
        double aw[5] = {w.phase(w.o_apA), w.phase(w.o_apD), w.phase(w.o_apS), w.phase(w.o_apC), w.phase(w.o_apW)};
        printf("{\"fight\": %g, \"train\": [%g, %g, %g, %g, %g], \"ap\": [%g, %g, %g, %g, %g]", w.knot(w.o_f), tw[0], tw[1], tw[2], tw[3], tw[4], aw[0], aw[1], aw[2], aw[3], aw[4]);
        double block = get("block", 0), mana = get("mana", w.base[INT] + w.base[WIS]);
        if (block > 0) {
            World::Prey p = w.choose(mana);
            if (p.m >= 0 && p.gold < 0 && -p.gold * block / p.energy > w.gold) { w.mustEarn = true; p = w.choose(mana); }
            if (p.m >= 0) printf(", \"prey\": {\"id\": %d, \"level\": %d, \"city\": \"%c\", \"number\": %d, \"spell\": %d, \"energy\": %g, \"mana\": %g, \"gold\": %g, \"xp\": %g, \"win\": %g, \"score\": %g}", DATA.monsters[p.m].id,
                                 DATA.monsters[p.m].level, DATA.monsters[p.m].city, p.r, p.f.spell, p.energy, p.mana, p.gold, p.xp, p.win, w.score(p));
            if (int H = int(get("victim", 0)); H > 0) {  // the score of beating a craftsman of level H
                World::Prey d; d.m = 0; d.r = 0; d.energy = 1; d.win = 1; d.xp = 7.5 * H; d.gold = -50 * H; d.skill = .01;
                printf(", \"duel\": %g", w.score(d));
            }
        }
        if (get("maps", 0) >= 20) {
            const char* pray[] = {"agility", "inteli", "wisdom"}; int k = 0; double best = -1;
            const int stat[] = {AGI, INT, WIS};
            for (int i = 0; i < 3; i++) {
                Fighter f = w.fighter(); f.stat[stat[i]] += 6 * w.level; f.mana = mana;
                double c = guardianChance(f);
                if (c > best) { best = c; k = i; }
            }
            printf(", \"guardian\": %g, \"pray\": \"%s\"", best, pray[k]);
        }
        printf("}\n"); fflush(stdout);
    }
}

int main(int argc, char** argv) try {
    Args a(argc, argv);
    std::string cmd = a.pos.empty() ? "help" : a.pos[0];
    std::string self = argv[0];
    std::string dir = a.str("data", self.substr(0, self.find_last_of('/') + 1) + "../data");
    if (a.has("threads")) THREADS = int(a.num("threads", 4));
    if (a.has("ledger")) THREADS = 1;
    RISK = a.num("risk", 0);
    if (cmd != "help") DATA.load(dir);
    Options o = options(a);
    Strategy s;
    if (a.pos.size() > 1) s.load(a.pos[1]);
    overrides(s, a);

    if (cmd == "run") {
        o.log = true;
        int seeds = int(a.num("seeds", 200));
        SimResult r = World(DATA, s, o, uint64_t(a.num("seed", 1))).run();
        printLog(r, s, int(a.num("every", 3)));
        o.log = false;
        std::vector<double> d(seeds), debts(seeds), missed(seeds);
        parallelFor(seeds, [&](int i) { SimResult q = World(DATA, s, o, 1000 + i).run(); d[i] = q.days; debts[i] = q.debt; missed[i] = q.startDay == 0; });
        int never = int(std::count(missed.begin(), missed.end(), 1.));
        std::sort(d.begin(), d.end());
        double debt = 0; for (double v : debts) debt += v / seeds;
        double m = 0; for (double v : d) m += v;
        if (r.startDay == 0) printf("\nnot strong enough for the Guardian by day %d (this seed)\n", o.maxDays);
        else printf("\nfirst attempt on day %.0f, win chance %.1f%% per attempt, %.0f attempts/day -> Guardian falls on day %.1f (this seed)\n", r.startDay, r.chance * 100, r.perDay, r.days);
        printf("%d seeds: mean %.1f days, 10%%/50%%/90%% = %.1f / %.1f / %.1f\n", seeds, m / seeds, d[seeds / 10], d[seeds / 2], d[seeds * 9 / 10]);
        if (o.ledger) {
            printf("gold a day until the first big guild payment, days");
            for (int w = 0; w < 7; w++) printf(" %9s", (std::to_string(w * 10 + 1) + "-" + std::to_string(w * 10 + 10)).c_str());
            printf("\n");
            for (int k = 0; k < NFLOW; k++) {
                printf("%49s", FLOW_NAME[k]);
                for (int w = 0; w < 7; w++) printf(" %9.0f", k == F_DAYS ? LEDGER[k][w] : LEDGER[k][w] / std::max(1.0, LEDGER[F_DAYS][w]));
                printf("\n");
            }
        }
        if (never) printf("%d of %d games did not get there by day %d; their \"days\" are only a score for the optimizer (try --max-days %d)\n", never, seeds, o.maxDays, o.maxDays * 3);
        if (debt > 20000) printf("warning: %.0f gold per game was spent without having it\n", debt);
    } else if (cmd == "optimize") {
        double score;
        int seeds = int(a.num("seeds", 6));
        Strategy b = optimise(s, o, a.num("seconds", 60), seeds, a.num("sigma", .2), uint64_t(a.num("seed", 7)), a.has("quiet"), &score);
        double check = 0; int n = 200;
        std::vector<double> d(n);
        parallelFor(n, [&](int i) { d[i] = World(DATA, b, o, 1000 + i).run().days; });
        for (double v : d) check += v / n;
        printf("%s %s + %s,%s: %.2f days on the validation seeds, %.2f days on %d fresh seeds\n", RACE_NAME[b.race], CLASS_NAME[b.cls], HELPER_NAME[b.helper[0]], HELPER_NAME[b.helper[1]], score, check, n);
        if (a.has("out")) {
            char note[128]; snprintf(note, 128, "optimised: %.1f days on fresh seeds", check);
            b.save(a.str("out", ""), note);
        }
    } else if (cmd == "sweep") {  // every race for the chosen class, equal time each
        double each = a.num("seconds", 20);
        for (int r = 0; r < NRACE; r++) for (int c = 0; c < NCLASS; c++) {
            if (a.has("class") && c != s.cls) continue;
            Strategy t = s; t.race = r; t.cls = c; double score;
            Strategy b = optimise(t, o, each, 4, a.num("sigma", .2), 7, true, &score);
            double days = fitness(b, o, 200, 1000);
            printf("%-10s %-10s %7.1f days%s\n", RACE_NAME[r], CLASS_NAME[c], days, days > o.maxDays ? "  (a score: not there by --max-days)" : "");
            fflush(stdout);
            if (a.has("out")) b.save(a.str("out", "") + "/" + RACE_NAME[r] + "_" + CLASS_NAME[c] + ".txt", "sweep");
        }
    } else if (cmd == "verify") {  // every arena fight and Guardian attempt rolled
        int n = int(a.num("seeds", 400));
        std::vector<double> d(n), g(n);
        Options so = o; so.stochastic = true;
        parallelFor(n, [&](int i) { d[i] = World(DATA, s, so, 5000 + i).run().days; g[i] = World(DATA, s, o, 5000 + i).run().days; });
        double m = 0, k = 0; for (int i = 0; i < n; i++) { m += d[i] / n; k += g[i] / n; }
        std::sort(d.begin(), d.end());
        printf("fast mode mean %.2f days; every fight rolled: mean %.2f days, 10%%/50%%/90%%/95%%/99%% = %.1f / %.1f / %.1f / %.1f / %.1f (%d games)\n", k, m, d[n / 10], d[n / 2], d[n * 9 / 10], d[n * 19 / 20], d[n * 99 / 100], n);
        SimResult r = World(DATA, s, o, 5000).run();
        int wins = 0, N = 200000; Rng rng(3);
        for (int i = 0; i < N; i++) wins += guardianFight(r.at, rng).win;
        printf("Guardian at the start of the attempts: formula %.2f%%, %d rolled fights %.2f%%\n", r.chance * 100, N, 100. * wins / N);
    } else if (cmd == "arena" || cmd == "guardian") {
        Fighter f;
        f.cls = Strategy::lookup(a.str("class", "mage"), CLASS_NAME, NCLASS);
        f.level = int(a.num("level", 50));
        f.stat[AGI] = a.num("agi", 500); f.stat[STR] = a.num("str", 3); f.stat[INT] = a.num("int", 500); f.stat[WIS] = a.num("wis", 3);
        f.stat[SPD] = a.num("spd", 50); f.stat[CON] = a.num("con", 30);
        f.skill = a.num("skill", 30); f.miss = a.num("miss", 5); f.hp = a.num("hp", 150); f.mana = a.num("mana", f.stat[INT] + f.stat[WIS]);
        f.spell = int(a.num("spell", 30)); for (auto& sp : DATA.spells) if (sp.level <= f.spell) f.power = sp.power;
        f.guard = int(a.num("guard", 0)); for (auto& sp : DATA.spells) if (sp.level <= f.guard) f.gpower = sp.power;
        f.staff = int(a.num("staff", 0)); f.w1 = a.num("w1", 0); f.w1lev = int(a.num("w1lev", f.w1)); f.w2 = a.num("w2", 0); f.w2lev = int(a.num("w2lev", f.w2));
        f.armor = a.num("armor", 0); f.block = int(a.num("block", 0));
        int N = int(a.num("n", 20000)); Rng rng(11);
        if (cmd == "guardian") {
            int w = 0; double c = 0; for (int i = 0; i < N; i++) { auto r = guardianFight(f, rng); w += r.win; c += r.casts; }
            printf("win chance: rolled %.3f%%, formula %.3f%%, attacks per fight %.1f\n", 100. * w / N, 100 * guardianChance(f), c / N);
        } else {
            int only = int(a.num("monster", 0));
            if (!a.has("quiet")) printf("%-34s %3s | %6s %6s %6s %6s %7s | %6s %6s %6s %6s %7s\n", "monster", "x", "win", "dead", "hits", "mana", "dodge+", "win~", "dead~", "hits~", "mana~", "dodge+~");
            for (auto& m : DATA.monsters) {
                if (only ? m.id != only : (m.level < a.num("from", 1) || m.level > a.num("to", 300))) continue;
                for (int r : {1, 3, 5, 10}) {
                    if (a.has("razy") && r != 1) break;
                    int rr = a.has("razy") ? int(a.num("razy", 1)) : r;
                    double w = 0, d = 0, h = 0, mana = 0, dg = 0;
                    for (int i = 0; i < N; i++) { auto q = arenaFight(f, m, rr, rng); w += q.win; d += q.dead; h += q.hits; mana += q.mana; dg += dodgeGain(int(q.dodges)); }
                    ArenaEstimate e = arenaEstimate(f, m, rr);
                    printf("%-34s %3d | %6.3f %6.3f %6.2f %6.1f %7.3f | %6.3f %6.3f %6.2f %6.1f %7.3f\n", (m.name + " L" + std::to_string(m.level)).c_str(), rr, w / N, d / N, h / N, mana / N, dg / N, e.win, e.dead, e.hits, f.mage() ? e.casts * f.manaCost() + e.taken * f.guardCost() : 0.0, double(dodgeGain(e.dodges)));
                }
            }
        }
    } else if (cmd == "spar") {  // dodge points (x0.01) per sparring fight
        printf("%.3f\n", World::sparGain(a.num("speed", 9), a.num("cond", 75), a.num("main-speed", 3), a.num("main-cond", 100)));
    } else if (cmd == "price") {  // mean price of meteorite after so many daily resets
        printf("%.1f\n", World::meteorPrice(int(a.num("day", 5))));
    } else if (cmd == "advise") {
        advise(s, o);
    } else if (cmd == "bench") {
        auto t0 = std::chrono::steady_clock::now(); int n = int(a.num("n", 2000));
        std::atomic<long> days{0};
        parallelFor(n, [&](int i) { days += long(World(DATA, s, o, i + 1).run().days); });
        double t = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("%d games (%ld game days) in %.2fs on %d threads: %.0f games/s\n", n, days.load(), t, THREADS, n / t);
    } else {
        puts("usage: vsim <command> [strategy file] [--option value]\n"
             "  run      FILE [--every 3 --seeds 200 --seed 1]     play a strategy, print the diary and the expected day; --ledger: gold by source\n"
             "  optimize FILE [--seconds 60 --seeds 6 --out NEW]   improve a strategy with CMA-ES; --risk 10: mind the slow games\n"
             "  sweep    [FILE] [--seconds 20 --class mage --out DIR]  optimise every race/class\n"
             "  verify   FILE [--seeds 400]                        roll every fight instead of using averages\n"
             "  arena    --level 50 --agi 900 --int 700 ...         arena odds against every monster\n"
             "  guardian --level 100 --agi 5100 --int 2300 ...      odds against the Guardian\n"
             "  advise   FILE                                      decisions for engine/play.py, state on stdin\n"
             "  bench    [FILE]                                     speed test\n"
             "common: --race hobbit --class mage --helpers thief,craftsman --set \"fight=0.5;helper_target=800\"\n"
             "        --no-spar --no-jobs --no-house --no-escape --max-days 150 --city R (A = Altara, R = Ardulith, any) --threads 4 --roll (roll every fight)");
    }
    return 0;
} catch (const std::exception& e) {
    fprintf(stderr, "error: %s\n", e.what());
    return 1;
}
