// casino: best play for the pirate town's blackjack, its edge, and how fast a bankroll grows.
//   casino policy          the decision table used by the bot ("cards points soft visible action")
//   casino grow [hands] [level] [bankroll] [pot]
#include "rules.hpp"
#include <cstdio>
#include <cstring>
#include <map>

static int value(int c) { int r = c % 13; return r == 0 ? 11 : r >= 10 ? 10 : r + 1; }
struct Hand { int sum = 0, aces = 0, n = 0; void add(int c) { int v = value(c); sum += v; aces += v == 11; n++; while (sum > 21 && aces) sum -= 10, aces--; } };
static int key(const Hand& p, int vis) { return std::min(p.n, 6) * 1000 + p.sum * 22 + (p.aces > 0) * 11 + vis - 1; }
struct Q { double s[3] = {0, 0, 0}; int n[3] = {0, 0, 0}; };
static std::vector<Q> table(8000);
struct Outcome1 { double win; int clicks; bool doubled; };

// One hand as casino.php deals it: both dealer cards are drawn with the player's first two; ties go to whoever has more cards.
static Outcome1 hand(Rng& r, double eps, bool learn) {
    int d[52], k = 0; for (int i = 0; i < 52; i++) d[i] = i;
    auto draw = [&] { int j = k + r.in(0, 51 - k); std::swap(d[j], d[k]); return d[k++]; };
    Hand p, o; double bet = 1; int clicks = 3, tk[12], ta[12], nt = 0; bool dbl = false; double win = 0;
    p.add(draw()); o.add(draw()); p.add(draw()); int vis = draw(); o.add(vis); vis = value(vis);
    for (;;) {
        if (p.sum == 21) { win = 1.5 * bet; break; }
        if (p.sum > 21 || o.sum == 21) { win = -bet; break; }
        int s = key(p, vis), a = 0; auto& q = table[s];
        if (r.u() < eps) a = r.in(0, 2);
        else { double b = -9; for (int i = 0; i < 3; i++) { double v = q.n[i] ? q.s[i] / q.n[i] : .5; if (v > b) b = v, a = i; } }
        tk[nt] = s; ta[nt++] = a; clicks++;
        if (a == 2) { bet = 2; dbl = true; p.add(draw()); if (p.sum == 21) { win = 1.5 * bet; break; } if (p.sum > 21) { win = -bet; break; } }
        if (a != 1) { while (o.sum < 17 && o.sum < p.sum) o.add(draw()); win = p.sum > o.sum || o.sum > 21 ? bet : p.sum == o.sum && o.n >= p.n ? bet : -bet; break; }
        p.add(draw());
    }
    if (learn) for (int i = 0; i < nt; i++) table[tk[i]].s[ta[i]] += win, table[tk[i]].n[ta[i]]++;
    return {win, clicks, dbl};
}

int main(int argc, char** argv) {
    Rng r(3); const char* cmd = argc > 1 ? argv[1] : "grow";
    for (int i = 0; i < 24000000; i++) hand(r, i < 8000000 ? .5 : .15, true);
    if (!strcmp(cmd, "policy")) {
        for (int n = 2; n <= 6; n++) for (int s = 4; s < 21; s++) for (int soft = 0; soft < 2; soft++) for (int v = 2; v <= 11; v++) {
            auto& q = table[n * 1000 + s * 22 + soft * 11 + v - 1]; if (q.n[0] + q.n[1] + q.n[2] < 300) continue;
            int a = 0; for (int i = 1; i < 3; i++) if (q.s[i] / std::max(1, q.n[i]) > q.s[a] / std::max(1, q.n[a])) a = i;
            printf("%d %d %d %d %c\n", n, s, soft, v, "sdD"[a]);
        }
        return 0;
    }
    if (!strcmp(cmd, "odds")) {                                       // hands.inc: chance, change of the bank, change of the house's pot (in stakes)
        std::map<std::pair<double, double>, long> c; const int N = 20000000;
        for (int i = 0; i < N; i++) { auto h = hand(r, 0, false); double pot = h.win < 0 ? (h.doubled ? 3 : 1) : -1 - (h.win == 1.5 ? .5 : h.win == 3 ? 1 : 0); c[{h.win, pot}]++; }
        for (auto& [k, n] : c) printf("{%.6f, %g, %g},\n", double(n) / N, k.first, k.second);
        return 0;
    }
    double m = 0, m2 = 0, c = 0, dd = 0; const int N = 6000000;
    for (int i = 0; i < N; i++) { auto h = hand(r, 0, false); m += h.win; m2 += h.win * h.win; c += h.clicks; dd += h.doubled; }
    m /= N; printf("edge %.4f per bet, sd %.3f, %.2f clicks a hand, doubled %.3f\n", m, std::sqrt(m2 / N - m * m), c / N, dd / N);
    int hands = argc > 2 ? atoi(argv[2]) : 2000; double level = argc > 3 ? atof(argv[3]) : 1, b0 = argc > 4 ? atof(argv[4]) : 30000, pot0 = argc > 5 ? atof(argv[5]) : 10000;
    for (double f : {.02, .04, .06, .1}) {
        std::vector<double> e, pots; int stuck = 0;
        for (int t = 0; t < 4000; t++) {
            double b = b0, pot = pot0; bool out = false;
            for (int i = 0; i < hands; i++) {
                double bet = std::floor(std::max(level * 1000, std::min(f * b, pot))); if (bet > b || bet > pot) { out = true; break; }
                auto h = hand(r, 0, false); if (h.doubled && b < 2 * bet) { continue; }
                b += h.win * bet; pot += (h.win < 0 ? (h.doubled ? 3 : 1) : -1) * bet - (std::fabs(h.win) == 1.5 || h.win == 3 ? .5 * bet * (h.doubled ? 2 : 1) : 0); pot = std::max(0., pot);
            }
            e.push_back(b); pots.push_back(pot); stuck += out;
        }
        std::sort(e.begin(), e.end()); std::sort(pots.begin(), pots.end());
        printf("bet %2.0f%% of the bankroll, %d hands: bankroll 5%% %.0f  median %.0f  95%% %.0f   pot median %.0f   stopped %.1f%%\n", f * 100, hands, e[200], e[2000], e[3800], pots[2000], stuck / 40.);
    }
}
