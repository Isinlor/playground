// arena: the best experience per energy of a level 1-20 mage in the arena, used for the fallback in world.hpp.
#include "fight.hpp"
#include <cstdio>
int main() {
  for (int L : {1,2,3,4,5,6,8,10,15,20}) {
    Fighter f; f.cls = MAGE; f.level = L; double ap = 10; for (int i = 1; i < L; i++) ap += apGain(i);
    double w[6] = {0, .1, .1, .15, 1.9, 1}, s = 3.25; for (int i = 0; i < 6; i++) f.st[i] = 3 + ap * w[i] / s * perAp(HOBBIT, MAGE, i);
    f.maxHp = 15 + hpPerLevel(HOBBIT, MAGE) * (L - 1); f.bLevel = f.oLevel = 1; for (auto& k : SPELLS) if (k.level <= L) f.bLevel = f.oLevel = k.level, f.bObr = f.oObr = k.obr;
    double mana = f.st[INT] + f.st[WIS], best = 0; char t[200] = "";
    for (auto& m : MONSTERS) { if (m.town == 2 || m.level > L * 3 + 6) continue;
      for (int n : {1, 2, 3, 5}) for (Style st : {QUICK, CAST}) { Rng r(m.id * 31 + n); double e = 0, mn = 0, g = 0, w = 0, en = n * (1 + m.level / 5.); const int N = 400;
        for (int i = 0; i < N; i++) { auto o = st == QUICK ? fastFight(f, m, n, f.maxHp, mana, r) : turnFight(f, m, n, st, f.maxHp, mana, true, r); e += o.exp; mn += o.mana; g += o.gold; w += o.won; }
        double R = e / N / (en + mn / N / (50. * L)); if (R > best) { best = R; snprintf(t, sizeof t, "monster level %d x%d %s win %.2f gold/en %.0f", m.level, n, st == QUICK ? "quick" : "turns", w / N, g / N / en); } } }
    printf("L%2d %.1f exp/energy  %s\n", L, best, t);
  }
}
