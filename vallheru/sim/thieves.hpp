// Thief helpers: steal shop items (includes/steal.php) and hand them to the Hunters' Guilds
// (hunters.php, includes/resets.php) that pay the full shop price.
//
// Each small reset both cities ask for 1-10 pieces of one of 75 shop items; only the copper
// variant (1 in 5) can be stolen. A theft costs one crime point (+1 per small reset per thief,
// no cap) and works when 1.1*(agility+intelligence+thievery) > rand(1, 100*item level).
// A failed thief is jailed and bailed out by a partner for 1000*level gold.
#pragma once
#include "rules.hpp"

struct ShopItem { int level; double cost; };
inline const std::vector<ShopItem>& shopItems() {  // 15 levels x (W, H, L, S at cost c; A at 2c)
    static const std::vector<ShopItem> v = [] {
        const int lv[] = {1, 3, 5, 10, 15, 20, 25, 30, 40, 50, 60, 70, 80, 90, 100};
        std::vector<ShopItem> out;
        double c = 100;
        for (int i = 0; i < 15; i++) {
            for (int k = 0; k < 5; k++) out.push_back({lv[i], k == 4 ? 2 * c : c});
            c = i == 0 ? 400 : c * 2;
        }
        return out;
    }();
    return v;
}
inline double stealChance(double S, int itemLevel) {
    double p = (1.1 * S - 1) / (100.0 * itemLevel);
    return std::max(0.0, std::min(1.0, p));
}

struct GuildMarket {
    double bank[2] = {1, 1};  // crime points of each thief (players start with 1)
    int stock[75] = {};
    // One small reset. S[i] is the thief's agility+intelligence+thievery; n = number of thieves.
    // `reserve` in [0,1]: accept a job when its gold per crime point is at least this share of
    // what the best item would pay. `purse` is the gold at hand: nobody steals without the bail money ready.
    // Returns the net gold earned.
    double reset(const double* S, double* thievery, int n, int thiefLevel, double reserve, Rng& rng, double purse = 1e18) {
        for (int i = 0; i < n; i++) bank[i] += 1;
        double gold = 0;
        auto& items = shopItems();
        for (int city = 0; city < 2; city++) {
            int it = rng.roll(0, 74), want = rng.roll(1, 10), metal = rng.roll(0, 4);
            if (metal) continue;
            double total = 0, best = 0;
            for (int i = 0; i < n; i++) { total += bank[i]; best = std::max(best, S[i]); }
            double p = stealChance(best, items[it].level);
            int need = std::max(0, want - stock[it]);
            if (p <= 0 && need) continue;
            double crimes = need / std::max(p, 1e-9);
            double fee = need * (1 - p) / std::max(p, 1e-9) * 1000 * thiefLevel;
            double trip = city ? 3000 : 0;  // the shops are in Altara: caravan to Ardulith and back, with some ransom
            double value = items[it].cost * want - fee - trip;
            double top = 0;
            for (auto& x : items) top = std::max(top, x.cost * 1.2 * stealChance(best, x.level));
            if (need && (value <= 0 || value / crimes < reserve * top || crimes > 1.3 * total || fee + trip > purse + gold)) continue;
            while (stock[it] < want && purse + gold >= 1000 * thiefLevel + 200) {
                int t = -1;
                for (int i = 0; i < n; i++) if (bank[i] >= 1 && (t < 0 || S[i] > S[t])) t = i;
                if (t < 0) break;
                bank[t] -= 1;
                if (S[t] * 1.1 - rng.roll(1, items[it].level * 100) >= 1) { stock[it]++; thievery[t] += items[it].level / 100.0; }
                else { gold -= 1000 * thiefLevel + 200; thievery[t] += 0.01; }
            }
            if (stock[it] >= want) { stock[it] -= want; gold += items[it].cost * want - trip; }
        }
        return gold;
    }
};

// Long-run income with no luck involved: serve the best-paying jobs until the crime points run out.
inline double thiefIncomeIdeal(double S, double crimesPerDay, int thiefLevel) {
    const double jobs = 12 * 0.2 / 75 * 5.5;  // stealable pieces of one item asked for per day
    struct J { double density, use, pay; };
    static thread_local std::vector<J> js;
    js.clear();
    for (auto& x : shopItems()) {
        double p = stealChance(S, x.level);
        if (p <= 0) continue;
        double pay = x.cost * p - (1 - p) * (1000 * thiefLevel + 200);
        if (pay > 0) js.push_back({pay, jobs / p, pay * jobs / p});
    }
    std::sort(js.begin(), js.end(), [](const J& a, const J& b) { return a.density > b.density; });
    double left = crimesPerDay, gold = 0;
    for (auto& j : js) {
        double f = std::min(1.0, left / j.use);
        gold += f * j.pay; left -= f * j.use;
        if (left <= 0) break;
    }
    return gold;
}
