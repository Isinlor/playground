// Thief helpers: steal shop items (includes/steal.php) and hand them to the Hunters' Guilds
// (hunters.php, includes/resets.php) that pay the full shop price.
//
// Each small reset both cities ask for 1-10 pieces of one of 75 shop items; only the copper
// variant (1 in 5) can be stolen. A theft costs one crime point (+1 per small reset per thief,
// no cap) and works when 1.1*(agility+intelligence+thievery) > rand(1, 100*item level).
// A failed thief is jailed. Either a partner pays the bail, 1000*level gold, or the thief escapes (jail.php) for one
// more crime point: that fails once in 20*level times, and then the jail costs another 1000*level.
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

struct Thief { double S = 0, level = 1, xp = 0, thievery = 0; int levels = 0; };  // thievery and levels: gained by reset()
struct ThiefPlan {
    double reserve;  // accept a job when its gold per crime point is at least this share of what the best item would pay
    double keep;     // with more crime points than this a caught thief escapes, otherwise a partner pays while the gold lasts
    bool escapes;    // false: never escape, wait for bail
    double gamble;   // accept a job that needs at most this many times the thefts that crime points and gold allow
};

struct GuildMarket {
    double bank[2] = {1, 1};  // crime points of each thief (players start with 1)
    int stock[75] = {};
    // One small reset for n thieves. `purse` is the gold at hand for bail. Returns the net gold earned.
    double reset(Thief* th, int n, const ThiefPlan& plan, Rng& rng, double purse = 1e18) {
        for (int i = 0; i < n; i++) if (th[i].S > 0) bank[i] += 1;
        double gold = 0;
        auto& items = shopItems();
        auto learn = [](Thief& t, double xp, double skill) {
            t.xp += xp; t.thievery += skill;
            while (t.xp >= xpNeeded(int(t.level))) { t.xp -= xpNeeded(int(t.level)); t.level++; t.levels++; }
        };
        for (int city = 0; city < 2; city++) {
            int it = rng.roll(0, 74), want = rng.roll(1, 10), metal = rng.roll(0, 4);
            if (metal) continue;
            double total = 0, best = 0, bail = 0;
            for (int i = 0; i < n; i++) if (th[i].S > 0) { total += bank[i]; best = std::max(best, th[i].S); bail = std::max(bail, 1000 * th[i].level); }
            double p = stealChance(best, items[it].level);
            int need = std::max(0, want - stock[it]);
            if (p <= 0 && need) continue;
            double crimes = need / std::max(p, 1e-9), fails = crimes - need;
            double bails = std::floor((purse + gold) / (bail + 200));
            double tries = plan.escapes ? std::min(total, (total + bails) / (2 - p)) : total;  // what crime points and gold allow
            double fee = std::max(0.0, fails - (plan.escapes ? std::max(0.0, total - crimes - plan.keep) : 0)) * bail + fails * 200;
            double trip = city ? 3000 : 0;  // the shops are in Altara: caravan to Ardulith and back, with some ransom
            double value = items[it].cost * want - fee - trip;
            double top = 0;
            for (auto& x : items) top = std::max(top, x.cost * 1.2 * stealChance(best, x.level));
            if (need && (value <= 0 || value / crimes < plan.reserve * top || crimes > plan.gamble * tries || (plan.escapes ? 0 : fee) + trip > purse + gold)) continue;
            while (stock[it] < want) {
                int t = -1;
                for (int i = 0; i < n; i++) if (th[i].S > 0 && bank[i] >= 1 && (t < 0 || th[i].S > th[t].S)) t = i;
                if (t < 0) break;
                Thief& a = th[t];
                double fine = 1000 * a.level;
                if ((bank[t] < 2 || !plan.escapes) && purse + gold < fine + 200) break;  // never sit in jail
                bank[t] -= 1;
                if (a.S * 1.1 - rng.roll(1, items[it].level * 100) >= 1) { stock[it]++; learn(a, items[it].level * 5, items[it].level / 100.0); continue; }
                learn(a, std::ceil(items[it].level / 10.0), .01);
                gold -= std::min(200.0, purse + gold);  // the lock picks are gone
                for (bool jail = true; jail;) {
                    bool rich = purse + gold >= fine;
                    if (plan.escapes && bank[t] >= 1 && (bank[t] > plan.keep || !rich)) {
                        bank[t] -= 1;
                        int top = int(std::ceil(fine / 50)), roll = rng.roll(1, top);
                        if (roll > 1 && (roll == top || a.S - roll >= 1)) { double k = roll == top ? 2 : 1; learn(a, k * 10 * a.level, k * a.level / 100); jail = false; }
                        else { learn(a, std::ceil(a.level / 10), .01); fine += 1000 * a.level; }
                    } else if (rich) { gold -= fine; jail = false; }
                    else break;  // out of gold and crime points: the next reset brings another chance to escape
                }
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
