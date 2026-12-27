// Game data and closed-form rules of Vallheru at commit 2b708b1 (2012-08-18).
// Every function names the PHP file it was transcribed from.
#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

enum Stat { AGI, STR, INT, WIS, SPD, CON, NSTAT };
enum Race { HUMAN, ELF, DWARF, HOBBIT, LIZARD, GNOME, NRACE };
enum Class { MAGE, BARBARIAN, WARRIOR, NCLASS };
static const char* RACE_NAME[] = {"human", "elf", "dwarf", "hobbit", "lizardman", "gnome"};
static const char* CLASS_NAME[] = {"mage", "barbarian", "warrior"};

struct Rng {  // xoshiro256**
    uint64_t s[4];
    explicit Rng(uint64_t seed = 1) {
        for (auto& x : s) {
            seed += 0x9E3779B97F4A7C15ull;
            uint64_t z = seed;
            z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
            z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
            x = z ^ (z >> 31);
        }
    }
    static uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
    uint64_t next() {
        uint64_t r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
        s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45);
        return r;
    }
    double u() { return (next() >> 11) * 0x1.0p-53; }
    int roll(int a, int b) {  // PHP rand(a, b), both ends included
        if (b <= a) return a;
        return a + int((unsigned __int128)next() * uint64_t(b - a + 1) >> 64);
    }
    double gauss() {
        double a = u(), b = u();
        return std::sqrt(-2 * std::log(1 - a)) * std::cos(6.283185307179586 * b);
    }
};

struct Monster { int id; char city; int level; double hp, agi, str, spd, end, gold, exp; int g1, g2, e1, e2; std::string name; };
struct Spell { int level; double power, cost; };
struct Staff { int level; double cost; };

struct Data {
    std::vector<Monster> monsters;
    std::vector<Spell> spells;
    std::vector<Staff> staffs;
    static std::vector<std::vector<std::string>> csv(const std::string& path) {
        std::ifstream f(path);
        if (!f) throw std::runtime_error("cannot open " + path);
        std::vector<std::vector<std::string>> out;
        std::string line;
        std::getline(f, line);
        while (std::getline(f, line)) {
            std::vector<std::string> row;
            std::stringstream ss(line);
            std::string cell;
            while (std::getline(ss, cell, ',')) row.push_back(cell);
            if (!row.empty()) out.push_back(row);
        }
        return out;
    }
    void load(const std::string& dir) {
        for (auto& r : csv(dir + "/monsters.csv")) {
            Monster m;
            m.id = atoi(r[0].c_str()); m.city = r[1][0]; m.level = atoi(r[2].c_str());
            m.hp = atof(r[3].c_str()); m.agi = atof(r[4].c_str()); m.str = atof(r[5].c_str());
            m.spd = atof(r[6].c_str()); m.end = atof(r[7].c_str());
            m.g1 = atoi(r[8].c_str()); m.g2 = atoi(r[9].c_str()); m.e1 = atoi(r[10].c_str()); m.e2 = atoi(r[11].c_str());
            m.gold = (m.g1 + m.g2) / 2.0; m.exp = (m.e1 + m.e2) / 2.0; m.name = r[12];
            monsters.push_back(m);
        }
        for (auto& r : csv(dir + "/spells.csv")) spells.push_back({atoi(r[0].c_str()), atof(r[1].c_str()), atof(r[2].c_str())});
        for (auto& r : csv(dir + "/staffs.csv")) staffs.push_back({atoi(r[0].c_str()), atof(r[1].c_str())});
    }
};

// includes/checkexp.php: experience needed to go from level L to L+1.
inline double xpNeeded(int L) {
    static const double c[] = {50, 250, 500, 1000, 2500, 5000, 10000, 25000, 50000, 100000};
    return double(L) * L * c[std::min(9, L / 100)];
}
inline int hpPerLevel(int race) { static const int h[] = {5, 4, 6, 3, 5, 3}; return h[race]; }

// ap.php: stat gained per ability point.
inline double apGain(int race, int cls, int stat) {
    static const double t[NRACE][NSTAT] = {
        //agi  str  int wis spd  con
        {2.5, 2.5, 0, 0, 2.5, 2.5}, {3, 2, 0, 0, 3, 2}, {2, 3.5, 0, 0, 2, 3},
        {3.5, 1.5, 0, 0, 1.5, 2.5}, {2.5, 3.5, 0, 0, 3, 2.5}, {2.5, 1.5, 0, 0, 1.5, 2.5}};
    if (stat == INT || stat == WIS) {
        bool mage = cls == MAGE;
        if (race == LIZARD) return mage ? 2 : 1;
        if (race == GNOME && stat == WIS) return 2;
        return mage ? 3 : 2;
    }
    return t[race][stat];
}
// train.php: energy for one repetition (+0.06 to the stat).
inline double trainEnergy(int race, int cls, int stat) {
    static const double t[NRACE][NSTAT] = {
        {.3, .3, 0, 0, .3, .3}, {.2, .4, 0, 0, .2, .4}, {.4, .2, 0, 0, .4, .2},
        {.2, .4, 0, 0, .4, .2}, {.4, .2, 0, 0, .2, .4}, {.3, .4, 0, 0, .4, .3}};
    if (stat == INT || stat == WIS) {
        if (race == GNOME && stat == WIS) return .4;
        return cls == MAGE ? .2 : cls == WARRIOR ? .4 : .3;
    }
    return t[race][stat];
}
// Thieves and craftsmen (helpers) use the same table with 0.3 for int/wis and 2.5 per AP.
inline double helperTrainEnergy(int race, int stat) {
    if (stat == INT || stat == WIS) return (race == GNOME && stat == WIS) ? .4 : .3;
    return trainEnergy(race, BARBARIAN, stat);
}
// train.php: gold for raising a stat from a to b (price per repetition grows with the stat).
// Intelligence and wisdom are 10% cheaper when trained in Ardulith.
inline double trainGold(double a, double b, int level, int stat) {
    double g = (b * b - a * a) / 2 / 0.06 / (std::log10(double(level)) + 1);
    return (stat == INT || stat == WIS) ? 0.9 * g : g;
}
// Inverse of trainGold: how far can `gold` push a stat that is now at a?
inline double trainReach(double a, double gold, int level, int stat) {
    double k = 2 * 0.06 * (std::log10(double(level)) + 1) / ((stat == INT || stat == WIS) ? 0.9 : 1.0);
    return std::sqrt(a * a + gold * k);
}
// battle.php: experience multiplier for fighting r monsters in one walk.
inline double groupXp(int r) {
    static const auto t = [] {
        std::array<double, 21> a{};
        a[1] = 1;
        for (int k = 2; k <= 20; k++) a[k] = a[k - 1] + (std::sqrt(double(k)) + 4.5) / 5;
        return a;
    }();
    return t[r];
}
inline int energyFactor(int mlevel) { return 1 + mlevel / 20; }  // floor(1 + level/20)
// Number of 0.01 dodge-skill points for n dodges: thresholds 1,3,4,7,11,18,... (includes/funkcje.php)
inline int dodgeGain(double n) {
    int g = 0;
    double nf = 1, of = 1;
    while (true) {
        n -= nf;
        if (n < 0) return g;
        g++;
        if (nf == 1) nf = 3;
        else { double t = nf; nf += of; of = t; }
    }
}
