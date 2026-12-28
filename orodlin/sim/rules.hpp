// Rules of Orodlin that do not depend on a fight: levels, prices, races, classes, spells.
#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <string>
#include <vector>

struct Rng {
    uint64_t s[2];
    explicit Rng(uint64_t seed = 1) { s[0] = seed * 0x9E3779B97F4A7C15ull + 1; s[1] = s[0] ^ 0xD1B54A32D192ED03ull; for (int i = 0; i < 8; i++) next(); }
    uint64_t next() { uint64_t a = s[0], b = s[1]; s[0] = b; a ^= a << 23; s[1] = a ^ b ^ (a >> 17) ^ (b >> 26); return s[1] + b; }
    double u() { return (next() >> 11) * 0x1.0p-53; }
    int in(int a, int b) { return b <= a ? a : a + int((__uint128_t(next()) * uint64_t(b - a + 1)) >> 64); }   // rand(a, b)
};

enum Stat { STR, AGI, SPD, END, INT, WIS, NSTAT };
enum Race { HUMAN, ELF, DWARF, HOBBIT, LIZARD, GNOME, NRACE };
enum Class { WARRIOR, BARBARIAN, MAGE, THIEF, ARTISAN, NCLASS };
inline const char* RACE[] = {"human", "elf", "dwarf", "hobbit", "lizardman", "gnome"};
inline const char* CLASS[] = {"warrior", "barbarian", "mage", "thief", "artisan"};
inline const char* STAT[] = {"str", "agi", "spd", "end", "int", "wis"};

// Stat points per ability point (class/player.php, ap.php).
inline double perAp(int race, int cls, int stat) {
    static const double R[NRACE][NSTAT] = {{2.5, 2.5, 2.5, 2.5, 2.5, 2.5}, {2, 2.8, 2.9, 2, 2.6, 2.7}, {3, 2.3, 2.1, 2.8, 2.3, 2.5},
                                           {2, 2.8, 2.3, 2.5, 2.5, 3},     {2.8, 2.6, 2.7, 2.3, 2.3, 2.3}, {2.1, 2.5, 2.1, 2.5, 2.9, 2.3}};
    double v = R[race][stat];
    if (cls == WARRIOR) v += stat == END ? .15 : stat == WIS ? -.15 : 0;
    if (cls == BARBARIAN) v += stat == STR ? .15 : stat == INT ? -.15 : 0;
    if (cls == THIEF) v += stat == AGI ? .15 : stat == END ? -.15 : 0;
    if (cls == MAGE) v += stat == INT ? .15 : stat == STR ? -.15 : 0;
    return v;
}
inline int hpPerLevel(int race, int cls) {
    static const int R[] = {9, 8, 11, 7, 10, 7}, C[] = {1, 2, -2, 0, -1};
    return R[race] + C[cls];
}
inline double expNeeded(int level) { return std::round(double(level) * level * std::log(std::exp(1.) + (level - 1) / 100.) * 50); }
inline int apGain(int level) { return 10 + int(.35 * level); }       // for leaving this level

// Battle (B) and protection (O) spells share levels, prices and power.
struct Spell { int level; double obr; double price; };
inline const std::vector<Spell> SPELLS = {
    {1, 1.0, 500}, {5, 1.05, 1500}, {10, 1.1, 3000}, {15, 1.15, 6000}, {20, 1.2, 10000}, {25, 1.25, 15000}, {30, 1.3, 50000}, {35, 1.35, 100000},
    {40, 1.4, 200000}, {45, 1.45, 450000}, {50, 1.5, 1e6}, {55, 1.55, 1.5e6}, {60, 1.6, 2e6}, {65, 1.65, 2.5e6}, {70, 1.7, 3e6}, {75, 1.75, 3.5e6},
    {80, 1.8, 5e6}, {85, 1.85, 6.2e6}, {90, 1.9, 7.3e6}, {95, 1.95, 8.5e6}, {100, 2.0, 1e7}};
struct Staff { int level; double price; };
inline const std::vector<Staff> STAFFS = {{1, 1000}, {20, 50000}, {40, 150000}, {60, 450000}, {80, 1e6}, {100, 5e6}};
inline const int CAPE_BONUS[] = {10, 20, 50, 100, 150, 200};          // same levels and prices as the staffs

struct Monster { int id, level, hp; double agi, str, spd, end; int exp1, exp2, gold1, gold2, town; };
inline const std::vector<Monster> MONSTERS = {
#include "monsters.inc"
};
inline const Monster& monster(int id) { for (auto& m : MONSTERS) if (m.id == id) return m; return MONSTERS[0]; }
