"""Natural-number arithmetic in a proof context: sums of atoms with suc.
Arith(p, c, labs) with labs: atom -> label of ( c.H -> atom e. _om ).
norm(s) proves s = canonical form (suc^k of a right-nested sum of sorted
atoms); eq, le, lt prove ( c.H -> X = Y ), X C_ Y, X e. Y."""
from collections import Counter


def _parse(s):
    t = s.split()
    if s == "(/)":
        return ("z",)
    if s == "1o":
        return ("one",)
    if t[0] == "suc":
        return ("suc", " ".join(t[1:]))
    if t[0] == "(" and t[-1] == ")":
        d = 0
        for i, x in enumerate(t):
            if x == "(":
                d += 1
            elif x == ")":
                d -= 1
            elif x == "+o" and d == 1:
                return ("add", " ".join(t[1:i]), " ".join(t[i + 1:-1]))
    return ("atom", s)


def sumstr(atoms):
    if not atoms:
        return "(/)"
    if len(atoms) == 1:
        return atoms[0]
    return "( %s +o %s )" % (atoms[0], sumstr(atoms[1:]))


def build(k, atoms):
    s = sumstr(atoms)
    for _ in range(k):
        s = "suc " + s
    return s


class Arith:
    def __init__(self, p, c, labs):
        self.p, self.c, self.labs = p, c, dict(labs)
        self.mm, self.nm = {}, {}

    def mem(self, s):
        if s in self.mm:
            return self.mm[s]
        p, c = self.p, self.c
        k = _parse(s)
        if k[0] == "atom":
            lab = self.labs[s]
        elif k[0] == "z":
            lab = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
        elif k[0] == "one":
            lab = c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
        elif k[0] == "suc":
            lab = c.st("syl", [self.mem(k[1]), p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (k[1], s))], "%s e. _om" % s)
        else:
            lab = c.st("syl2anc", [self.mem(k[1]), self.mem(k[2]), p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (k[1], k[2], s))], "%s e. _om" % s)
        self.mm[s] = lab
        return lab

    def _eqt(self, l1, l2, a, b, d):
        return self.c.st("eqtrd", [l1, l2], "%s = %s" % (a, d))

    def norm(self, s):
        """returns (k, atoms, canon, label of ( H -> s = canon ))"""
        if s in self.nm:
            return self.nm[s]
        p, c = self.p, self.c
        k = _parse(s)
        if k[0] == "atom":
            r = (0, [s], s, c.st("eqidd", [], "%s = %s" % (s, s)))
        elif k[0] == "z":
            r = (0, [], "(/)", c.st("eqidd", [], "(/) = (/)"))
        elif k[0] == "one":
            r = (1, [], "suc (/)", c.st("a1i", [p.st("df-1o", [], "1o = suc (/)")], "1o = suc (/)"))
        elif k[0] == "suc":
            k1, a1, c1, l1 = self.norm(k[1])
            r = (k1 + 1, a1, "suc " + c1, c.st("suceqd", [l1], "%s = suc %s" % (s, c1)))
        else:
            kx, ax, cx, lx = self.norm(k[1])
            ky, ay, cy, ly = self.norm(k[2])
            e1 = c.st("oveq12d", [lx, ly], "%s = ( %s +o %s )" % (s, cx, cy))
            kk, aa, cc, l2 = self.addc(kx, ax, ky, ay)
            r = (kk, aa, cc, c.st("eqtrd", [e1, l2], "%s = %s" % (s, cc)))
        self.nm[s] = r
        return r

    def addc(self, k1, a1, k2, a2):
        """( H -> ( build(k1,a1) +o build(k2,a2) ) = canon )"""
        p, c = self.p, self.c
        c1, c2 = build(k1, a1), build(k2, a2)
        lhs = "( %s +o %s )" % (c1, c2)
        if k2 > 0:
            c2p = build(k2 - 1, a2)
            s1 = c.st("syl2anc", [self.mem(c1), self.mem(c2p), p.st("nnasuc", [], "( ( %s e. _om /\\ %s e. _om ) -> %s = suc ( %s +o %s ) )" % (c1, c2p, lhs, c1, c2p))],
                      "%s = suc ( %s +o %s )" % (lhs, c1, c2p))
            kk, aa, cc, l = self.addc(k1, a1, k2 - 1, a2)
            s2 = c.st("suceqd", [l], "suc ( %s +o %s ) = suc %s" % (c1, c2p, cc))
            return kk + 1, aa, "suc " + cc, c.st("eqtrd", [s1, s2], "%s = suc %s" % (lhs, cc))
        if k1 > 0:
            c1p = build(k1 - 1, a1)
            s1 = c.st("syl2anc", [self.mem(c1p), self.mem(c2), p.st("nnsucadd2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s = suc ( %s +o %s ) )" % (c1p, c2, lhs, c1p, c2))],
                      "%s = suc ( %s +o %s )" % (lhs, c1p, c2))
            kk, aa, cc, l = self.addc(k1 - 1, a1, 0, a2)
            s2 = c.st("suceqd", [l], "suc ( %s +o %s ) = suc %s" % (c1p, c2, cc))
            return kk + 1, aa, "suc " + cc, c.st("eqtrd", [s1, s2], "%s = suc %s" % (lhs, cc))
        aa, cc, l = self.sumc(a1, a2)
        return 0, aa, cc, l

    def sumc(self, a1, a2):
        """( H -> ( sumstr(a1) +o sumstr(a2) ) = sumstr(sorted) )"""
        p, c = self.p, self.c
        s1, s2 = sumstr(a1), sumstr(a2)
        lhs = "( %s +o %s )" % (s1, s2)
        if not a2:
            return a1, s1, c.st("syl", [self.mem(s1), p.st("nna0", [], "( %s e. _om -> %s = %s )" % (s1, lhs, s1))], "%s = %s" % (lhs, s1))
        if not a1:
            return a2, s2, c.st("syl", [self.mem(s2), p.st("nna0r", [], "( %s e. _om -> %s = %s )" % (s2, lhs, s2))], "%s = %s" % (lhs, s2))
        if len(a1) == 1:
            return self.insert(a1[0], a2)
        a, r1 = a1[0], sumstr(a1[1:])
        e1 = c.st("syl3anc", [self.mem(a), self.mem(r1), self.mem(s2), p.st("nnaass", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> %s = ( %s +o ( %s +o %s ) ) )" % (a, r1, s2, lhs, a, r1, s2))],
                  "%s = ( %s +o ( %s +o %s ) )" % (lhs, a, r1, s2))
        mm, ms, ml = self.sumc(a1[1:], a2)
        e2 = c.st("oveq2d", [ml], "( %s +o ( %s +o %s ) ) = ( %s +o %s )" % (a, r1, s2, a, ms))
        fa, fs, fl = self.insert(a, mm)
        return fa, fs, c.st("eqtrd", [c.st("eqtrd", [e1, e2], "%s = ( %s +o %s )" % (lhs, a, ms)), fl], "%s = %s" % (lhs, fs))

    def insert(self, a, T):
        p, c = self.p, self.c
        ts = sumstr(T)
        lhs = "( %s +o %s )" % (a, ts)
        if a <= T[0]:
            return [a] + T, lhs, c.st("eqidd", [], "%s = %s" % (lhs, lhs))
        b = T[0]
        if len(T) == 1:
            return [b, a], "( %s +o %s )" % (b, a), c.st("syl2anc", [self.mem(a), self.mem(b), p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> %s = ( %s +o %s ) )" % (a, b, lhs, b, a))],
                                                      "%s = ( %s +o %s )" % (lhs, b, a))
        r = sumstr(T[1:])
        al, bl, wl = self.mem(a), self.mem(b), self.mem(r)
        t1 = c.st("syl3anc", [al, bl, wl, p.st("nnaass", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( %s +o %s ) +o %s ) = ( %s +o ( %s +o %s ) ) )" % (a, b, r, a, b, r, a, b, r))], "( ( %s +o %s ) +o %s ) = ( %s +o ( %s +o %s ) )" % (a, b, r, a, b, r))
        t2 = c.st("oveq1d", [c.st("syl2anc", [al, bl, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = ( %s +o %s ) )" % (a, b, a, b, b, a))], "( %s +o %s ) = ( %s +o %s )" % (a, b, b, a))], "( ( %s +o %s ) +o %s ) = ( ( %s +o %s ) +o %s )" % (a, b, r, b, a, r))
        t3 = c.st("syl3anc", [bl, al, wl, p.st("nnaass", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( %s +o %s ) +o %s ) = ( %s +o ( %s +o %s ) ) )" % (b, a, r, b, a, r, b, a, r))], "( ( %s +o %s ) +o %s ) = ( %s +o ( %s +o %s ) )" % (b, a, r, b, a, r))
        sm = c.st("eqtr3d", [t1, c.st("eqtrd", [t2, t3], "( ( %s +o %s ) +o %s ) = ( %s +o ( %s +o %s ) )" % (a, b, r, b, a, r))], "%s = ( %s +o ( %s +o %s ) )" % (lhs, b, a, r))
        ya, ys, yl = self.insert(a, T[1:])
        e2 = c.st("oveq2d", [yl], "( %s +o ( %s +o %s ) ) = ( %s +o %s )" % (b, a, r, b, ys))
        return [b] + ya, "( %s +o %s )" % (b, ys), c.st("eqtrd", [sm, e2], "%s = ( %s +o %s )" % (lhs, b, ys))

    # ---------------------------------------------------------- relations
    def eq(self, X, Y):
        kx, ax, cx, lx = self.norm(X)
        ky, ay, cy, ly = self.norm(Y)
        assert cx == cy, (cx, cy)
        return self.c.st("eqtr4d", [lx, ly], "%s = %s" % (X, Y))

    def le(self, X, Y):
        p, c = self.p, self.c
        kx, ax, cx, lx = self.norm(X)
        ky, ay, cy, ly = self.norm(Y)
        rest = Counter(ay) - Counter(ax)
        assert kx <= ky and not (Counter(ax) - Counter(ay)), (X, Y)
        if ky == kx and not rest:
            return c.st("eqimssd", [self.eq(X, Y)], "%s C_ %s" % (X, Y))
        R = build(ky - kx, sorted(rest.elements()))
        Z = "( %s +o %s )" % (X, R)
        yz = self.eq(Y, Z)
        ss = c.st("syl2anc", [self.mem(X), self.mem(R), p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (X, R, X, Z))], "%s C_ %s" % (X, Z))
        return c.st("sseqtrrd", [ss, yz], "%s C_ %s" % (X, Y))

    def lt(self, X, Y):
        p, c = self.p, self.c
        l = self.le("suc %s" % X, Y)
        xs = c.st("syl", [self.mem(X), p.st("sucidg", [], "( %s e. _om -> %s e. suc %s )" % (X, X, X))], "%s e. suc %s" % (X, X))
        return c.st("sseldd", [l, xs], "%s e. %s" % (X, Y))
