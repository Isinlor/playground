"""Library for the prelude (stage E3-E5): concrete expressions, their
encodings, and a proof-producing evaluator of the interpretation KI on
concrete closed expressions."""
from kh import P, IV, VS, D1, D2, D3, Z0, LV, OMM, Cj, ctx

NUMS = ["(/)", "1o", "2o", "3o", "4o", "5o", "6o", "7o", "8o", "9o"]


def NUM(k):
    if k < 10:
        return NUMS[k]
    return "suc " * (k - 9) + "9o"


# ------------------------------------------------------------------ levels
ZL = ("z",)


def SU(l):
    return ("s", l)


def PA(k):
    return ("p", k)


def enc_l(l):
    t = l[0]
    if t == "z":
        return "<. (/) , (/) >."
    if t == "s":
        return "<. 1o , %s >." % enc_l(l[1])
    if t == "p":
        return "<. 4o , %s >." % NUM(l[1])
    if t == "m":
        return "<. 2o , <. %s , %s >. >." % (enc_l(l[1]), enc_l(l[2]))
    if t == "i":
        return "<. 3o , <. %s , %s >. >." % (enc_l(l[1]), enc_l(l[2]))
    raise ValueError(l)


def enc_list(ls):
    body = "<. (/) , (/) >."
    for k in reversed(range(len(ls))):
        body = "if ( i = %s , %s , %s )" % (NUM(k), enc_l(ls[k]), body)
    return "( i e. _om |-> %s )" % body


# ------------------------------------------------------------------ expressions
def BV(i):
    return ("b", i)


def SRT(l):
    return ("S", l)


def CN(k, ls):
    return ("c", k, tuple(ls))


def AP(f, x):
    return ("a", f, x)


def LM(a, b):
    return ("l", a, b)


def PI(a, b):
    return ("P", a, b)


def apps(f, *xs):
    for x in xs:
        f = AP(f, x)
    return f


def enc(e):
    t = e[0]
    if t == "b":
        return "<. (/) , %s >." % NUM(e[1])
    if t == "S":
        return "<. 1o , %s >." % enc_l(e[1])
    if t == "c":
        return "<. 2o , <. %s , %s >. >." % (NUM(e[1]), enc_list(e[2]))
    tag = {"a": "3o", "l": "4o", "P": "5o"}[t]
    return "<. %s , <. %s , %s >. >." % (tag, enc(e[1]), enc(e[2]))


# ------------------------------------------------------------------ token utilities
def toks(s):
    return s.split()


def term_end(tk, i):
    """index just past the term starting at tk[i]"""
    t = tk[i]
    if t in ("(", "{", "<."):
        close = {"(": ")", "{": "}", "<.": ">."}[t]
        d = 0
        j = i
        while True:
            if tk[j] in ("(", "{", "<."):
                d += 1
            elif tk[j] in (")", "}", ">."):
                d -= 1
                if d == 0:
                    return j + 1
            j += 1
    if t in ("PiL", "LamL", "U_", "X_"):
        j = term_end(tk, i + 3)
        return term_end(tk, j)
    if t == "if":
        return term_end(tk, i + 1)
    if t in ("suc", "|^|"):
        return term_end(tk, i + 1)
    return i + 1


def split_lam(s):
    """'LamL v e. D B' -> (v, D, B) or None"""
    tk = toks(s)
    if not tk or tk[0] != "LamL":
        return None
    v = tk[1]
    j = term_end(tk, 3)
    assert term_end(tk, j) == len(tk), s
    return v, " ".join(tk[3:j]), " ".join(tk[j:])


BINDERS = ("PiL", "LamL", "U_", "X_")


def _subst(tk, i, j, v, xt):
    out = []
    k = i
    while k < j:
        t = tk[k]
        if t in BINDERS and k + 2 < j and tk[k + 2] == "e.":
            w = tk[k + 1]
            dend = term_end(tk, k + 3)
            bend = term_end(tk, dend)
            out += [t, w, "e."] + _subst(tk, k + 3, dend, v, xt)
            if w == v:
                out += tk[dend:bend]
            else:
                if v in tk[dend:bend] and w in xt:
                    raise ValueError("capture of %s" % w)
                out += _subst(tk, dend, bend, v, xt)
            k = bend
        elif t == v:
            out += xt
            k += 1
        else:
            out.append(t)
            k += 1
    return out


def subst(s, v, x):
    tk = toks(s)
    return " ".join(_subst(tk, 0, len(tk), v, toks(x)))


# ------------------------------------------------------------------ dry emitter
class Dry:
    def __init__(self):
        self.n = 0

    def st(self, rule, refs, stmt, lab=None):
        self.n += 1
        return "d%d" % self.n


# ------------------------------------------------------------------ contexts
class Cx:
    def __init__(self, p, parent=None, H=None, F=None, chain=None):
        self.p = p
        self.parent = parent
        self.H = H
        self.F = F
        self.chain = chain or []   # list of (F_prev, var), innermost last
        self.facts = {}

    def get(self, stmt):
        if stmt in self.facts:
            return self.facts[stmt]
        if self.parent is None:
            return None
        lab = self.parent.get(stmt)
        if lab is None:
            return None
        lab = self.p.st("adantr", [lab], "( %s -> %s )" % (self.H, stmt))
        self.facts[stmt] = lab
        return lab

    def need(self, stmt):
        lab = self.get(stmt)
        if lab is None:
            raise KeyError("missing fact: %s" % stmt)
        return lab

    def add(self, stmt, lab):
        self.facts[stmt] = lab


# ------------------------------------------------------------------ numeral lemmas
def kuni_name(k):
    return "kpuni%d" % k


def knn_name(k):
    return "kpnn%d" % k


def kne0_name(k):
    return "kpne%d" % k


def numeral_lemmas(L, kmax):
    """N_k e. _om, N_k =/= (/), U. N_k = N_(k-1), as lemmas kpnnK, kpneK, kpuniK"""
    for k in range(1, kmax + 1):
        p = P(knn_name(k), "A numeral is a natural number.")
        if k <= 9:
            p.st("%sonn" % k if k > 0 else "peano1", [], "%s e. _om" % NUM(k))
        else:
            a = p.st(knn_name(k - 1), [], "%s e. _om" % NUM(k - 1))
            b = p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (NUM(k - 1), NUM(k)))
            p.st("ax-mp", [a, b], "%s e. _om" % NUM(k))
        p.done()
        p = P(kne0_name(k), "A nonzero numeral is nonzero.")
        prev = NUM(k - 1)
        if k <= 9:
            a = p.st("df-%so" % k, [], "%s = suc %s" % (NUM(k), prev))
            b = p.st("nsuceq0", [], "suc %s =/= (/)" % prev)
            p.st("eqnetri", [a, b], "%s =/= (/)" % NUM(k))
        else:
            p.st("nsuceq0", [], "%s =/= (/)" % NUM(k))
        p.done()
        p = P(kuni_name(k), "The union of a nonzero numeral is its predecessor.")
        if k <= 9:
            a = p.st("df-%so" % k, [], "%s = suc %s" % (NUM(k), prev))
            b = p.st("unieqi", [a], "U. %s = U. suc %s" % (NUM(k), prev))
            if k == 1:
                c0 = p.st("0elon", [], "(/) e. On")
            else:
                c0a = p.st(knn_name(k - 1), [], "%s e. _om" % prev)
                c0b = p.st("nnon", [], "( %s e. _om -> %s e. On )" % (prev, prev))
                c0 = p.st("ax-mp", [c0a, c0b], "%s e. On" % prev)
            c = p.st("onunisuci", [c0], "U. suc %s = %s" % (prev, prev))
            p.st("eqtri", [b, c], "U. %s = %s" % (NUM(k), prev))
        else:
            c0a = p.st(knn_name(k - 1), [], "%s e. _om" % prev)
            c0b = p.st("nnon", [], "( %s e. _om -> %s e. On )" % (prev, prev))
            c0 = p.st("ax-mp", [c0a, c0b], "%s e. On" % prev)
            p.st("onunisuci", [c0], "U. %s = %s" % (NUM(k), prev))
        p.done()


def nn_lab(p, k):
    if k == 0:
        return p.st("peano1", [], "(/) e. _om")
    return p.st(knn_name(k), [], "%s e. _om" % NUM(k))


# ------------------------------------------------------------------ evaluator
INNER = ["e0", "e1", "e'", 'e"', "g0", "g1", "g'", 'g"', "h0", "h1", "h'", 'h"']


class Ev:
    """Evaluates IV(enc(e), VS(S, F, T)) for concrete e.

    consts: k -> dict(nlev, body(vals)->str, kpv=lemma label)
    lists: callback giving lemma labels for level lists"""

    def __init__(self, p, S, T, consts, lists, fam, ghyp=None):
        self.p = p
        self.ghyp = ghyp
        self.S = S
        self.T = T
        self.consts = consts
        self.lists = lists
        self.fam = fam
        self.nfam = 0
        self.tele = []

    def V(self, F):
        return VS(self.S, F, self.T)

    def base3(self, cx, F):
        a = cx.need("%s e. %s" % (self.S, D1))
        b = cx.need("%s e. %s" % (F, D2))
        c = cx.need("%s e. %s" % (self.T, D3))
        return self.p.st("3jca", [a, b, c], "( %s -> ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) )" % (cx.H, self.S, D1, F, D2, self.T, D3))

    def isset(self, x):
        """label for |- x e. _V"""
        p = self.p
        if x.startswith("<."):
            return p.st("opex", [], "%s e. _V" % x)
        if x == "(/)":
            return p.st("0ex", [], "(/) e. _V")
        if x.startswith("( i e. _om |->"):
            om = p.st("omex", [], "_om e. _V")
            return p.st("mptex", [om], "%s e. _V" % x)
        if x in NUMS[1:] or x.startswith("suc "):
            k = NUMS.index(x) if x in NUMS else 9 + x.count("suc")
            a = nn_lab(p, k)
            return p.st("elexi", [a], "%s e. _V" % x)
        raise ValueError(x)

    # ---------------- levels
    def evlev(self, cx, l):
        p = self.p
        S = self.S
        sD = cx.need("%s e. %s" % (S, D1))
        E = enc_l(l)
        lhs = "( ( KEv ` %s ) ` %s )" % (E, S)
        t = l[0]
        if t == "z":
            a = p.st("kev0v", [], "( %s e. %s -> %s = (/) )" % (S, D1, lhs))
            return p.st("syl", [sD, a], "( %s -> %s = (/) )" % (cx.H, lhs)), "(/)"
        if t == "p":
            N = NUM(l[1])
            a = p.st("kevpv", [self.isset(N)], "( %s e. %s -> %s = ( %s ` %s ) )" % (S, D1, lhs, S, N))
            v = "( %s ` %s )" % (S, N)
            return p.st("syl", [sD, a], "( %s -> %s = %s )" % (cx.H, lhs, v)), v
        if t == "s":
            A = enc_l(l[1])
            inner = "( ( KEv ` %s ) ` %s )" % (A, S)
            a = p.st("kevsv", [self.isset(A)], "( %s e. %s -> %s = suc %s )" % (S, D1, lhs, inner))
            b = p.st("syl", [sD, a], "( %s -> %s = suc %s )" % (cx.H, lhs, inner))
            la, va = self.evlev(cx, l[1])
            c = p.st("suceqd", [la], "( %s -> suc %s = suc %s )" % (cx.H, inner, va))
            return p.st("eqtrd", [b, c], "( %s -> %s = suc %s )" % (cx.H, lhs, va)), "suc %s" % va
        raise ValueError("level form not supported: %s" % (l,))

    # ---------------- bound variables
    def resolve(self, cx, chain, i):
        """( H -> ( F ` N_i ) = var ) where F is the chain's term"""
        p = self.p
        Fprev, v = chain[-1]
        F = "( %s KCons %s )" % (Fprev, v)
        a = cx.need("%s e. %s" % (Fprev, D2))
        b = cx.need("%s e. LW" % v)
        if i == 0:
            c = p.st("kconsv0", [], "( ( %s e. %s /\\ %s e. LW ) -> ( %s ` (/) ) = %s )" % (Fprev, D2, v, F, v))
            return p.st("syl2anc", [a, b, c], "( %s -> ( %s ` (/) ) = %s )" % (cx.H, F, v)), v
        N = NUM(i)
        Np = NUM(i - 1)
        n1 = p.st(knn_name(i), [], "%s e. _om" % N)
        n2 = p.st(kne0_name(i), [], "%s =/= (/)" % N)
        n3 = p.st("pm3.2i", [n1, n2], "( %s e. _om /\\ %s =/= (/) )" % (N, N))
        n4 = p.st("a1i", [n3], "( %s -> ( %s e. _om /\\ %s =/= (/) ) )" % (cx.H, N, N))
        c = p.st("kconsvn", [], "( ( %s e. %s /\\ %s e. LW /\\ ( %s e. _om /\\ %s =/= (/) ) ) -> ( %s ` %s ) = ( %s ` U. %s ) )" % (
            Fprev, D2, v, N, N, F, N, Fprev, N))
        d = p.st("syl3anc", [a, b, n4, c], "( %s -> ( %s ` %s ) = ( %s ` U. %s ) )" % (cx.H, F, N, Fprev, N))
        u = p.st(kuni_name(i), [], "U. %s = %s" % (N, Np))
        u2 = p.st("fveq2i", [u], "( %s ` U. %s ) = ( %s ` %s )" % (Fprev, N, Fprev, Np))
        e = p.st("eqtrdi", [d, u2], "( %s -> ( %s ` %s ) = ( %s ` %s ) )" % (cx.H, F, N, Fprev, Np))
        lr, var = self.resolve(cx, chain[:-1], i - 1)
        return p.st("eqtrd", [e, lr], "( %s -> ( %s ` %s ) = %s )" % (cx.H, F, N, var)), var

    # ---------------- main
    def ev(self, cx, e, mode):
        p = self.p
        F = cx.F
        Vv = self.V(F)
        lhs = IV(enc(e), Vv)
        t = e[0]
        H = cx.H
        if t == "b":
            N = NUM(e[1])
            k = p.st("kibt", [self.isset(N)], "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) -> %s = ( %s ` %s ) )" % (
                self.S, D1, F, D2, self.T, D3, lhs, F, N))
            a = p.st("syl", [self.base3(cx, F), k], "( %s -> %s = ( %s ` %s ) )" % (H, lhs, F, N))
            lr, var = self.resolve(cx, cx.chain, e[1])
            return p.st("eqtrd", [a, lr], "( %s -> %s = %s )" % (H, lhs, var)), var
        if t == "S":
            E = enc_l(e[1])
            kv = "( ( KEv ` %s ) ` %s )" % (E, self.S)
            k = p.st("kist", [self.isset(E)], "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) -> %s = ( LSort ` %s ) )" % (
                self.S, D1, F, D2, self.T, D3, lhs, kv))
            a = p.st("syl", [self.base3(cx, F), k], "( %s -> %s = ( LSort ` %s ) )" % (H, lhs, kv))
            ll, val = self.evlev(cx, e[1])
            b = p.st("fveq2d", [ll], "( %s -> ( LSort ` %s ) = ( LSort ` %s ) )" % (H, kv, val))
            sem = "( LSort ` %s )" % val
            return p.st("eqtrd", [a, b], "( %s -> %s = %s )" % (H, lhs, sem)), sem
        if t == "c":
            k_, ls = e[1], e[2]
            info = self.consts[k_]
            N = NUM(k_)
            U = enc_list(ls)
            LVS = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` %s ) )" % (U, self.S)
            T = self.T
            kc = p.st("kict", [self.isset(N), self.isset(U)], "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) -> %s = ( ( %s ` %s ) ` %s ) )" % (
                self.S, D1, F, D2, T, D3, lhs, T, N, LVS))
            a = p.st("syl", [self.base3(cx, F), kc], "( %s -> %s = ( ( %s ` %s ) ` %s ) )" % (H, lhs, T, N, LVS))
            lv = self.lists(ls)   # dict: 'cl' label ( S e. D1 -> LVS e. D1 ) with S generic; 'v': list of (label, valfun)
            sD = cx.need("%s e. %s" % (self.S, D1))
            lcl = p.st(lv["cl"], [], "( %s e. %s -> %s e. %s )" % (self.S, D1, LVS, D1))
            lcl2 = p.st("syl", [sD, lcl], "( %s -> %s e. %s )" % (H, LVS, D1))
            nl = info["nlev"]
            raw = ["( %s ` %s )" % (LVS, NUM(j)) for j in range(nl)]
            b0 = info["body"](raw)
            kp = p.st(info["kpv"], [self.ghyp] if self.ghyp else [], "( %s e. %s -> ( ( %s ` %s ) ` %s ) = %s )" % (LVS, D1, T, N, LVS, b0))
            b = p.st("syl", [lcl2, kp], "( %s -> ( ( %s ` %s ) ` %s ) = %s )" % (H, T, N, LVS, b0))
            cur = p.st("eqtrd", [a, b], "( %s -> %s = %s )" % (H, lhs, b0))
            vals = list(raw)
            for j in range(nl):
                labj, valf = lv["v"][j]
                vj = valf(self.S)
                q1 = p.st(labj, [], "( %s e. %s -> ( %s ` %s ) = %s )" % (self.S, D1, LVS, NUM(j), vj))
                q2 = p.st("syl", [sD, q1], "( %s -> ( %s ` %s ) = %s )" % (H, LVS, NUM(j), vj))
                old = info["body"](vals)
                vals[j] = vj
                new = info["body"](vals)
                if old != new:
                    q3 = p.st("!cong", [], "( ( %s ` %s ) = %s -> %s = %s )" % (LVS, NUM(j), vj, old, new))
                    q4 = p.st("syl", [q2, q3], "( %s -> %s = %s )" % (H, old, new))
                    cur = p.st("eqtrd", [cur, q4], "( %s -> %s = %s )" % (H, lhs, new))
            return cur, info["body"](vals)
        if t == "a":
            m2 = ("in", 0) if mode[0] == "top" else mode
            la, sa = self.ev(cx, e[1], m2)
            lb, sb = self.ev(cx, e[2], m2)
            Ea, Eb = enc(e[1]), enc(e[2])
            k = p.st("kiat", [self.isset(Ea), self.isset(Eb)], "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) -> %s = ( %s \" { %s } ) )" % (
                self.S, D1, F, D2, self.T, D3, lhs, IV(Ea, Vv), IV(Eb, Vv)))
            a = p.st("syl", [self.base3(cx, F), k], "( %s -> %s = ( %s \" { %s } ) )" % (H, lhs, IV(Ea, Vv), IV(Eb, Vv)))
            s1 = p.st("sneqd", [lb], "( %s -> { %s } = { %s } )" % (H, IV(Eb, Vv), sb))
            s2 = p.st("imaeq12d", [la, s1], "( %s -> ( %s \" { %s } ) = ( %s \" { %s } ) )" % (H, IV(Ea, Vv), IV(Eb, Vv), sa, sb))
            cur = p.st("eqtrd", [a, s2], "( %s -> %s = ( %s \" { %s } ) )" % (H, lhs, sa, sb))
            sem = "( %s \" { %s } )" % (sa, sb)
            sp = split_lam(sa)
            if sp:
                v, D, B = sp
                fact = cx.get("%s e. %s" % (sb, D))
                if fact is not None:
                    B2 = subst(B, v, sb)
                    h = p.st("!cong", [], "( %s = %s -> %s = %s )" % (v, sb, B, B2))
                    bt = p.st("lamlbeta", [h], "( %s e. %s -> ( %s \" { %s } ) = %s )" % (sb, D, sa, sb, B2))
                    bt2 = p.st("syl", [fact, bt], "( %s -> ( %s \" { %s } ) = %s )" % (H, sa, sb, B2))
                    cur = p.st("eqtrd", [cur, bt2], "( %s -> %s = %s )" % (H, lhs, B2))
                    sem = B2
            return cur, sem
        if t in ("l", "P"):
            A, B = e[1], e[2]
            if mode[0] == "top":
                mdom = ("in", 0)
                mbody = ("top",)
            else:
                mdom = mode
                mbody = ("in", mode[1] + 1)
            la, sA = self.ev(cx, A, mdom)
            if mode[0] == "top":
                v = self.fam[self.nfam]
                self.nfam += 1
            else:
                used = set(toks(cx.H)) | set(toks(sA))
                v = [w for w in INNER if w not in used][0]
            Ea, Eb = enc(A), enc(B)
            B_y = IV(Eb, self.V("( %s KCons y )" % F))
            B_v = IV(Eb, self.V("( %s KCons %s )" % (F, v)))
            K = "PiL" if t == "P" else "LamL"
            DA = "( %s i^i LW )" % IV(Ea, Vv)
            DS = "( %s i^i LW )" % sA
            k = p.st("kift" if t == "P" else "kilt", [self.isset(Ea), self.isset(Eb)],
                     "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) -> %s = %s y e. %s %s )" % (self.S, D1, F, D2, self.T, D3, lhs, K, DA, B_y))
            a = p.st("syl", [self.base3(cx, F), k], "( %s -> %s = %s y e. %s %s )" % (H, lhs, K, DA, B_y))
            i1 = p.st("ineq1d", [la], "( %s -> %s = %s )" % (H, DA, DS))
            i2 = p.st("eqidd", [], "( %s -> %s = %s )" % (H, B_y, B_y))
            b = p.st("pileq12d" if t == "P" else "lameq12d", [i1, i2], "( %s -> %s y e. %s %s = %s y e. %s %s )" % (H, K, DA, B_y, K, DS, B_y))
            c0 = p.st("!cong", [], "( y = %s -> %s = %s )" % (v, B_y, B_v))
            c1 = p.st("kupilcbv" if t == "P" else "lamlcbv", [c0], "%s y e. %s %s = %s %s e. %s %s" % (K, DS, B_y, K, v, DS, B_v))
            cur = p.st("3eqtrd", [a, b, p.st("a1i", [c1], "( %s -> %s y e. %s %s = %s %s e. %s %s )" % (H, K, DS, B_y, K, v, DS, B_v))],
                       "( %s -> %s = %s %s e. %s %s )" % (H, lhs, K, v, DS, B_v))
            # child context
            F2 = "( %s KCons %s )" % (F, v)
            H2 = "( %s /\\ %s e. %s )" % (H, v, DS)
            ch = Cx(p, cx, H2, F2, cx.chain + [(F, v)])
            m = p.st("simpr", [], "( %s -> %s e. %s )" % (H2, v, DS))
            ch.add("%s e. %s" % (v, DS), m)
            w = p.st("elin2d", [m], "( %s -> %s e. LW )" % (H2, v))
            ch.add("%s e. LW" % v, w)
            fa = ch.need("%s e. %s" % (F, D2))
            kc = p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (F, D2, v, F2, D2))
            ch.add("%s e. %s" % (F2, D2), p.st("syl2anc", [fa, w, kc], "( %s -> %s e. %s )" % (H2, F2, D2)))
            if mode[0] == "top":
                self.tele.append((v, DS, ch))
            lb, sB = self.ev(ch, B, mbody)
            d = p.st("pileq2dva" if t == "P" else "lameq2dva", [lb], "( %s -> %s %s e. %s %s = %s %s e. %s %s )" % (H, K, v, DS, B_v, K, v, DS, sB))
            sem = "%s %s e. %s %s" % (K, v, DS, sB)
            if mode[0] == "top" and B[0] not in ("l", "P"):
                self.cod = (ch, sB)
            return p.st("eqtrd", [cur, d], "( %s -> %s = %s )" % (H, lhs, sem)), sem
        raise ValueError(e)
