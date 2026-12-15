#!/usr/bin/env python3
"""The recursor type and rules of Step 4a as templates: one description that
is both printed as the Metamath definitions df-krt and df-krh (k12spec.py) and
interpreted in Python on concrete declarations, so that the definitions are
checked against Lean's exports (run: python3 -I k12tpl.py FILE.ndjson).

The interpretation of the building blocks KBd, KRc, KRs, KPl, KBa, KSb,
KLift, KInsL follows their equations in k12.msrc and k2.msrc."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


# ------------------------------------------------------------------ template nodes
class T:
    pass


class V(T):            # a bound variable of the template (d, j, k, y, i)
    def __init__(self, n):
        self.n = n

    def pr(self):
        return self.n

    def ev(self, env):
        return env[self.n]


class K(T):            # a constant term (numerals, (/), 1o, ...)
    def __init__(self, s, val):
        self.s, self.val = s, val

    def pr(self):
        return self.s

    def ev(self, env):
        return self.val


class Op(T):
    def __init__(self, kind, *args):
        self.kind, self.args = kind, args

    def pr(self):
        k, a = self.kind, [x.pr() if isinstance(x, T) else x for x in self.args]
        if k == "1st":
            return "( 1st ` %s )" % a[0]
        if k == "2nd":
            return "( 2nd ` %s )" % a[0]
        if k == "dom":
            return "dom %s" % a[0]
        if k == "fv":
            return "( %s ` %s )" % (a[0], a[1])
        if k == "pair":
            return "<. %s , %s >." % (a[0], a[1])
        if k == "suc":
            return "suc %s" % a[0]
        if k == "add":
            return "( %s +o %s )" % (a[0], a[1])
        if k == "ifz":       # if ( a = (/) , b , c )
            return "if ( %s = (/) , %s , %s )" % (a[0], a[1], a[2])
        if k == "mpt_om":    # ( v e. _om |-> body )
            return "( %s e. _om |-> %s )" % (a[0], a[1])
        if k in ("KBd", "KPl"):
            return "( ( %s ` %s ) ` %s )" % (k, a[0], a[1])
        if k in ("KRc", "KRs", "KLift"):
            return "( ( %s ` %s ) ` <. %s , %s >. )" % (k, a[0], a[1], a[2])
        if k == "KInsL":
            return "( ( KInsL ` %s ) ` %s )" % (a[0], a[1])
        if k == "KBa":
            return "( ( KBa ` <. %s , %s >. ) ` %s )" % (a[0], a[2], a[1])
        if k == "KSb":
            return "( KSb ` <. %s , %s >. )" % (a[0], a[1])
        if k == "seqom":     # ( seqom ( ( kv e. _om , yv e. _V |-> step ) , init ) ` n )
            kv, yv, step, init, n = a
            return "( seqom ( ( %s e. _om , %s e. _V |-> %s ) , %s ) ` %s )" % (kv, yv, step, init, n)
        raise ValueError(k)

    def ev(self, env):
        k = self.kind
        if k == "mpt_om":
            v, body = self.args
            return lambda x, env=env: body.ev(dict(env, **{v: x}))
        if k == "seqom":
            kv, yv, step, init, n = self.args
            y = init.ev(env)
            for i in range(n.ev(env)):
                y = step.ev(dict(env, **{kv: i, yv: y}))
            return y
        a = [x.ev(env) for x in self.args]
        if k == "1st":
            return a[0][0]
        if k == "2nd":
            return a[0][1]
        if k == "dom":
            return len(a[0])
        if k == "fv":
            return a[0](a[1]) if callable(a[0]) else a[0][a[1]]
        if k == "pair":
            return (a[0], a[1])
        if k == "suc":
            return a[0] + 1
        if k == "add":
            return a[0] + a[1]
        if k == "ifz":
            return a[1] if a[0] == 0 else a[2]
        if k == "KBd":
            e, n = a
            for _ in range(n):
                assert e[0] == "P"
                e = e[2]
            return e
        if k == "KPl":
            return pl(a[0], a[1])
        if k == "KRc":
            return rc(a[0], a[1], a[2])
        if k == "KRs":
            return rs(a[0], a[1], a[2])
        if k == "KLift":
            return lift(a[0], a[1], a[2])
        if k == "KInsL":
            return insl(a[0], a[1])
        if k == "KBa":
            return ba(a[0], a[1], a[2])
        if k == "KSb":
            assert a[0] >= a[1]
            return a[0] - a[1]
        raise ValueError(k)


# expression constructors (template level)
class Node(T):
    """an expression node <. tag , ... >. built from template parts"""
    TAG = {"b": "(/)", "S": "1o", "c": "2o", "a": "3o", "l": "4o", "P": "5o"}

    def __init__(self, t, *parts):
        self.t, self.parts = t, parts

    def pr(self):
        ps = [x.pr() for x in self.parts]
        if len(ps) == 1:
            return "<. %s , %s >." % (self.TAG[self.t], ps[0])
        return "<. %s , <. %s , %s >. >." % (self.TAG[self.t], ps[0], ps[1])

    def ev(self, env):
        vs = [x.ev(env) for x in self.parts]
        if self.t == "b":
            return ("b", vs[0])
        if self.t == "S":
            return ("S", vs[0])
        if self.t == "c":
            return ("c", vs[0], vs[1])
        return (self.t, vs[0], vs[1])


ZERO_L = ("z",)


class LNode(T):
    """a level: <. (/) , (/) >. (zero) or <. 4o , i >. (parameter i)"""

    def __init__(self, t, x=None):
        self.t, self.x = t, x

    def pr(self):
        return "<. (/) , (/) >." if self.t == "z" else "<. 4o , %s >." % self.x.pr()

    def ev(self, env):
        return ZERO_L if self.t == "z" else ("p", self.x.ev(env))


# ------------------------------------------------------------------ interpretations of the building blocks
def pl(e, n):
    if n == 0:
        return e
    assert e[0] == "P"
    return ("l", e[1], pl(e[2], n - 1))


def rc(e, n, x):
    if n == 0:
        return x
    assert e[0] == "P", e[0]
    return ("P", e[1], rc(e[2], n - 1, x))


def rs(e, n, h):
    if n == 0:
        return h
    assert e[0] == "a"
    return ("a", rs(e[1], n - 1, h), e[2])


def ba(h, s, c):
    if c == 0:
        return h
    return ("a", ba(h, s + 1, c - 1), ("b", s))


def lift(e, n, k):
    t = e[0]
    if t == "b":
        return ("b", e[1] + n) if e[1] >= k else e
    if t in ("a",):
        return ("a", lift(e[1], n, k), lift(e[2], n, k))
    if t in ("l", "P"):
        return (t, lift(e[1], n, k), lift(e[2], n, k + 1))
    return e


def lv_insl(l, U):
    t = l[0]
    if t == "z":
        return l
    if t == "p":
        return U(l[1])
    if t == "s":
        return ("s", lv_insl(l[1], U))
    return (t, lv_insl(l[1], U), lv_insl(l[2], U))


def insl(e, U):
    t = e[0]
    if t == "S":
        return ("S", lv_insl(e[1], U))
    if t == "c":
        us = e[2]
        return ("c", e[1], (lambda j, us=us: lv_insl(us(j), U)) if callable(us) else tuple(lv_insl(u, U) for u in us))
    if t in ("a", "l", "P"):
        return (t, insl(e[1], U), insl(e[2], U))
    return e


# ------------------------------------------------------------------ the templates
d, j, k, y, i = V("d"), V("j"), V("k"), V("y"), V("i")
Z = K("(/)", 0)
ONE = K("1o", 1)


def fst(x):
    return Op("1st", x)


def snd(x):
    return Op("2nd", x)


I_ = fst(fst(d))
A_ = snd(fst(d))
P_ = fst(fst(snd(d)))
Q_ = snd(fst(snd(d)))
LG = fst(snd(snd(d)))
CS = snd(snd(snd(d)))
M_ = Op("dom", CS)
US = Op("ifz", LG, Op("mpt_om", "i", LNode("p", i)), Op("mpt_om", "i", LNode("p", Op("suc", i))))
VL = Op("ifz", LG, LNode("z"), LNode("p", Z))
A1 = Op("KInsL", A_, US)
IC = Node("c", I_, US)


def BA(h, s, c):
    return Op("KBa", h, s, c)


def BD(e, n):
    return Op("KBd", e, n)


def RC(e, n, x):
    return Op("KRc", e, n, x)


def RS(e, n, h):
    return Op("KRs", e, n, h)


def LF(e, n, kk):
    return Op("KLift", e, n, kk)


def BV(x):
    return Node("b", x)


def APP(f, a):
    return Node("a", f, a)


def PIn(a, b):
    return Node("P", a, b)


def ADD(a, b):
    return Op("add", a, b)


def SUC(a):
    return Op("suc", a)


MT = RC(BD(A1, P_), Q_, PIn(BA(BA(IC, Q_, P_), Z, Q_), Node("S", VL)))


def ctor(jj):
    CJ = Op("fv", CS, jj)
    cj = fst(CJ)
    Cj = Op("KInsL", fst(snd(CJ)), US)
    fj = snd(snd(CJ))
    return cj, Cj, fj


def MN(jj):
    cj, Cj, fj = ctor(jj)
    Lj = LF(BD(Cj, P_), SUC(jj), Z)
    cod = APP(RS(BD(Lj, fj), Q_, BV(ADD(fj, jj))), BA(BA(Node("c", cj, US), SUC(ADD(fj, jj)), P_), Z, fj))
    return RC(Lj, fj, cod)


IDXTEL = RC(LF(BD(A1, P_), SUC(M_), Z), Q_,
            PIn(BA(BA(IC, SUC(ADD(Q_, M_)), P_), Z, Q_), APP(BA(BV(SUC(ADD(Q_, M_))), ONE, Q_), BV(Z))))
SEQ = Op("seqom", "k", "y", RC(y, k, PIn(MN(k), BV(Z))), Node("b", Z), M_)


def CHAIN(X):
    return RC(SEQ, M_, X)


RT = RC(A1, P_, PIn(MT, CHAIN(IDXTEL)))


def RHS():
    cj, Cj, fj = ctor(j)
    LFj = LF(BD(Cj, P_), SUC(M_), Z)
    inner = RC(LFj, fj, BA(BV(ADD(fj, Op("KSb", M_, SUC(j)))), Z, fj))
    return Op("KPl", RC(A1, P_, PIn(MT, CHAIN(inner))), ADD(SUC(ADD(P_, M_)), fj))


RH = RHS()

DF_KRT = "KRt = ( d e. _V |-> %s )" % RT.pr()
DF_KRH = "KRh = ( d e. _V , j e. _om |-> %s )" % RH.pr()


# ------------------------------------------------------------------ check against an export
def to_ast(e, nlev_of):
    """level lists of constants: functions -> tuples of the constant's arity"""
    t = e[0]
    if t == "c":
        us = e[2]
        n = nlev_of(e[1])
        return ("c", e[1], tuple(us(q) for q in range(n)) if callable(us) else us)
    if t in ("a", "l", "P"):
        return (t, to_ast(e[1], nlev_of), to_ast(e[2], nlev_of))
    return e


def lift_all(e, n, k):
    t = e[0]
    if t == "b":
        return ("b", e[1] + n) if e[1] >= k else e
    if t == "a":
        return ("a", lift_all(e[1], n, k), lift_all(e[2], n, k))
    if t in ("l", "P"):
        return (t, lift_all(e[1], n, k), lift_all(e[2], n, k + 1))
    if t == "L":
        return ("L", lift_all(e[1], n, k), lift_all(e[2], n, k), lift_all(e[3], n, k + 1))
    if t == "j":
        return ("j", e[1], e[2], lift_all(e[3], n, k))
    return e


def subst0(e, v, d=0):
    """de Bruijn: replace bvar d by v (lifted by d), lower bvars above d"""
    t = e[0]
    if t == "b":
        if e[1] == d:
            return lift_all(v, d, 0)
        return ("b", e[1] - 1) if e[1] > d else e
    if t == "a":
        return ("a", subst0(e[1], v, d), subst0(e[2], v, d))
    if t in ("l", "P"):
        return (t, subst0(e[1], v, d), subst0(e[2], v, d + 1))
    if t == "L":
        return ("L", subst0(e[1], v, d), subst0(e[2], v, d), subst0(e[3], v, d + 1))
    if t == "j":
        return ("j", e[1], e[2], subst0(e[3], v, d))
    return e


def zeta(e):
    """expand let (Lean4Lean's translation to VExpr does this before typing)"""
    t = e[0]
    if t == "L":
        return zeta(subst0(e[3], e[2]))
    if t in ("a", "l", "P"):
        return (t, zeta(e[1]), zeta(e[2]))
    if t == "j":
        return ("j", e[1], e[2], zeta(e[3]))
    return e


def main(path):
    import recgen as R
    import gen4a as G4
    ex = R.Export(path)
    N = ex.names
    ok = bad = 0
    for b in ex.blocks:
        ts = b["types"]
        t = ts[0]
        if len(ts) > 1 or t.get("numNested", 0) or t["isRec"]:
            continue
        I = N[t["name"]]
        lps = [N[x] for x in t["levelParams"]]
        p, q = t["numParams"], t["numIndices"]
        sub = {u: ("p", kk) for kk, u in enumerate(lps)}
        A = G4.strip_ann(zeta(R.e_inst_levels(ex.expr(t["type"]), sub)), p + q)
        cs = []
        for c in b["ctors"]:
            C = zeta(R.e_inst_levels(ex.expr(c["type"]), sub))
            C = G4.repl_cod(C, p, G4.strip_ann(G4.body(C, p), c["numFields"]))
            cs.append((N[c["name"]], (C, c["numFields"])))
        rec = b["recs"][0]
        rlps = [N[x] for x in rec["levelParams"]]
        large = len(rlps) == len(lps) + 1
        D = ((I, A), ((p, q), (1 if large else 0, cs)))
        nl = {I: len(lps), I + ".rec": len(rlps)}
        for c in b["ctors"]:
            nl[N[c["name"]]] = len(lps)

        def nlev(name):
            return nl.get(name) if name in nl else len(ex.consts[name]["lps"])
        ty = to_ast(RT.ev({"d": D}), nlev)
        good = ty == zeta(R.lp_index(ex.expr(rec["type"]), rlps))
        for jj, er in enumerate(rec["rules"]):
            rh = to_ast(RH.ev({"d": D, "j": jj}), nlev)
            if rh != zeta(R.lp_index(ex.expr(er["rhs"]), rlps)):
                good = False
        if good:
            ok += 1
        else:
            bad += 1
            print("DIFF", I)
    print("df-krt, df-krh on non-recursive single inductives: %d agree, %d differ" % (ok, bad))
    return bad


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(1 if main(sys.argv[1]) else 0)
