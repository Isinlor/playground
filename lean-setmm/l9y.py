#!/usr/bin/env python3
"""Layer l: the axiom types are types.  Derivations in LDer (generic in the
context ` G ` and the level ` K ` ) that the encodings of propext,
Quot.sound.{K} and Classical.choice.{K} have a sort, and that the context of
` lconsax3 ` is a derivable context.  The derivations are written by a small
proof-producing builder over the rule table of gen7.py: each rule
application is its ` lder* ` lemma with the premises as a set of derived
judgments, the side condition, and the conclusion in ` LW ` .
Writes l9y.msrc."""
import os
import re
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "tool"), os.path.join(HERE, "..", "tool")]
import expand2
import kh
from kh import P
from gen7 import RULES, jm

X = expand2.expand
RD = {r["name"]: r for r in RULES}


# ------------------------------------------------------------------ levels
class Lv:
    """a level term with proofs of sethood and of membership in _om"""

    def __init__(self, s, kind, kids=(), lab=None):
        self.s, self.kind, self.kids, self.lab = s, kind, kids, lab

    def seth(self, p):
        if self.kind == "0":
            return p.st("0ex", [], "(/) e. _V")
        if self.kind == "var":
            return self.lab["V"]
        if self.kind == "suc":
            return p.st("sucex", [self.kids[0].seth(p)], "%s e. _V" % self.s)
        a, b = self.kids
        un = p.st("unex", [a.seth(p), b.seth(p)], "( %s u. %s ) e. _V" % (a.s, b.s))
        return p.st("ifex", [p.st("0ex", [], "(/) e. _V"), un], "%s e. _V" % self.s)

    def om(self, p):
        if self.kind == "0":
            return p.st("peano1", [], "(/) e. _om")
        if self.kind == "var":
            return self.lab["om"]
        if self.kind == "suc":
            a = self.kids[0]
            return p.st("ax-mp", [a.om(p), p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (a.s, self.s))], "%s e. _om" % self.s)
        a, b = self.kids
        u = p.st("mp3an", [p.st("ordom", [], "Ord _om"), a.om(p), b.om(p),
                           p.st("ordunel", [], "( ( Ord _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s u. %s ) e. _om )" % (a.s, b.s, a.s, b.s))],
                 "( %s u. %s ) e. _om" % (a.s, b.s))
        return p.st("mp2an", [p.st("peano1", [], "(/) e. _om"), u,
                              p.st("ifcl", [], "( ( (/) e. _om /\\ ( %s u. %s ) e. _om ) -> %s e. _om )" % (a.s, b.s, self.s))], "%s e. _om" % self.s)


L0 = Lv("(/)", "0")


def relab(v, K):
    """the level term v with its variable replaced by K (labels of the current theorem)"""
    if v.kind == "0":
        return v
    if v.kind == "var":
        return K
    if v.kind == "suc":
        return suc(relab(v.kids[0], K))
    return imax(relab(v.kids[0], K), relab(v.kids[1], K))


def suc(a):
    return Lv("suc %s" % a.s, "suc", (a,))


def imax(a, b):
    return Lv("if ( %s = (/) , (/) , ( %s u. %s ) )" % (b.s, a.s, b.s), "imax", (a, b))


# ------------------------------------------------------------------ terms and judgments
def tsubst(s, sub):
    """simultaneous substitution of the rule's parameters (single-letter tokens)"""
    return " ".join(sub[t] if t in sub else t for t in s.split())


def val(v):
    return v.s if isinstance(v, Lv) else X(v)


class Der:
    """derivations inside one theorem; known: labels of ` A e. _V ` and ` A e. LW ` for variables"""

    def __init__(self, p, seth=None, lw=()):
        self.p = p
        self.seth_known = dict(seth or {})
        self.lw = list(lw)

    def seth(self, v):
        if isinstance(v, Lv):
            return v.seth(self.p)
        s = X(v)
        if s in self.seth_known:
            return self.seth_known[s]
        assert s.startswith("<."), s
        return self.p.st("opex", [], "%s e. _V" % s)

    def subset(self, js, labs):
        p = self.p
        if not js:
            return p.st("0ss", [], "(/) C_ LDer")
        groups = [list(zip(js, labs))[i:i + 3] for i in range(0, len(js), 3)]

        def one(g):
            ss = "{ %s }" % " , ".join(j for j, _ in g)
            hs = [p.st("opex", [], "%s e. _V" % j) for j, _ in g]
            conj = " /\\ ".join("%s e. LDer" % j for j, _ in g)
            if len(g) == 1:
                b = p.st("snss", hs, "( %s <-> %s C_ LDer )" % (conj, ss))
                return ss, p.st("mpbi", [g[0][1], b], "%s C_ LDer" % ss)
            rule, prule = ("prss", "pm3.2i") if len(g) == 2 else ("tpss", "3pm3.2i")
            b = p.st(rule, hs, "( ( %s ) <-> %s C_ LDer )" % (conj, ss))
            c = p.st(prule, [l for _, l in g], "( %s )" % conj)
            return ss, p.st("mpbi", [c, b], "%s C_ LDer" % ss)
        if len(groups) == 1:
            return one(groups[0])[1]
        (s1, l1), (s2, l2) = one(groups[0]), one(groups[1])
        b = p.st("unss", [], "( ( %s C_ LDer /\\ %s C_ LDer ) <-> ( %s u. %s ) C_ LDer )" % (s1, s2, s1, s2))
        c = p.st("pm3.2i", [l1, l2], "( %s C_ LDer /\\ %s C_ LDer )" % (s1, s2))
        return p.st("mpbi", [c, b], "( %s u. %s ) C_ LDer" % (s1, s2))

    def rule(self, name, sub, prems):
        """apply rule ` name ` with parameters sub (strings in macro syntax or Lv); prems: labels in order"""
        p = self.p
        r = RD[name]
        ps = r["params"]
        vs = {q: val(sub[q]) for q in ps}
        js = [tsubst(X(jm(j)), vs) for j, _ in r["prem"]]
        assert len(js) == len(prems), name
        concl = tsubst(X(jm(r["concl"])), vs)
        shl = [self.seth(sub[q]) for q in ps]
        pl = self.subset(js, prems)
        PS = "(/)" if not js else ("{ %s }" % " , ".join(js) if len(js) <= 3 else "( { %s } u. { %s } )" % (" , ".join(js[:3]), " , ".join(js[3:])))
        lw = p.st("!lw", self.lw, "%s e. LW" % concl)
        if r["side"]:
            side = tsubst(r["side"], vs)
            if " /\\ " in side:
                a, b = [sub[q] for q in re.findall(r"\b([a-z]) e\. _om", r["side"])]
                sl = p.st("pm3.2i", [a.om(p), b.om(p)], side)
            else:
                q = re.match(r"([a-z]) e\. _om", r["side"]).group(1)
                sl = sub[q].om(p)
            l = p.st("lder" + name, shl, "( ( %s /\\ %s C_ LDer /\\ %s e. LW ) -> %s e. LDer )" % (side, PS, concl, concl))
            return p.st("mp3an", [sl, pl, lw, l], "%s e. LDer" % concl), concl
        l = p.st("lder" + name, shl, "( ( %s C_ LDer /\\ %s e. LW ) -> %s e. LDer )" % (PS, concl, concl))
        return p.st("mp2an", [pl, lw, l], "%s e. LDer" % concl), concl


# ------------------------------------------------------------------ the axiom types
S0 = "[[SORT (/)]]"
V1 = "[[V1]]"
V2 = "[[WK1 [[V1]]]]"
TPE = "[[PI %s ,, [[PI %s ,, [[PI [[IFF [[V1]] ,, [[Q]]]] ,, [[EQ %s ,, [[V1]]]]]]]]]]" % (S0, S0, V2)


def cons(g, a):
    return "[[CONS %s ,, %s]]" % (g, a)


def gen_lpety():
    """|- [[JTY G TPE S]] e. LDer from |- [[JCTX G]] e. LDer and |- G e. LW"""
    p = P("lpety", "The encoding of propext is a proposition, in every derivable context.",
          ["lpety.1 |- [[JCTX G]] e. LDer", "lpety.2 |- G e. LW"])
    gv = p.st("elexi", ["lpety.2"], "G e. _V")
    d = Der(p, seth={"G": gv}, lw=["lpety.2"])
    one = suc(L0)
    cG = "lpety.1"
    G1 = cons("G", S0)
    G2 = cons(G1, S0)
    IFF = "[[IFF [[V1]] ,, [[Q]]]]"
    G3 = cons(G2, IFF)
    PSUB = "[[SUB %s ,, [[P]]]]" % S0
    j1, _ = d.rule("tsort", {"g": "G", "n": L0}, [cG])
    c1, _ = d.rule("ccons", {"g": "G", "a": S0, "n": one}, [cG, j1])
    j3, _ = d.rule("tsort", {"g": G1, "n": L0}, [c1])
    c2, _ = d.rule("ccons", {"g": G1, "a": S0, "n": one}, [c1, j3])
    # Q : Prop in G1
    v5, _ = d.rule("tvar", {"g": "G", "a": S0, "n": one}, [j1])
    w6, _ = d.rule("swk", {"g": "G", "a": S0, "n": one}, [j1])
    e7, _ = d.rule("esort", {"g": G1, "s": "[[P]]", "d": "G", "n": L0}, [w6])
    q8, _ = d.rule("tconv", {"g": G1, "t": "[[Q]]", "a": PSUB, "b": S0, "n": one}, [v5, e7])
    # Q : Prop and V1 : Prop in G2
    v9, _ = d.rule("tvar", {"g": G1, "a": S0, "n": one}, [j3])
    w10, _ = d.rule("swk", {"g": G1, "a": S0, "n": one}, [j3])
    e11, _ = d.rule("esort", {"g": G2, "s": "[[P]]", "d": G1, "n": L0}, [w10])
    q12, _ = d.rule("tconv", {"g": G2, "t": "[[Q]]", "a": PSUB, "b": S0, "n": one}, [v9, e11])
    s13, _ = d.rule("tsub", {"g": G2, "d": G1, "s": "[[P]]", "t": "[[Q]]", "a": S0}, [q8, w10])
    q14, _ = d.rule("tconv", {"g": G2, "t": V1, "a": PSUB, "b": S0, "n": one}, [s13, e11])
    f15, _ = d.rule("iffform", {"g": G2, "a": V1, "b": "[[Q]]"}, [q14, q12])
    c16, _ = d.rule("ccons", {"g": G2, "a": IFF, "n": L0}, [c2, f15])
    w17, _ = d.rule("swk", {"g": G2, "a": IFF, "n": L0}, [f15])
    e18, _ = d.rule("esort", {"g": G3, "s": "[[P]]", "d": G2, "n": L0}, [w17])
    s19, _ = d.rule("tsub", {"g": G3, "d": G2, "s": "[[P]]", "t": V1, "a": S0}, [q14, w17])
    q20, _ = d.rule("tconv", {"g": G3, "t": V2, "a": PSUB, "b": S0, "n": one}, [s19, e18])
    s21, _ = d.rule("tsub", {"g": G3, "d": G2, "s": "[[P]]", "t": "[[Q]]", "a": S0}, [q12, w17])
    q22, _ = d.rule("tconv", {"g": G3, "t": V1, "a": PSUB, "b": S0, "n": one}, [s21, e18])
    j23, _ = d.rule("tsort", {"g": G3, "n": L0}, [c16])
    f24, _ = d.rule("eqform", {"g": G3, "a": S0, "t": V2, "u": V1, "n": one}, [j23, q20, q22])
    L3 = "[[PI %s ,, [[EQ %s ,, [[V1]]]]]]" % (IFF, V2)
    m0 = imax(L0, L0)
    p25, _ = d.rule("tpi", {"g": G2, "a": IFF, "b": "[[EQ %s ,, [[V1]]]]" % V2, "m": L0, "n": L0}, [f15, f24])
    L2 = "[[PI %s ,, %s]]" % (S0, L3)
    m1 = imax(one, m0)
    p26, _ = d.rule("tpi", {"g": G1, "a": S0, "b": L3, "m": one, "n": m0}, [j3, p25])
    m2 = imax(one, m1)
    p27, c27 = d.rule("tpi", {"g": "G", "a": S0, "b": L2, "m": one, "n": m1}, [j1, p26])
    assert c27 == X("[[JTY G ,, %s ,, [[SORT %s]]]]" % (TPE, m2.s)), "TPE"
    p.done()
    return m2


TCH = "[[PI [[SORT K]] ,, [[PI [[NE [[Q]]]] ,, [[V1]]]]]]"


def gen_lchty():
    """|- [[JTY G TCH S]] e. LDer from |- [[JCTX G]] e. LDer , |- G e. LW , |- K e. _om"""
    p = P("lchty", "The encoding of Classical.choice at level ` K ` has a sort, in every derivable context.",
          ["lchty.1 |- [[JCTX G]] e. LDer", "lchty.2 |- G e. LW", "lchty.3 |- K e. _om"])
    gv = p.st("elexi", ["lchty.2"], "G e. _V")
    kv = p.st("elexi", ["lchty.3"], "K e. _V")
    kw = p.st("mp2an", [p.st("lwom", [], "_om e. LW"), "lchty.3", p.st("lwel", [], "( ( _om e. LW /\\ K e. _om ) -> K e. LW )")], "K e. LW")
    d = Der(p, seth={"G": gv, "K": kv}, lw=["lchty.2", kw])
    K = Lv("K", "var", lab={"V": kv, "om": "lchty.3"})
    SK = "[[SORT K]]"
    SKP = "[[SUB [[SORT K]] ,, [[P]]]]"
    NEQ = "[[NE [[Q]]]]"
    cG = "lchty.1"
    G1 = cons("G", SK)
    G2 = cons(G1, NEQ)
    j1, _ = d.rule("tsort", {"g": "G", "n": K}, [cG])
    v, _ = d.rule("tvar", {"g": "G", "a": SK, "n": suc(K)}, [j1])
    w, _ = d.rule("swk", {"g": "G", "a": SK, "n": suc(K)}, [j1])
    e, _ = d.rule("esort", {"g": G1, "s": "[[P]]", "d": "G", "n": K}, [w])
    q, _ = d.rule("tconv", {"g": G1, "t": "[[Q]]", "a": SKP, "b": SK, "n": suc(K)}, [v, e])
    f, _ = d.rule("neform", {"g": G1, "a": "[[Q]]", "n": K}, [q])
    w2, _ = d.rule("swk", {"g": G1, "a": NEQ, "n": L0}, [f])
    s2, _ = d.rule("tsub", {"g": G2, "d": G1, "s": "[[P]]", "t": "[[Q]]", "a": SK}, [q, w2])
    e2, _ = d.rule("esort", {"g": G2, "s": "[[P]]", "d": G1, "n": K}, [w2])
    q2, _ = d.rule("tconv", {"g": G2, "t": V1, "a": SKP, "b": SK, "n": suc(K)}, [s2, e2])
    m0 = imax(L0, K)
    p1, _ = d.rule("tpi", {"g": G1, "a": NEQ, "b": V1, "m": L0, "n": K}, [f, q2])
    m1 = imax(suc(K), m0)
    p2, c2 = d.rule("tpi", {"g": "G", "a": SK, "b": "[[PI %s ,, %s]]" % (NEQ, V1), "m": suc(K), "n": m0}, [j1, p1])
    assert c2 == X("[[JTY G ,, %s ,, [[SORT %s]]]]" % (TCH, m1.s)), "TCH"
    p.done()
    return m1


# ------------------------------------------------------------------ Quot.sound
WK = lambda x: "[[SUB %s ,, [[P]]]]" % x
SB_ = lambda t, s: "[[SUB %s ,, %s]]" % (t, s)
EXT = lambda s, t: "[[EXT %s ,, %s]]" % (s, t)
PI = lambda a, b: "[[PI %s ,, %s]]" % (a, b)
APP = lambda f, t: "[[APP %s ,, %s]]" % (f, t)
RT = lambda x: PI(x, PI(WK(x), S0))
Q_, P_, ID = "[[Q]]", "[[P]]", "[[ID]]"
ONE = suc(L0)


class QS:
    """the derivation steps that recur in the typing of Quot.sound, at sort ` K ` """

    def __init__(self, d, K):
        self.d, self.K = d, K
        self.SK = "[[SORT K]]"
        self.LR = imax(K, imax(K, ONE))

    def r(self, *a):
        return self.d.rule(*a)[0]

    def conv_sk(self, g, t, a, s, dd, ty_lab, sb_lab):
        """from TY g t ( SUB SK s ) ( ty_lab ) and SB g s dd ( sb_lab ): TY g t SK"""
        K, SK = self.K, self.SK
        e = self.r("esort", {"g": g, "s": s, "d": dd, "n": K}, [sb_lab])
        return self.r("tconv", {"g": g, "t": t, "a": SB_(SK, s), "b": SK, "n": suc(K)}, [ty_lab, e])

    def wk_sk(self, d, c, sw, x, tx):
        """TY ( d . c ) ( WK x ) SK from TY d x SK and SB ( d . c ) P d"""
        g = cons(d, c)
        t = self.r("tsub", {"g": g, "d": d, "s": P_, "t": x, "a": self.SK}, [tx, sw])
        return self.conv_sk(g, WK(x), None, P_, d, t, sw)

    def lift_sub(self, g, s, d, x, sb, tx):
        """from SB g s d and TY d x SK: the lifted substitution SB ( g . SUB x s ) ( EXT ( SUB s P ) Q ) ( d . x )"""
        K, SK = self.K, self.SK
        xs = SB_(x, s)
        t0 = self.r("tsub", {"g": g, "d": d, "s": s, "t": x, "a": SK}, [tx, sb])
        txs = self.conv_sk(g, xs, None, s, d, t0, sb)
        g2 = cons(g, xs)
        sw = self.r("swk", {"g": g, "a": xs, "n": K}, [txs])
        sc = self.r("scomp", {"g": g2, "d": g, "e": d, "s": P_, "t": s}, [sw, sb])
        tv = self.r("tvar", {"g": g, "a": xs, "n": K}, [txs])
        ec = self.r("esubcomp", {"g": g2, "d": g, "e": d, "s": P_, "u": s, "t": x, "a": SK}, [tx, sb, sw])
        es = self.r("esort", {"g": g2, "s": SB_(s, P_), "d": d, "n": K}, [sc])
        ec2 = self.r("econv", {"g": g2, "t": WK(xs), "u": SB_(x, SB_(s, P_)), "a": SB_(SK, SB_(s, P_)), "b": SK, "n": suc(K)}, [ec, es])
        tv2 = self.r("tconv", {"g": g2, "t": Q_, "a": WK(xs), "b": SB_(x, SB_(s, P_)), "n": K}, [tv, ec2])
        se = self.r("sext", {"g": g2, "d": d, "s": SB_(s, P_), "a": x, "t": Q_, "n": K}, [sc, tx, tv2])
        return dict(g2=g2, txs=txs, sw=sw, sc=sc, se=se)

    def ctx(self, g, a, cg, ta, n):
        return self.r("ccons", {"g": g, "a": a, "n": n}, [cg, ta])

    def sub_pi_s0(self, g, cg, s, d, x, sb, tx, ts0):
        """EQ g ( SUB ( PI x S0 ) s ) ( PI ( SUB x s ) S0 ) ( SORT imax ( K , 1 ) )"""
        K = self.K
        ep = self.r("episub", {"g": g, "s": s, "d": d, "a": x, "b": S0, "m": K, "n": ONE}, [sb, tx, ts0])
        L = self.lift_sub(g, s, d, x, sb, tx)
        s2 = EXT(SB_(s, P_), Q_)
        eb = self.r("esort", {"g": L["g2"], "s": s2, "d": cons(d, x), "n": L0}, [L["se"]])
        er = self.r("erefl", {"g": g, "t": SB_(x, s), "a": self.SK}, [L["txs"]])
        e2 = self.r("epi", {"g": g, "a": SB_(x, s), "c": SB_(x, s), "b": SB_(S0, s2), "d": S0, "m": K, "n": ONE}, [er, eb])
        r = self.r("etrans", {"g": g, "t": SB_(PI(x, S0), s), "u": PI(SB_(x, s), SB_(S0, s2)), "v": PI(SB_(x, s), S0), "a": "[[SORT %s]]" % imax(K, ONE).s}, [ep, e2])
        L["eq"] = r
        L["cg2"] = self.ctx(g, SB_(x, s), cg, L["txs"], K)
        return L

    def dom_pi_s0(self, g, cg2, a, c, eac):
        """EQ g ( PI a S0 ) ( PI c S0 ) from EQ g a c SK ( eac ), with CTX ( g . a ) ( cg2 )"""
        K = self.K
        ts = self.r("tsort", {"g": cons(g, a), "n": L0}, [cg2])
        er = self.r("erefl", {"g": cons(g, a), "t": S0, "a": "[[SORT %s]]" % ONE.s}, [ts])
        return self.r("epi", {"g": g, "a": a, "c": c, "b": S0, "d": S0, "m": K, "n": ONE}, [eac, er])

    def rt_parts(self, d, cd, x, tx):
        """typing of RT x at d : CTX ( d . x ) , TY ( d . x ) ( WK x ) SK , TY ( d . x . WK x ) S0 S1 , TY ( d . x ) ( PI ( WK x ) S0 ) , TY d ( RT x )"""
        K, SK = self.K, self.SK
        dx = cons(d, x)
        cdx = self.ctx(d, x, cd, tx, K)
        sw = self.r("swk", {"g": d, "a": x, "n": K}, [tx])
        twx = self.wk_sk(d, x, sw, x, tx)
        cdxw = self.ctx(dx, WK(x), cdx, twx, K)
        ts0 = self.r("tsort", {"g": cons(dx, WK(x)), "n": L0}, [cdxw])
        tB = self.r("tpi", {"g": dx, "a": WK(x), "b": S0, "m": K, "n": ONE}, [twx, ts0])
        tRT = self.r("tpi", {"g": d, "a": x, "b": PI(WK(x), S0), "m": K, "n": imax(K, ONE)}, [tx, tB])
        return dict(cdx=cdx, swx=sw, twx=twx, cdxw=cdxw, ts0=ts0, tB=tB, tRT=tRT)

    def wkrt(self, d, cd, c, nc, tc, sw, x, tx, pr):
        """EQ ( d . c ) ( WK ( RT x ) ) ( RT ( WK x ) ) ( SORT LR )"""
        K, SK = self.K, self.SK
        g = cons(d, c)
        B = PI(WK(x), S0)
        ep = self.r("episub", {"g": g, "s": P_, "d": d, "a": x, "b": B, "m": K, "n": imax(K, ONE)}, [sw, tx, pr["tB"]])
        cg = self.ctx(d, c, cd, tc, nc)
        L = self.lift_sub(g, P_, d, x, sw, tx)          # g1 = g . WK x , se : SB g1 s1 ( d . x )
        g1 = L["g2"]
        cg1 = self.ctx(g, WK(x), cg, L["txs"], K)
        s1 = EXT(SB_(P_, P_), Q_)
        M = self.sub_pi_s0(g1, cg1, s1, cons(d, x), WK(x), L["se"], pr["twx"], pr["ts0"])
        # the domain: SUB ( WK x ) s1 = WK ( WK x )
        e1 = self.r("ewkext", {"g": g1, "s": SB_(P_, P_), "t": Q_, "d": d, "a": x, "u": x, "b": SK}, [L["se"], tx])
        e2 = self.r("esubcomp", {"g": g1, "d": g, "e": d, "s": P_, "u": P_, "t": x, "a": SK}, [tx, sw, L["sw"]])
        e3 = self.r("esym", {"g": g1, "t": WK(WK(x)), "u": SB_(x, SB_(P_, P_)), "a": SB_(SK, SB_(P_, P_))}, [e2])
        e4 = self.r("etrans", {"g": g1, "t": SB_(WK(x), s1), "u": SB_(x, SB_(P_, P_)), "v": WK(WK(x)), "a": SB_(SK, SB_(P_, P_))}, [e1, e3])
        es = self.r("esort", {"g": g1, "s": SB_(P_, P_), "d": d, "n": K}, [L["sc"]])
        e5 = self.r("econv", {"g": g1, "t": SB_(WK(x), s1), "u": WK(WK(x)), "a": SB_(SK, SB_(P_, P_)), "b": SK, "n": suc(K)}, [e4, es])
        e6 = self.dom_pi_s0(g1, M["cg2"], SB_(WK(x), s1), WK(WK(x)), e5)
        LS = "[[SORT %s]]" % imax(K, ONE).s
        e7 = self.r("etrans", {"g": g1, "t": SB_(B, s1), "u": PI(SB_(WK(x), s1), S0), "v": PI(WK(WK(x)), S0), "a": LS}, [M["eq"], e6])
        er = self.r("erefl", {"g": g, "t": WK(x), "a": SK}, [L["txs"]])
        e8 = self.r("epi", {"g": g, "a": WK(x), "c": WK(x), "b": SB_(B, s1), "d": PI(WK(WK(x)), S0), "m": K, "n": imax(K, ONE)}, [er, e7])
        return self.r("etrans", {"g": g, "t": WK(RT(x)), "u": PI(WK(x), SB_(B, s1)), "v": RT(WK(x)), "a": "[[SORT %s]]" % self.LR.s}, [ep, e8]), cg


def gen_lqsty():
    """|- [[JTY G TQS S]] e. LDer from |- [[JCTX G]] e. LDer , |- G e. LW , |- K e. _om"""
    p = P("lqsty", "The encoding of Quot.sound at level ` K ` is a proposition, in every derivable context.",
          ["lqsty.1 |- [[JCTX G]] e. LDer", "lqsty.2 |- G e. LW", "lqsty.3 |- K e. _om"])
    gv = p.st("elexi", ["lqsty.2"], "G e. _V")
    kv = p.st("elexi", ["lqsty.3"], "K e. _V")
    kw = p.st("mp2an", [p.st("lwom", [], "_om e. LW"), "lqsty.3", p.st("lwel", [], "( ( _om e. LW /\\ K e. _om ) -> K e. LW )")], "K e. LW")
    d = Der(p, seth={"G": gv, "K": kv}, lw=["lqsty.2", kw])
    K = Lv("K", "var", lab={"V": kv, "om": "lqsty.3"})
    q = QS(d, K)
    r = q.r
    SK = q.SK
    cG = "lqsty.1"
    # H1 = G . SK , A1 = Q
    j1 = r("tsort", {"g": "G", "n": K}, [cG])
    H1 = cons("G", SK)
    c1 = q.ctx("G", SK, cG, j1, suc(K))
    sw1 = r("swk", {"g": "G", "a": SK, "n": suc(K)}, [j1])
    v1 = r("tvar", {"g": "G", "a": SK, "n": suc(K)}, [j1])
    A1 = Q_
    tA1 = q.conv_sk(H1, Q_, None, P_, "G", v1, sw1)
    pr1 = q.rt_parts(H1, c1, A1, tA1)
    R = RT(A1)
    # H2 = H1 . RT A1 , A2 = WK A1 , r : RT A2
    H2 = cons(H1, R)
    sw2 = r("swk", {"g": H1, "a": R, "n": q.LR}, [pr1["tRT"]])
    A2 = WK(A1)
    tA2 = q.wk_sk(H1, R, sw2, A1, tA1)
    r2 = r("tvar", {"g": H1, "a": R, "n": q.LR}, [pr1["tRT"]])
    e2, c2 = q.wkrt(H1, c1, R, q.LR, pr1["tRT"], sw2, A1, tA1, pr1)
    r2 = r("tconv", {"g": H2, "t": Q_, "a": WK(R), "b": RT(A2), "n": q.LR}, [r2, e2])
    pr2 = q.rt_parts(H2, c2, A2, tA2)
    # H3 = H2 . A2 , a : A3
    H3 = cons(H2, A2)
    sw3 = r("swk", {"g": H2, "a": A2, "n": K}, [tA2])
    A3 = WK(A2)
    tA3 = q.wk_sk(H2, A2, sw3, A2, tA2)
    a3 = r("tvar", {"g": H2, "a": A2, "n": K}, [tA2])
    r3 = r("tsub", {"g": H3, "d": H2, "s": P_, "t": Q_, "a": RT(A2)}, [r2, sw3])
    e3, c3 = q.wkrt(H2, c2, A2, K, tA2, sw3, A2, tA2, pr2)
    r3 = r("tconv", {"g": H3, "t": V1, "a": WK(RT(A2)), "b": RT(A3), "n": q.LR}, [r3, e3])
    pr3 = q.rt_parts(H3, c3, A3, tA3)
    # H4 = H3 . A3 , b : A4 , a : A4 , r : RT A4
    H4 = cons(H3, A3)
    sw4 = r("swk", {"g": H3, "a": A3, "n": K}, [tA3])
    A4 = WK(A3)
    tA4 = q.wk_sk(H3, A3, sw4, A3, tA3)
    b4 = r("tvar", {"g": H3, "a": A3, "n": K}, [tA3])
    a4 = r("tsub", {"g": H4, "d": H3, "s": P_, "t": Q_, "a": A3}, [a3, sw4])
    r4 = r("tsub", {"g": H4, "d": H3, "s": P_, "t": V1, "a": RT(A3)}, [r3, sw4])
    e4, c4 = q.wkrt(H3, c3, A3, K, tA3, sw4, A3, tA3, pr3)
    V2_ = WK(V1)
    r4 = r("tconv", {"g": H4, "t": V2_, "a": WK(RT(A3)), "b": RT(A4), "n": q.LR}, [r4, e4])
    pr4 = q.rt_parts(H4, c4, A4, tA4)
    # r a b : Prop at H4
    sid4 = r("sid", {"g": H4}, [c4])
    esi = r("esubid", {"g": H4, "t": A4, "a": SK}, [tA4])
    esi2 = r("esym", {"g": H4, "t": SB_(A4, ID), "u": A4, "a": SK}, [esi])

    def ext_id(t, tt):
        """SB H4 ( EXT ID t ) ( H4 . A4 ) from TY H4 t A4"""
        t2 = r("tconv", {"g": H4, "t": t, "a": A4, "b": SB_(A4, ID), "n": K}, [tt, esi2])
        return r("sext", {"g": H4, "d": H4, "s": ID, "a": A4, "t": t, "n": K}, [sid4, tA4, t2])
    ap1 = r("tapp", {"g": H4, "f": V2_, "a": A4, "b": PI(WK(A4), S0), "t": V1}, [r4, a4])
    sa = EXT(ID, V1)
    sea = ext_id(V1, a4)
    M = q.sub_pi_s0(H4, c4, sa, cons(H4, A4), WK(A4), sea, pr4["twx"], pr4["ts0"])
    w1 = r("ewkext", {"g": H4, "s": ID, "t": V1, "d": H4, "a": A4, "u": A4, "b": SK}, [sea, tA4])
    esd = r("esort", {"g": H4, "s": ID, "d": H4, "n": K}, [sid4])
    w2 = r("econv", {"g": H4, "t": SB_(WK(A4), sa), "u": SB_(A4, ID), "a": SB_(SK, ID), "b": SK, "n": suc(K)}, [w1, esd])
    w3 = r("etrans", {"g": H4, "t": SB_(WK(A4), sa), "u": SB_(A4, ID), "v": A4, "a": SK}, [w2, esi])
    w4 = q.dom_pi_s0(H4, M["cg2"], SB_(WK(A4), sa), A4, w3)
    LS = "[[SORT %s]]" % imax(K, ONE).s
    w5 = r("etrans", {"g": H4, "t": SB_(PI(WK(A4), S0), sa), "u": PI(SB_(WK(A4), sa), S0), "v": PI(A4, S0), "a": LS}, [M["eq"], w4])
    ap1 = r("tconv", {"g": H4, "t": APP(V2_, V1), "a": SB_(PI(WK(A4), S0), sa), "b": PI(A4, S0), "n": imax(K, ONE)}, [ap1, w5])
    RAB = APP(APP(V2_, V1), Q_)
    ap2 = r("tapp", {"g": H4, "f": APP(V2_, V1), "a": A4, "b": S0, "t": Q_}, [ap1, b4])
    seb = ext_id(Q_, b4)
    eb = r("esort", {"g": H4, "s": EXT(ID, Q_), "d": cons(H4, A4), "n": L0}, [seb])
    tR = r("tconv", {"g": H4, "t": RAB, "a": SB_(S0, EXT(ID, Q_)), "b": S0, "n": ONE}, [ap2, eb])
    # H5 = H4 . RAB : Quot.mk A r a = Quot.mk A r b
    H5 = cons(H4, RAB)
    sw5 = r("swk", {"g": H4, "a": RAB, "n": L0}, [tR])
    A5 = WK(A4)
    tA5 = q.wk_sk(H4, RAB, sw5, A4, tA4)
    a5 = r("tsub", {"g": H5, "d": H4, "s": P_, "t": V1, "a": A4}, [a4, sw5])
    b5 = r("tsub", {"g": H5, "d": H4, "s": P_, "t": Q_, "a": A4}, [b4, sw5])
    r5 = r("tsub", {"g": H5, "d": H4, "s": P_, "t": V2_, "a": RT(A4)}, [r4, sw5])
    e5, c5 = q.wkrt(H4, c4, RAB, L0, tR, sw5, A4, tA4, pr4)
    V3_ = WK(V2_)
    r5 = r("tconv", {"g": H5, "t": V3_, "a": WK(RT(A4)), "b": RT(A5), "n": q.LR}, [r5, e5])
    QU = "[[QUOT %s ,, %s]]" % (A5, V3_)
    MKa = "[[QMK %s ,, %s ,, %s]]" % (A5, V3_, V2_)
    MKb = "[[QMK %s ,, %s ,, %s]]" % (A5, V3_, V1)
    qf = r("qform", {"g": H5, "a": A5, "c": V3_, "n": K}, [tA5, r5])
    m1 = r("qmk", {"g": H5, "a": A5, "c": V3_, "t": V2_, "n": K}, [tA5, r5, a5])
    m2 = r("qmk", {"g": H5, "a": A5, "c": V3_, "t": V1, "n": K}, [tA5, r5, b5])
    M5 = "[[EQ %s ,, %s]]" % (MKa, MKb)
    tM = r("eqform", {"g": H5, "a": QU, "t": MKa, "u": MKb, "n": K}, [qf, m1, m2])
    n5 = imax(L0, L0)
    B5 = PI(RAB, M5)
    p5 = r("tpi", {"g": H4, "a": RAB, "b": M5, "m": L0, "n": L0}, [tR, tM])
    n4 = imax(K, n5)
    B4 = PI(A3, B5)
    p4 = r("tpi", {"g": H3, "a": A3, "b": B5, "m": K, "n": n5}, [tA3, p5])
    n3 = imax(K, n4)
    B3 = PI(A2, B4)
    p3 = r("tpi", {"g": H2, "a": A2, "b": B4, "m": K, "n": n4}, [tA2, p4])
    n2 = imax(q.LR, n3)
    B2 = PI(R, B3)
    p2 = r("tpi", {"g": H1, "a": R, "b": B3, "m": q.LR, "n": n3}, [pr1["tRT"], p3])
    n1 = imax(suc(K), n2)
    p1, c1_ = d.rule("tpi", {"g": "G", "a": SK, "b": B2, "m": suc(K), "n": n2}, [j1, p2])
    TQS = PI(SK, B2)
    assert c1_ == X("[[JTY G ,, %s ,, [[SORT %s]]]]" % (TQS, n1.s)), "TQS"
    p.done()
    return TQS, n1


# ------------------------------------------------------------------ the context of lconsax3
def TQSf(kv):
    SK = "[[SORT %s]]" % kv
    A2, A3 = WK(Q_), WK(WK(Q_))
    A5 = WK(WK(WK(WK(Q_))))
    V2_, V3_ = WK(V1), WK(WK(V1))
    RAB = APP(APP(V2_, V1), Q_)
    M5 = "[[EQ [[QMK %s ,, %s ,, %s]] ,, [[QMK %s ,, %s ,, %s]]]]" % (A5, V3_, V2_, A5, V3_, V1)
    return PI(SK, PI(RT(Q_), PI(A2, PI(A3, PI(RAB, M5)))))


TCHf = lambda kv: "[[PI [[SORT %s]] ,, [[PI [[NE [[Q]]]] ,, [[V1]]]]]]" % kv


def gen_lax3(mpe, nqs, mch):
    E0 = "[[EPS]]"
    G1 = cons(E0, TPE)
    G2 = lambda kv: cons(G1, TQSf(kv))
    G3 = lambda kv: cons(G2(kv), TCHf(kv))
    p = P("lax3ctxi", "The context that assumes propext, Quot.sound at level ` K ` and Classical.choice at level ` K ` is derivable.",
          ["lax3ctxi.1 |- K e. _om"])
    kv = p.st("elexi", ["lax3ctxi.1"], "K e. _V")
    kw = p.st("mp2an", [p.st("lwom", [], "_om e. LW"), "lax3ctxi.1", p.st("lwel", [], "( ( _om e. LW /\\ K e. _om ) -> K e. LW )")], "K e. LW")
    d = Der(p, seth={"K": kv}, lw=[kw])
    K = Lv("K", "var", lab={"V": kv, "om": "lax3ctxi.1"})
    mpe, nqs, mch = relab(mpe, K), relab(nqs, K), relab(mch, K)
    c0 = p.st("mp2an", [p.st("0ss", [], "(/) C_ LDer"), p.st("!lw", [], "%s e. LW" % X("[[JCTX %s]]" % E0)),
                        p.st("ldercnil", [], "( ( (/) C_ LDer /\\ %s e. LW ) -> %s e. LDer )" % (X("[[JCTX %s]]" % E0), X("[[JCTX %s]]" % E0)))],
              "%s e. LDer" % X("[[JCTX %s]]" % E0))
    ew = p.st("!lw", [], "%s e. LW" % X(E0))
    tp = p.st("lpety", [c0, ew], "%s e. LDer" % X("[[JTY %s ,, %s ,, [[SORT %s]]]]" % (E0, TPE, mpe.s)))
    c1, _ = d.rule("ccons", {"g": E0, "a": TPE, "n": mpe}, [c0, tp])
    g1w = p.st("!lw", [], "%s e. LW" % X(G1))
    tq = p.st("lqsty", [c1, g1w, "lax3ctxi.1"], "%s e. LDer" % X("[[JTY %s ,, %s ,, [[SORT %s]]]]" % (G1, TQSf("K"), nqs.s)))
    c2, _ = d.rule("ccons", {"g": G1, "a": TQSf("K"), "n": nqs}, [c1, tq])
    g2w = p.st("!lw", [kw], "%s e. LW" % X(G2("K")))
    tc = p.st("lchty", [c2, g2w, "lax3ctxi.1"], "%s e. LDer" % X("[[JTY %s ,, %s ,, [[SORT %s]]]]" % (G2("K"), TCHf("K"), mch.s)))
    c3, cc = d.rule("ccons", {"g": G2("K"), "a": TCHf("K"), "n": mch}, [c2, tc])
    assert cc == X("[[JCTX %s]]" % G3("K"))
    p.done()
    # deduction form for a level variable k (dedth)
    p = P("lax3ctx", "The context of ` lconsax3 ` (propext, Quot.sound.{k}, Classical.choice.{k}) is derivable, for every level ` k ` .")
    IF = "if ( k e. _om , k , (/) )"
    JK = X("[[JCTX %s]]" % G3("k"))
    JI = X("[[JCTX %s]]" % G3(IF))
    e1 = p.st("elimel", [p.st("peano1", [], "(/) e. _om")], "%s e. _om" % IF)
    e2 = p.st("lax3ctxi", [e1], "%s e. LDer" % JI)
    e3 = p.st("!cong", [], "( k = %s -> ( %s e. LDer <-> %s e. LDer ) )" % (IF, JK, JI))
    p.st("dedth", [e3, e2], "( k e. _om -> %s e. LDer )" % JK)
    p.done()
    p = P("lconsax3w", "Main theorem with the axioms, with the context's well-formedness: for every level ` k ` , the context of propext, Quot.sound.{k} and Classical.choice.{k} is derivable and no term is derivably a proof of (forall A : Prop, A) in it.")
    JF = X("[[JTY %s ,, e ,, [[FALSE]]]]" % G3("k"))
    a = p.st("lax3ctx", [], "( k e. _om -> %s e. LDer )" % JK)
    b = p.st("lconsax3", [], "( k e. _om -> -. %s e. LDer )" % JF)
    p.st("jca", [a, b], "( k e. _om -> ( %s e. LDer /\\ -. %s e. LDer ) )" % (JK, JF))
    p.done()


if __name__ == "__main__":
    mpe = gen_lpety()
    mch = gen_lchty()
    _, nqs = gen_lqsty()
    gen_lax3(mpe, nqs, mch)
    open("l9y.msrc", "w").write("\n".join(kh.L) + "\n")
