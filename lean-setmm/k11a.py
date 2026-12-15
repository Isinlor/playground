#!/usr/bin/env python3
"""Stage E, closedness and scope (part a): arithmetic helpers and the
behaviour of ClosedN and of the constants of an expression under liftN, inst
and instL (Lean4Lean's ClosedN.liftN, ClosedN.instN, ...).  Writes k11a.msrc."""
from kh import P, L, LV, OMM
from kind import *

LWM = "( LW ^m _om )"


class G:
    """robust conjunct accessor: get(H, path) proves ( H -> part ) by simpld/simprd from id"""

    def __init__(self, p):
        self.p = p
        self.memo = {}

    def get(self, H, Hs, path):
        """Hs: nested tuple structure of H; path: list of 0/1"""
        key = (H, tuple(path))
        if key in self.memo:
            return self.memo[key]
        if not path:
            lab = self.p.st("id", [], "( %s -> %s )" % (H, H))
        else:
            prev = self.get(H, Hs, path[:-1])
            node = Hs
            for i in path[:-1]:
                node = node[i]
            part = node[path[-1]]
            lab = self.p.st("simpld" if path[-1] == 0 else "simprd", [prev], "( %s -> %s )" % (H, s(part)))
        self.memo[key] = lab
        return lab


def s(t):
    """string of a nested pair structure"""
    if isinstance(t, str):
        return t
    return "( %s /\\ %s )" % (s(t[0]), s(t[1]))


# ------------------------------------------------------------------ helpers
p = P("kuunin", "The union of a nonzero natural number is a natural number below it.")
p.st("nnuni", [], "( N e. _om -> U. N e. _om )", "1")
p.st("adantr", ["1"], "( ( N e. _om /\\ N =/= (/) ) -> U. N e. _om )", "2")
p.st("sucidg", [], "( U. N e. _om -> U. N e. suc U. N )", "3")
p.st("syl", ["2", "3"], "( ( N e. _om /\\ N =/= (/) ) -> U. N e. suc U. N )", "4")
p.st("kusucuni", [], "( ( N e. _om /\\ N =/= (/) ) -> suc U. N = N )", "5")
p.st("eleqtrd", ["4", "5"], "( ( N e. _om /\\ N =/= (/) ) -> U. N e. N )", "6")
p.st("jca", ["2", "6"], "( ( N e. _om /\\ N =/= (/) ) -> ( U. N e. _om /\\ U. N e. N ) )", "7")
p.done()

p = P("ku1oa", "Adding one on the left is the successor, for natural numbers.")
p.st("1onn", [], "1o e. _om", "1")
p.st("nnacom", [], "( ( 1o e. _om /\\ N e. _om ) -> ( 1o +o N ) = ( N +o 1o ) )", "2")
p.st("mpan", ["1", "2"], "( N e. _om -> ( 1o +o N ) = ( N +o 1o ) )", "3")
p.st("nnon", [], "( N e. _om -> N e. On )", "4")
p.st("oa1suc", [], "( N e. On -> ( N +o 1o ) = suc N )", "5")
p.st("syl", ["4", "5"], "( N e. _om -> ( N +o 1o ) = suc N )", "6")
p.st("eqtrd", ["3", "6"], "( N e. _om -> ( 1o +o N ) = suc N )", "7")
p.done()

p = P("kuunisuc", "The union of a successor natural number.")
p.st("nnord", [], "( N e. _om -> Ord N )", "1")
p.st("ordunisuc", [], "( Ord N -> U. suc N = N )", "2")
p.st("syl", ["1", "2"], "( N e. _om -> U. suc N = N )", "3")
p.done()

BV, SO, CO = "<. (/) , i >.", "<. 1o , l >.", "<. 2o , <. c , u >. >."
VEX = {"i": "vex", "l": "vex", "c": "vex", "u": "vex", "a": "vex", "b": "vex"}


def vex(p, v):
    return p.st("vex", [], "%s e. _V" % v)


def bin_parts(op):
    return ("a", "b")


# ------------------------------------------------------------------ KNm monotone
def gen_knmss():
    p = P("knmss", "The constants of an expression lie in every superset of a set containing them.")
    t = T(p)
    ka = "( ( M e. ~P _om /\\ Y e. ~P _om ) /\\ M C_ Y )"
    PHf = lambda w: "( %s -> %s )" % (NMk(w, "M"), NMk(w, "Y"))
    ind = Ind(p, ka, [], lambda w, v: PHf(w))
    out = {}
    # leaves bv, so: KNm = 1o at Y
    for key, w, eq, var, sort in (("bv", BV, "knmbv", "i", "i e. _om"), ("so", SO, "knmsv", "l", "l e. %s" % LV)):
        H = "( %s /\\ %s )" % (ka, sort)
        y0 = p.st("simpl", [], "( %s -> %s )" % (H, ka))
        y1 = p.st("simpld", [y0], "( %s -> ( M e. ~P _om /\\ Y e. ~P _om ) )" % H)
        y2 = p.st("simprd", [y1], "( %s -> Y e. ~P _om )" % H)
        e = p.st(eq, [vex(p, var)], "( Y e. ~P _om -> ( ( KNm ` %s ) ` Y ) = 1o )" % w)
        v = p.st("syl", [y2, e], "( %s -> %s )" % (H, NMk(w, "Y")))
        out[key] = p.st("a1d", [v], "( %s -> %s )" % (H, PHf(w)))
    # const
    H = "( %s /\\ ( c e. _om /\\ u e. %s ) )" % (ka, OMM)
    H2 = "( %s /\\ %s )" % (H, NMk(CO, "M"))
    k0 = p.st("simpl", [], "( %s -> %s )" % (H2, H))
    k1 = p.st("simpld", [k0], "( %s -> %s )" % (H2, ka))
    k2 = p.st("simpld", [k1], "( %s -> ( M e. ~P _om /\\ Y e. ~P _om ) )" % H2)
    km = p.st("simpld", [k2], "( %s -> M e. ~P _om )" % H2)
    ky = p.st("simprd", [k2], "( %s -> Y e. ~P _om )" % H2)
    ks = p.st("simprd", [k1], "( %s -> M C_ Y )" % H2)
    cv, uv = vex(p, "c"), vex(p, "u")
    em = p.st("knmcv", [cv, uv], "( M e. ~P _om -> ( ( KNm ` %s ) ` M ) = if ( c e. M , 1o , (/) ) )" % CO)
    em2 = p.st("syl", [km, em], "( %s -> ( ( KNm ` %s ) ` M ) = if ( c e. M , 1o , (/) ) )" % (H2, CO))
    hv = p.st("simpr", [], "( %s -> %s )" % (H2, NMk(CO, "M")))
    cm = t.cond(H2, em2, hv, "( ( KNm ` %s ) ` M )" % CO, "c e. M")
    cy = p.st("sseldd", [ks, cm], "( %s -> c e. Y )" % H2)
    ey = p.st("knmcv", [cv, uv], "( Y e. ~P _om -> ( ( KNm ` %s ) ` Y ) = if ( c e. Y , 1o , (/) ) )" % CO)
    ey2 = p.st("syl", [ky, ey], "( %s -> ( ( KNm ` %s ) ` Y ) = if ( c e. Y , 1o , (/) ) )" % (H2, CO))
    r = t.val(H2, ey2, cy, "( ( KNm ` %s ) ` Y )" % CO, "c e. Y")
    out["co"] = p.st("ex", [r], "( %s -> %s )" % (H, PHf(CO)))
    # binary
    D = ind.bin_ctx()
    labs = {}
    av, bv = vex(p, "a"), vex(p, "b")
    for op, eqlab in (("app", "knmav"), ("lam", "knmlv"), ("pi", "knmfv")):
        w = node(op, "a", "b")
        H2 = "( %s /\\ %s )" % (D, NMk(w, "M"))
        k0 = p.st("simpl", [], "( %s -> %s )" % (H2, D))
        k1 = p.st("simpld", [k0], "( %s -> %s )" % (H2, ka))
        k2 = p.st("simpld", [k1], "( %s -> ( M e. ~P _om /\\ Y e. ~P _om ) )" % H2)
        km = p.st("simpld", [k2], "( %s -> M e. ~P _om )" % H2)
        ky = p.st("simprd", [k2], "( %s -> Y e. ~P _om )" % H2)
        cnd = lambda Z: "( %s /\\ %s )" % (NMk("a", Z), NMk("b", Z))
        em = p.st(eqlab, [av, bv], "( M e. ~P _om -> ( ( KNm ` %s ) ` M ) = if ( %s , 1o , (/) ) )" % (w, cnd("M")))
        em2 = p.st("syl", [km, em], "( %s -> ( ( KNm ` %s ) ` M ) = if ( %s , 1o , (/) ) )" % (H2, w, cnd("M")))
        hv = p.st("simpr", [], "( %s -> %s )" % (H2, NMk(w, "M")))
        cm = t.cond(H2, em2, hv, "( ( KNm ` %s ) ` M )" % w, cnd("M"))
        res = []
        for x, side in (("a", "simpld"), ("b", "simprd")):
            hx = p.st(side, [cm], "( %s -> %s )" % (H2, NMk(x, "M")))
            ihx = ind.ih(H2, x, {}, [])
            res.append(p.st("mpd", [hx, ihx], "( %s -> %s )" % (H2, NMk(x, "Y"))))
        cy = p.st("jca", res, "( %s -> %s )" % (H2, cnd("Y")))
        ey = p.st(eqlab, [av, bv], "( Y e. ~P _om -> ( ( KNm ` %s ) ` Y ) = if ( %s , 1o , (/) ) )" % (w, cnd("Y")))
        ey2 = p.st("syl", [ky, ey], "( %s -> ( ( KNm ` %s ) ` Y ) = if ( %s , 1o , (/) ) )" % (H2, w, cnd("Y")))
        r = t.val(H2, ey2, cy, "( ( KNm ` %s ) ` Y )" % w, cnd("Y"))
        labs[op] = p.st("ex", [r], "( %s -> %s )" % (D, PHf(w)))
    b = ind.finish_bin(labs)
    ind.run(out["bv"], out["so"], out["co"], b)
    p.done()


gen_knmss()


def fap(c, lab, X, Y, F, arg):
    """lab: ( H -> X = Y ) => ( H -> ( ( F ` X ) ` arg ) = ( ( F ` Y ) ` arg ) )"""
    cg = c.p.st("!cong", [], "( %s = %s -> ( ( %s ` %s ) ` %s ) = ( ( %s ` %s ) ` %s ) )" % (X, Y, F, X, arg, F, Y, arg))
    return c.st("syl", [lab, cg], "( ( %s ` %s ) ` %s ) = ( ( %s ` %s ) ` %s )" % (F, X, arg, F, Y, arg))


def closed(c, rule, refs, stmt):
    return c.p.st(rule, refs, stmt)


def cnd2(F, x, y, j, j2=None):
    j2 = j2 or j
    return "( ( ( %s ` %s ) ` %s ) = 1o /\\ ( ( %s ` %s ) ` %s ) = 1o )" % (F, x, j, F, y, j2)


BINEQ = {"KNm": {"app": "knmav", "lam": "knmlv", "pi": "knmfv"},
         "KCl": {"app": "kclav", "lam": "kcllv", "pi": "kclfv"}}
LIFTEQ = {"app": "kliftap", "lam": "kliftlp", "pi": "kliftfp"}
INSTEQ = {"app": "kinstap", "lam": "kinstlp", "pi": "kinstfp"}
INSLEQ = {"app": "kinslav", "lam": "kinsllv", "pi": "kinslfv"}


# ------------------------------------------------------------------ KNm of instL
def gen_knminsl():
    p = P("knminsl", "Level instantiation does not change the constants of an expression.")
    ka_t = ("U e. %s" % LWM, "M e. ~P _om")
    ka = tstr(ka_t)
    lhs = lambda w: "( ( KNm ` %s ) ` M )" % INSL(w, "U")
    rhs = lambda w: "( ( KNm ` %s ) ` M )" % w
    PHf = lambda w: "%s = %s" % (lhs(w), rhs(w))
    ind = Ind(p, ka, [], lambda w, v: PHf(w))
    out = {}
    # bvar
    c = Ctx(p, (ka_t, "i e. _om"))
    e = p.st("kinslbv", [vex(p, "i")], "( U e. %s -> %s = %s )" % (LWM, INSL(BV, "U"), BV))
    e2 = c.st("syl", [c.get("U e. %s" % LWM), e], "%s = %s" % (INSL(BV, "U"), BV))
    out["bv"] = fap(c, e2, INSL(BV, "U"), BV, "KNm", "M")
    # sort
    c = Ctx(p, (ka_t, "l e. %s" % LV))
    S2 = "<. 1o , ( ( KInL ` l ) ` U ) >."
    e = p.st("kinslsv", [vex(p, "l")], "( U e. %s -> %s = %s )" % (LWM, INSL(SO, "U"), S2))
    e2 = c.st("syl", [c.get("U e. %s" % LWM), e], "%s = %s" % (INSL(SO, "U"), S2))
    f1 = fap(c, e2, INSL(SO, "U"), S2, "KNm", "M")
    n1 = p.st("knmsv", [p.st("fvex", [], "( ( KInL ` l ) ` U ) e. _V")], "( M e. ~P _om -> ( ( KNm ` %s ) ` M ) = 1o )" % S2)
    n1b = c.st("syl", [c.get("M e. ~P _om"), n1], "( ( KNm ` %s ) ` M ) = 1o" % S2)
    n2 = p.st("knmsv", [vex(p, "l")], "( M e. ~P _om -> %s = 1o )" % rhs(SO))
    n2b = c.st("syl", [c.get("M e. ~P _om"), n2], "%s = 1o" % rhs(SO))
    g = c.st("eqtrd", [f1, n1b], "%s = 1o" % lhs(SO))
    out["so"] = c.st("eqtr4d", [g, n2b], PHf(SO))
    # const
    c = Ctx(p, (ka_t, ("c e. _om", "u e. %s" % OMM)))
    MP = "( j e. _om |-> ( ( KInL ` ( u ` j ) ) ` U ) )"
    C2 = "<. 2o , <. c , %s >. >." % MP
    e = p.st("kinslcv", [vex(p, "c"), vex(p, "u")], "( U e. %s -> %s = %s )" % (LWM, INSL(CO, "U"), C2))
    e2 = c.st("syl", [c.get("U e. %s" % LWM), e], "%s = %s" % (INSL(CO, "U"), C2))
    f1 = fap(c, e2, INSL(CO, "U"), C2, "KNm", "M")
    mx = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % MP)
    n1 = p.st("knmcv", [vex(p, "c"), mx], "( M e. ~P _om -> ( ( KNm ` %s ) ` M ) = if ( c e. M , 1o , (/) ) )" % C2)
    n1b = c.st("syl", [c.get("M e. ~P _om"), n1], "( ( KNm ` %s ) ` M ) = if ( c e. M , 1o , (/) )" % C2)
    n2 = p.st("knmcv", [vex(p, "c"), vex(p, "u")], "( M e. ~P _om -> %s = if ( c e. M , 1o , (/) ) )" % rhs(CO))
    n2b = c.st("syl", [c.get("M e. ~P _om"), n2], "%s = if ( c e. M , 1o , (/) )" % rhs(CO))
    g = c.st("eqtrd", [f1, n1b], "%s = if ( c e. M , 1o , (/) )" % lhs(CO))
    out["co"] = c.st("eqtr4d", [g, n2b], PHf(CO))
    # binary
    D = ind.bin_ctx()
    labs = {}
    for op in ("app", "lam", "pi"):
        w = node(op, "a", "b")
        c = Ctx(p, (ka_t, (("a e. KEx", PHf("a")), ("b e. KEx", PHf("b")))))
        assert c.H == D
        IA, IB = INSL("a", "U"), INSL("b", "U")
        W2 = node(op, IA, IB)
        e = p.st(INSLEQ[op], [vex(p, "a"), vex(p, "b")], "( U e. %s -> %s = %s )" % (LWM, INSL(w, "U"), W2))
        e2 = c.st("syl", [c.get("U e. %s" % LWM), e], "%s = %s" % (INSL(w, "U"), W2))
        f1 = fap(c, e2, INSL(w, "U"), W2, "KNm", "M")
        k1 = p.st(BINEQ["KNm"][op], [p.st("fvex", [], "%s e. _V" % IA), p.st("fvex", [], "%s e. _V" % IB)],
                  "( M e. ~P _om -> ( ( KNm ` %s ) ` M ) = if ( %s , 1o , (/) ) )" % (W2, cnd2("KNm", IA, IB, "M")))
        k1b = c.st("syl", [c.get("M e. ~P _om"), k1], "( ( KNm ` %s ) ` M ) = if ( %s , 1o , (/) )" % (W2, cnd2("KNm", IA, IB, "M")))
        # rewrite the condition with the IH
        ia, ib = c.get(PHf("a")), c.get(PHf("b"))
        mid = "if ( %s , 1o , (/) )" % cnd2("KNm", "a", IB, "M")
        fin = "if ( %s , 1o , (/) )" % cnd2("KNm", "a", "b", "M")
        r1 = p.st("!cong", [], "( %s = %s -> if ( %s , 1o , (/) ) = %s )" % (lhs("a"), rhs("a"), cnd2("KNm", IA, IB, "M"), mid))
        r1b = c.st("syl", [ia, r1], "if ( %s , 1o , (/) ) = %s" % (cnd2("KNm", IA, IB, "M"), mid))
        r2 = p.st("!cong", [], "( %s = %s -> %s = %s )" % (lhs("b"), rhs("b"), mid, fin))
        r2b = c.st("syl", [ib, r2], "%s = %s" % (mid, fin))
        k2 = p.st(BINEQ["KNm"][op], [vex(p, "a"), vex(p, "b")], "( M e. ~P _om -> %s = %s )" % (rhs(w), fin))
        k2b = c.st("syl", [c.get("M e. ~P _om"), k2], "%s = %s" % (rhs(w), fin))
        g1 = c.st("eqtrd", [f1, k1b], "%s = if ( %s , 1o , (/) )" % (lhs(w), cnd2("KNm", IA, IB, "M")))
        g2 = c.st("eqtrd", [g1, r1b], "%s = %s" % (lhs(w), mid))
        g3 = c.st("eqtrd", [g2, r2b], "%s = %s" % (lhs(w), fin))
        labs[op] = c.st("eqtr4d", [g3, k2b], PHf(w))
    b = ind.finish_bin(labs)
    ind.run(out["bv"], out["so"], out["co"], b)
    p.done()


gen_knminsl()


def bineq_rewrite(p, c, F, op, X2a, X2b, xa, xb, arg, arg2, iha, ihb, lhs_full, eqlab_node, rhs_node_eq):
    """Common tail: given
       eqlab_node: ( H -> lhs_full = ( ( F ` node(op, X2a, X2b) ) ` arg ) )
       iha: ( H -> ( ( F ` X2a ) ` arg ) = ( ( F ` xa ) ` arg ) ), ihb similarly at arg2,
       rhs_node_eq: ( H -> ( ( F ` node(op, xa, xb) ) ` arg ) = if ( cnd , 1o , (/) ) ),
       returns ( H -> lhs_full = ( ( F ` node(op, xa, xb) ) ` arg ) )"""
    W2 = node(op, X2a, X2b)
    c0 = cnd2(F, X2a, X2b, arg, arg2)
    c1 = cnd2(F, xa, X2b, arg, arg2)
    c2 = cnd2(F, xa, xb, arg, arg2)
    k1 = p.st(BINEQ[F][op], [p.st("fvex", [], "%s e. _V" % X2a) if "`" in X2a else vex(p, X2a),
                            p.st("fvex", [], "%s e. _V" % X2b) if "`" in X2b else vex(p, X2b)],
              "( %s e. %s -> ( ( %s ` %s ) ` %s ) = if ( %s , 1o , (/) ) )" % (arg, "~P _om" if F == "KNm" else "_om", F, W2, arg, c0))
    k1b = c.st("syl", [c.get("%s e. %s" % (arg, "~P _om" if F == "KNm" else "_om")), k1], "( ( %s ` %s ) ` %s ) = if ( %s , 1o , (/) )" % (F, W2, arg, c0))
    r1 = p.st("!cong", [], "( ( ( %s ` %s ) ` %s ) = ( ( %s ` %s ) ` %s ) -> if ( %s , 1o , (/) ) = if ( %s , 1o , (/) ) )" % (F, X2a, arg, F, xa, arg, c0, c1))
    r1b = c.st("syl", [iha, r1], "if ( %s , 1o , (/) ) = if ( %s , 1o , (/) )" % (c0, c1))
    r2 = p.st("!cong", [], "( ( ( %s ` %s ) ` %s ) = ( ( %s ` %s ) ` %s ) -> if ( %s , 1o , (/) ) = if ( %s , 1o , (/) ) )" % (F, X2b, arg2, F, xb, arg2, c1, c2))
    r2b = c.st("syl", [ihb, r2], "if ( %s , 1o , (/) ) = if ( %s , 1o , (/) )" % (c1, c2))
    g1 = c.st("eqtrd", [eqlab_node, k1b], "%s = if ( %s , 1o , (/) )" % (lhs_full, c0))
    g2 = c.st("eqtrd", [g1, r1b], "%s = if ( %s , 1o , (/) )" % (lhs_full, c1))
    g3 = c.st("eqtrd", [g2, r2b], "%s = if ( %s , 1o , (/) )" % (lhs_full, c2))
    return c.st("eqtr4d", [g3, rhs_node_eq], "%s = ( ( %s ` %s ) ` %s )" % (lhs_full, F, node(op, xa, xb), arg))


# ------------------------------------------------------------------ KNm of liftN
def gen_knmlift():
    p = P("knmlift", "Lifting does not change the constants of an expression.")
    ka_t = ("N e. _om", "M e. ~P _om")
    ka = tstr(ka_t)
    lhs = lambda w, k: "( ( KNm ` %s ) ` M )" % LIFT(w, "N", k)
    rhs = lambda w: "( ( KNm ` %s ) ` M )" % w
    body = lambda w, v: "%s = %s" % (lhs(w, v["k"]), rhs(w))
    ind = Ind(p, ka, [("k", "_om")], body, ren={"k": "s"})
    out = {}
    # bvar
    base = "( %s /\\ i e. _om )" % ka
    c = Ctx(p, ((ka_t, "i e. _om"), "k e. _om"))
    V = "if ( i e. k , i , ( N +o i ) )"
    e = p.st("kliftbp", [vex(p, "i")], "( ( N e. _om /\\ k e. _om ) -> %s = <. (/) , %s >. )" % (LIFT(BV, "N", "k"), V))
    e2 = c.st("syl2anc", [c.get("N e. _om"), c.get("k e. _om"), e], "%s = <. (/) , %s >." % (LIFT(BV, "N", "k"), V))
    f1 = fap(c, e2, LIFT(BV, "N", "k"), "<. (/) , %s >." % V, "KNm", "M")
    vx = p.st("ifex", [vex(p, "i"), p.st("ovex", [], "( N +o i ) e. _V")], "%s e. _V" % V)
    n1 = p.st("knmbv", [vx], "( M e. ~P _om -> ( ( KNm ` <. (/) , %s >. ) ` M ) = 1o )" % V)
    n1b = c.st("syl", [c.get("M e. ~P _om"), n1], "( ( KNm ` <. (/) , %s >. ) ` M ) = 1o" % V)
    n2 = p.st("knmbv", [vex(p, "i")], "( M e. ~P _om -> %s = 1o )" % rhs(BV))
    n2b = c.st("syl", [c.get("M e. ~P _om"), n2], "%s = 1o" % rhs(BV))
    g = c.st("eqtrd", [f1, n1b], "%s = 1o" % lhs(BV, "k"))
    out["bv"] = ind.close_leaf(base, c.st("eqtr4d", [g, n2b], body(BV, {"k": "k"})), BV)
    # sort, const
    for key, w, eqn, vs, srt in (("so", SO, "kliftsp", ["l"], "l e. %s" % LV), ("co", CO, "kliftcp", ["c", "u"], ("c e. _om", "u e. %s" % OMM))):
        base = "( %s /\\ %s )" % (ka, tstr(srt))
        c = Ctx(p, ((ka_t, srt), "k e. _om"))
        e = p.st(eqn, [vex(p, v) for v in vs], "( ( N e. _om /\\ k e. _om ) -> %s = %s )" % (LIFT(w, "N", "k"), w))
        e2 = c.st("syl2anc", [c.get("N e. _om"), c.get("k e. _om"), e], "%s = %s" % (LIFT(w, "N", "k"), w))
        out[key] = ind.close_leaf(base, fap(c, e2, LIFT(w, "N", "k"), w, "KNm", "M"), w)
    # binary
    D = ind.bin_ctx()
    labs = {}
    for op in ("app", "lam", "pi"):
        w = node(op, "a", "b")
        c = Ctx(p, ((ka_t, (("a e. KEx", ind.PH("a", True)), ("b e. KEx", ind.PH("b", True)))), "k e. _om"))
        kk = c.get("k e. _om")
        k2 = "suc k" if BINDING[op] else "k"
        if BINDING[op]:
            kk2 = c.st("syl", [kk, p.st("peano2", [], "( k e. _om -> suc k e. _om )")], "suc k e. _om")
        else:
            kk2 = kk
        LA, LB = LIFT("a", "N", "k"), LIFT("b", "N", k2)
        W2 = node(op, LA, LB)
        e = p.st(LIFTEQ[op], [vex(p, "a"), vex(p, "b")], "( ( N e. _om /\\ k e. _om ) -> %s = %s )" % (LIFT(w, "N", "k"), W2))
        e2 = c.st("syl2anc", [c.get("N e. _om"), kk, e], "%s = %s" % (LIFT(w, "N", "k"), W2))
        f1 = fap(c, e2, LIFT(w, "N", "k"), W2, "KNm", "M")
        iha = ind.ih(c.H, "a", {"k": "k"}, [kk])
        ihb = ind.ih(c.H, "b", {"k": k2}, [kk2])
        cn = cnd2("KNm", "a", "b", "M")
        k3 = p.st(BINEQ["KNm"][op], [vex(p, "a"), vex(p, "b")], "( M e. ~P _om -> %s = if ( %s , 1o , (/) ) )" % (rhs(w), cn))
        k3b = c.st("syl", [c.get("M e. ~P _om"), k3], "%s = if ( %s , 1o , (/) )" % (rhs(w), cn))
        labs[op] = bineq_rewrite(p, c, "KNm", op, LA, LB, "a", "b", "M", "M", iha, ihb, lhs(w, "k"), f1, k3b)
    b = ind.finish_bin(labs)
    R = ind.run(out["bv"], out["so"], out["co"], b)
    wrap(p, R, ind, "A", (("A e. KEx", "N e. _om"), ("M e. ~P _om", "K e. _om")),
         lambda c: c.st("jca", [c.get("N e. _om"), c.get("M e. ~P _om")], ka), {"k": "K"}, {"k": "K e. _om"})
    p.done()


# ------------------------------------------------------------------ KCl of instL
def gen_kclinsl():
    p = P("kclinsl", "Level instantiation does not change closedness.")
    ka = "U e. %s" % LWM
    lhs = lambda w, j: "( ( KCl ` %s ) ` %s )" % (INSL(w, "U"), j)
    rhs = lambda w, j: "( ( KCl ` %s ) ` %s )" % (w, j)
    body = lambda w, v: "%s = %s" % (lhs(w, v["j"]), rhs(w, v["j"]))
    ind = Ind(p, ka, [("j", "_om")], body, ren={"j": "t"})
    out = {}
    c = Ctx(p, ((ka, "i e. _om"), "j e. _om"))
    e = p.st("kinslbv", [vex(p, "i")], "( U e. %s -> %s = %s )" % (LWM, INSL(BV, "U"), BV))
    e2 = c.st("syl", [c.get(ka), e], "%s = %s" % (INSL(BV, "U"), BV))
    out["bv"] = ind.close_leaf("( %s /\\ i e. _om )" % ka, fap(c, e2, INSL(BV, "U"), BV, "KCl", "j"), BV)
    # sort
    c = Ctx(p, ((ka, "l e. %s" % LV), "j e. _om"))
    S2 = "<. 1o , ( ( KInL ` l ) ` U ) >."
    e = p.st("kinslsv", [vex(p, "l")], "( U e. %s -> %s = %s )" % (LWM, INSL(SO, "U"), S2))
    e2 = c.st("syl", [c.get(ka), e], "%s = %s" % (INSL(SO, "U"), S2))
    f1 = fap(c, e2, INSL(SO, "U"), S2, "KCl", "j")
    n1 = p.st("kclsv", [p.st("fvex", [], "( ( KInL ` l ) ` U ) e. _V")], "( j e. _om -> ( ( KCl ` %s ) ` j ) = 1o )" % S2)
    n1b = c.st("syl", [c.get("j e. _om"), n1], "( ( KCl ` %s ) ` j ) = 1o" % S2)
    n2 = p.st("kclsv", [vex(p, "l")], "( j e. _om -> %s = 1o )" % rhs(SO, "j"))
    n2b = c.st("syl", [c.get("j e. _om"), n2], "%s = 1o" % rhs(SO, "j"))
    g = c.st("eqtrd", [f1, n1b], "%s = 1o" % lhs(SO, "j"))
    out["so"] = ind.close_leaf("( %s /\\ l e. %s )" % (ka, LV), c.st("eqtr4d", [g, n2b], body(SO, {"j": "j"})), SO)
    # const
    c = Ctx(p, ((ka, ("c e. _om", "u e. %s" % OMM)), "j e. _om"))
    MP = "( j e. _om |-> ( ( KInL ` ( u ` j ) ) ` U ) )"
    C2 = "<. 2o , <. c , %s >. >." % MP
    e = p.st("kinslcv", [vex(p, "c"), vex(p, "u")], "( U e. %s -> %s = %s )" % (LWM, INSL(CO, "U"), C2))
    e2 = c.st("syl", [c.get(ka), e], "%s = %s" % (INSL(CO, "U"), C2))
    f1 = fap(c, e2, INSL(CO, "U"), C2, "KCl", "j")
    mx = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % MP)
    n1 = p.st("kclcv", [vex(p, "c"), mx], "( j e. _om -> ( ( KCl ` %s ) ` j ) = 1o )" % C2)
    n1b = c.st("syl", [c.get("j e. _om"), n1], "( ( KCl ` %s ) ` j ) = 1o" % C2)
    n2 = p.st("kclcv", [vex(p, "c"), vex(p, "u")], "( j e. _om -> %s = 1o )" % rhs(CO, "j"))
    n2b = c.st("syl", [c.get("j e. _om"), n2], "%s = 1o" % rhs(CO, "j"))
    g = c.st("eqtrd", [f1, n1b], "%s = 1o" % lhs(CO, "j"))
    out["co"] = ind.close_leaf("( %s /\\ ( c e. _om /\\ u e. %s ) )" % (ka, OMM), c.st("eqtr4d", [g, n2b], body(CO, {"j": "j"})), CO)
    # binary
    labs = {}
    for op in ("app", "lam", "pi"):
        w = node(op, "a", "b")
        c = Ctx(p, ((ka, (("a e. KEx", ind.PH("a", True)), ("b e. KEx", ind.PH("b", True)))), "j e. _om"))
        jj = c.get("j e. _om")
        j2 = "suc j" if BINDING[op] else "j"
        jj2 = c.st("syl", [jj, p.st("peano2", [], "( j e. _om -> suc j e. _om )")], "suc j e. _om") if BINDING[op] else jj
        IA, IB = INSL("a", "U"), INSL("b", "U")
        W2 = node(op, IA, IB)
        e = p.st(INSLEQ[op], [vex(p, "a"), vex(p, "b")], "( U e. %s -> %s = %s )" % (LWM, INSL(w, "U"), W2))
        e2 = c.st("syl", [c.get(ka), e], "%s = %s" % (INSL(w, "U"), W2))
        f1 = fap(c, e2, INSL(w, "U"), W2, "KCl", "j")
        iha = ind.ih(c.H, "a", {"j": "j"}, [jj])
        ihb = ind.ih(c.H, "b", {"j": j2}, [jj2])
        cn = cnd2("KCl", "a", "b", "j", j2)
        k3 = p.st(BINEQ["KCl"][op], [vex(p, "a"), vex(p, "b")], "( j e. _om -> %s = if ( %s , 1o , (/) ) )" % (rhs(w, "j"), cn))
        k3b = c.st("syl", [jj, k3], "%s = if ( %s , 1o , (/) )" % (rhs(w, "j"), cn))
        labs[op] = bineq_rewrite(p, c, "KCl", op, IA, IB, "a", "b", "j", j2, iha, ihb, lhs(w, "j"), f1, k3b)
    b = ind.finish_bin(labs)
    R = ind.run(out["bv"], out["so"], out["co"], b)
    wrap(p, R, ind, "A", ("A e. KEx", ka, "J e. _om"), lambda c: c.get(ka), {"j": "J"}, {"j": "J e. _om"})
    p.done()


gen_knmlift()
gen_kclinsl()


def kcl_eq(p, c, w, j, vs, jlab):
    """( H -> ( ( KCl ` w ) ` j ) = <value> ) for a constructor node w with variable components"""
    tag = w.split()[1]
    if tag == "(/)":
        x = w.split()[3]
        e = p.st("kclbv", [vex(p, x) if len(x.split()) == 1 else None], "( %s e. _om -> ( ( KCl ` %s ) ` %s ) = if ( %s e. %s , 1o , (/) ) )" % (j, w, j, x, j))
        return c.st("syl", [jlab, e], "( ( KCl ` %s ) ` %s ) = if ( %s e. %s , 1o , (/) )" % (w, j, x, j))
    raise ValueError(w)


# ------------------------------------------------------------------ ClosedN is monotone
def gen_kclmono():
    p = P("kclmono", "An expression closed below ` J ` is closed below every larger bound.")
    ka = "T."
    body = lambda w, v: "( ( %s C_ %s /\\ %s ) -> %s )" % (v["j"], v["m"], CL(w, v["j"]), CL(w, v["m"]))
    ind = Ind(p, ka, [("j", "_om"), ("m", "_om")], body, ren={"j": "t", "m": "s"})
    out = {}
    BIND = ("j e. _om", "m e. _om")
    HY = lambda w: ("j C_ m", CL(w, "j"))
    # bvar
    base_t = (ka, "i e. _om")
    c = Ctx(p, ((base_t, BIND), HY(BV)))
    jj, mm = c.get("j e. _om"), c.get("m e. _om")
    e1 = p.st("kclbv", [vex(p, "i")], "( j e. _om -> ( ( KCl ` %s ) ` j ) = if ( i e. j , 1o , (/) ) )" % BV)
    e1b = c.st("syl", [jj, e1], "( ( KCl ` %s ) ` j ) = if ( i e. j , 1o , (/) )" % BV)
    ij = T(p).cond(c.H, e1b, c.get(CL(BV, "j")), "( ( KCl ` %s ) ` j )" % BV, "i e. j")
    im = c.st("sseldd", [c.get("j C_ m"), ij], "i e. m")
    e2 = p.st("kclbv", [vex(p, "i")], "( m e. _om -> ( ( KCl ` %s ) ` m ) = if ( i e. m , 1o , (/) ) )" % BV)
    e2b = c.st("syl", [mm, e2], "( ( KCl ` %s ) ` m ) = if ( i e. m , 1o , (/) )" % BV)
    r = T(p).val(c.H, e2b, im, "( ( KCl ` %s ) ` m )" % BV, "i e. m")
    H = tstr((base_t, BIND))
    r2 = p.st("ex", [r], "( %s -> %s )" % (H, body(BV, {"j": "j", "m": "m"})))
    out["bv"] = ind.close_leaf(tstr(base_t), r2, BV)
    # sort, const
    for key, w, eqn, vs, srt in (("so", SO, "kclsv", ["l"], "l e. %s" % LV), ("co", CO, "kclcv", ["c", "u"], ("c e. _om", "u e. %s" % OMM))):
        base_t = (ka, srt)
        c = Ctx(p, (base_t, BIND))
        e = p.st(eqn, [vex(p, v) for v in vs], "( m e. _om -> %s )" % CL(w, "m"))
        e2 = c.st("syl", [c.get("m e. _om"), e], CL(w, "m"))
        r2 = c.st("a1d", [e2], body(w, {"j": "j", "m": "m"}))
        out[key] = ind.close_leaf(tstr(base_t), r2, w)
    # binary
    labs = {}
    D_t = (ka, (("a e. KEx", ind.PH("a", True)), ("b e. KEx", ind.PH("b", True))))
    for op in ("app", "lam", "pi"):
        w = node(op, "a", "b")
        c = Ctx(p, ((D_t, BIND), HY(w)))
        jj, mm = c.get("j e. _om"), c.get("m e. _om")
        sb = BINDING[op]
        j2, m2 = ("suc j", "suc m") if sb else ("j", "m")
        if sb:
            jj2 = c.st("syl", [jj, p.st("peano2", [], "( j e. _om -> suc j e. _om )")], "suc j e. _om")
            mm2 = c.st("syl", [mm, p.st("peano2", [], "( m e. _om -> suc m e. _om )")], "suc m e. _om")
            o1 = c.st("syl", [jj, p.st("nnord", [], "( j e. _om -> Ord j )")], "Ord j")
            o2 = c.st("syl", [mm, p.st("nnord", [], "( m e. _om -> Ord m )")], "Ord m")
            os = p.st("ordsucsssuc", [], "( ( Ord j /\\ Ord m ) -> ( j C_ m <-> suc j C_ suc m ) )")
            osb = c.st("syl2anc", [o1, o2, os], "( j C_ m <-> suc j C_ suc m )")
            ss2 = c.st("mpbid", [c.get("j C_ m"), osb], "suc j C_ suc m")
        else:
            jj2, mm2, ss2 = jj, mm, c.get("j C_ m")
        cj = cnd2("KCl", "a", "b", "j", j2)
        e1 = p.st(BINEQ["KCl"][op], [vex(p, "a"), vex(p, "b")], "( j e. _om -> ( ( KCl ` %s ) ` j ) = if ( %s , 1o , (/) ) )" % (w, cj))
        e1b = c.st("syl", [jj, e1], "( ( KCl ` %s ) ` j ) = if ( %s , 1o , (/) )" % (w, cj))
        cc = T(p).cond(c.H, e1b, c.get(CL(w, "j")), "( ( KCl ` %s ) ` j )" % w, cj)
        ca = c.st("simpld", [cc], CL("a", "j"))
        cb = c.st("simprd", [cc], CL("b", j2))
        iha = ind.ih(c.H, "a", {"j": "j", "m": "m"}, [jj, mm])
        ihb = ind.ih(c.H, "b", {"j": j2, "m": m2}, [jj2, mm2])
        ra = c.st("mpd", [c.st("jca", [c.get("j C_ m"), ca], "( j C_ m /\\ %s )" % CL("a", "j")), iha], CL("a", "m"))
        rb = c.st("mpd", [c.st("jca", [ss2, cb], "( %s C_ %s /\\ %s )" % (j2, m2, CL("b", j2))), ihb], CL("b", m2))
        cm = cnd2("KCl", "a", "b", "m", m2)
        e2 = p.st(BINEQ["KCl"][op], [vex(p, "a"), vex(p, "b")], "( m e. _om -> ( ( KCl ` %s ) ` m ) = if ( %s , 1o , (/) ) )" % (w, cm))
        e2b = c.st("syl", [mm, e2], "( ( KCl ` %s ) ` m ) = if ( %s , 1o , (/) )" % (w, cm))
        r = T(p).val(c.H, e2b, c.st("jca", [ra, rb], cm), "( ( KCl ` %s ) ` m )" % w, cm)
        labs[op] = p.st("ex", [r], "( %s -> %s )" % (tstr((D_t, BIND)), body(w, {"j": "j", "m": "m"})))
    b = ind.finish_bin(labs)
    R = ind.run(out["bv"], out["so"], out["co"], b)
    wrap(p, R, ind, "A", ("A e. KEx", ("J e. _om", "K e. _om"), ("J C_ K", CL("A", "J"))),
         lambda c: c.st("a1i", [p.st("tru", [], "T.")], "T."), {"j": "J", "m": "K"}, {"j": "J e. _om", "m": "K e. _om"},
         imp_hyp="( J C_ K /\\ %s )" % CL("A", "J"))
    p.done()


gen_kclmono()


def nnacl_lab(p, c, a_lab, b_lab, A, B):
    e = p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) e. _om )" % (A, B, A, B))
    return c.st("syl2anc", [a_lab, b_lab, e], "( %s +o %s ) e. _om" % (A, B))


def suc_lab(p, c, a_lab, A):
    e = p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (A, A))
    return c.st("syl", [a_lab, e], "suc %s e. _om" % A)


def rw_cl(p, c, eq_lab, X, J1, J2, lab):
    """eq_lab: ( H -> J1 = J2 ), lab: ( H -> CL(X, J1) ) => ( H -> CL(X, J2) )"""
    cg = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (J1, J2, CL(X, J1), CL(X, J2)))
    b = c.st("syl", [eq_lab, cg], "( %s <-> %s )" % (CL(X, J1), CL(X, J2)))
    return c.st("mpbid", [lab, b], CL(X, J2))


def kcl_node_val(p, c, op, X, Y, J, J2, jlab, labX, labY, sx=None, sy=None):
    """( H -> CL(node(op, X, Y), J) ) from CL(X, J), CL(Y, J2) (J2 = suc J for binders)"""
    w = node(op, X, Y)
    cn = cnd2("KCl", X, Y, J, J2)
    hx = sx or (p.st("fvex", [], "%s e. _V" % X) if "`" in X else vex(p, X))
    hy = sy or (p.st("fvex", [], "%s e. _V" % Y) if "`" in Y else vex(p, Y))
    e = p.st(BINEQ["KCl"][op], [hx, hy], "( %s e. _om -> ( ( KCl ` %s ) ` %s ) = if ( %s , 1o , (/) ) )" % (J, w, J, cn))
    eb = c.st("syl", [jlab, e], "( ( KCl ` %s ) ` %s ) = if ( %s , 1o , (/) )" % (w, J, cn))
    return T(p).val(c.H, eb, c.st("jca", [labX, labY], cn), "( ( KCl ` %s ) ` %s )" % (w, J), cn)


def kcl_node_cond(p, c, op, X, Y, J, J2, jlab, lab):
    """from ( H -> CL(node, J) ) get labels for CL(X, J) and CL(Y, J2)"""
    w = node(op, X, Y)
    cn = cnd2("KCl", X, Y, J, J2)
    e = p.st(BINEQ["KCl"][op], [vex(p, X), vex(p, Y)], "( %s e. _om -> ( ( KCl ` %s ) ` %s ) = if ( %s , 1o , (/) ) )" % (J, w, J, cn))
    eb = c.st("syl", [jlab, e], "( ( KCl ` %s ) ` %s ) = if ( %s , 1o , (/) )" % (w, J, cn))
    cc = T(p).cond(c.H, eb, lab, "( ( KCl ` %s ) ` %s )" % (w, J), cn)
    return c.st("simpld", [cc], CL(X, J)), c.st("simprd", [cc], CL(Y, J2))


def transport(p, c, eq_lab, A, B, val_lab, J):
    """eq_lab: ( H -> A = B ) ; val_lab: ( H -> CL(B, J) ) => ( H -> CL(A, J) )"""
    f = fap(c, eq_lab, A, B, "KCl", J)
    return c.st("eqtrd", [f, val_lab], CL(A, J))


# ------------------------------------------------------------------ ClosedN of liftN
def gen_kcllift():
    p = P("kcllift", "Lifting an expression closed below ` J ` by ` N ` gives an expression closed below ` N + J ` (Lean4Lean's ` ClosedN.liftN ` ).")
    ka = "N e. _om"
    NJ = lambda j: "( N +o %s )" % j
    body = lambda w, v: "( %s -> %s )" % (CL(w, v["j"]), CL(LIFT(w, "N", v["k"]), NJ(v["j"])))
    ind = Ind(p, ka, [("k", "_om"), ("j", "_om")], body, ren={"k": "s", "j": "t"})
    out = {}
    BIND = ("k e. _om", "j e. _om")
    # bvar
    base_t = (ka, "i e. _om")
    c = Ctx(p, ((base_t, BIND), CL(BV, "j")))
    nn, ii, kk, jj = c.get("N e. _om"), c.get("i e. _om"), c.get("k e. _om"), c.get("j e. _om")
    e1 = p.st("kclbv", [vex(p, "i")], "( j e. _om -> ( ( KCl ` %s ) ` j ) = if ( i e. j , 1o , (/) ) )" % BV)
    e1b = c.st("syl", [jj, e1], "( ( KCl ` %s ) ` j ) = if ( i e. j , 1o , (/) )" % BV)
    ij = T(p).cond(c.H, e1b, c.get(CL(BV, "j")), "( ( KCl ` %s ) ` j )" % BV, "i e. j")
    w2 = p.st("nnaword2", [], "( ( j e. _om /\\ N e. _om ) -> j C_ ( N +o j ) )")
    w2b = c.st("syl2anc", [jj, nn, w2], "j C_ ( N +o j )")
    m1 = c.st("sseldd", [w2b, ij], "i e. ( N +o j )")
    o1 = p.st("nnaordi", [], "( ( j e. _om /\\ N e. _om ) -> ( i e. j -> ( N +o i ) e. ( N +o j ) ) )")
    o1b = c.st("syl2anc", [jj, nn, o1], "( i e. j -> ( N +o i ) e. ( N +o j ) )")
    m2 = c.st("mpd", [ij, o1b], "( N +o i ) e. ( N +o j )")
    V = "if ( i e. k , i , ( N +o i ) )"
    m3 = c.st("ifcld", [m1, m2], "%s e. ( N +o j )" % V)
    e2 = p.st("kliftbp", [vex(p, "i")], "( ( N e. _om /\\ k e. _om ) -> %s = <. (/) , %s >. )" % (LIFT(BV, "N", "k"), V))
    e2b = c.st("syl2anc", [nn, kk, e2], "%s = <. (/) , %s >." % (LIFT(BV, "N", "k"), V))
    nj = nnacl_lab(p, c, nn, jj, "N", "j")
    vx = p.st("ifex", [vex(p, "i"), p.st("ovex", [], "( N +o i ) e. _V")], "%s e. _V" % V)
    e3 = p.st("kclbv", [vx], "( ( N +o j ) e. _om -> ( ( KCl ` <. (/) , %s >. ) ` ( N +o j ) ) = if ( %s e. ( N +o j ) , 1o , (/) ) )" % (V, V))
    e3b = c.st("syl", [nj, e3], "( ( KCl ` <. (/) , %s >. ) ` ( N +o j ) ) = if ( %s e. ( N +o j ) , 1o , (/) )" % (V, V))
    v1 = T(p).val(c.H, e3b, m3, "( ( KCl ` <. (/) , %s >. ) ` ( N +o j ) )" % V, "%s e. ( N +o j )" % V)
    r = transport(p, c, e2b, LIFT(BV, "N", "k"), "<. (/) , %s >." % V, v1, "( N +o j )")
    r2 = p.st("ex", [r], "( %s -> %s )" % (tstr((base_t, BIND)), body(BV, {"k": "k", "j": "j"})))
    out["bv"] = ind.close_leaf(tstr(base_t), r2, BV)
    # sort, const
    for key, w, eqn, cleq, vs, srt in (("so", SO, "kliftsp", "kclsv", ["l"], "l e. %s" % LV),
                                       ("co", CO, "kliftcp", "kclcv", ["c", "u"], ("c e. _om", "u e. %s" % OMM))):
        base_t = (ka, srt)
        c = Ctx(p, (base_t, BIND))
        nn, kk, jj = c.get("N e. _om"), c.get("k e. _om"), c.get("j e. _om")
        e = p.st(eqn, [vex(p, v) for v in vs], "( ( N e. _om /\\ k e. _om ) -> %s = %s )" % (LIFT(w, "N", "k"), w))
        eb = c.st("syl2anc", [nn, kk, e], "%s = %s" % (LIFT(w, "N", "k"), w))
        nj = nnacl_lab(p, c, nn, jj, "N", "j")
        v = p.st(cleq, [vex(p, x) for x in vs], "( ( N +o j ) e. _om -> %s )" % CL(w, "( N +o j )"))
        vb = c.st("syl", [nj, v], CL(w, "( N +o j )"))
        r = transport(p, c, eb, LIFT(w, "N", "k"), w, vb, "( N +o j )")
        out[key] = ind.close_leaf(tstr(base_t), c.st("a1d", [r], body(w, {"k": "k", "j": "j"})), w)
    # binary
    labs = {}
    D_t = (ka, (("a e. KEx", ind.PH("a", True)), ("b e. KEx", ind.PH("b", True))))
    for op in ("app", "lam", "pi"):
        w = node(op, "a", "b")
        sb = BINDING[op]
        c = Ctx(p, ((D_t, BIND), CL(w, "j")))
        nn, kk, jj = c.get("N e. _om"), c.get("k e. _om"), c.get("j e. _om")
        k2, j2 = ("suc k", "suc j") if sb else ("k", "j")
        kk2 = suc_lab(p, c, kk, "k") if sb else kk
        jj2 = suc_lab(p, c, jj, "j") if sb else jj
        ca, cb = kcl_node_cond(p, c, op, "a", "b", "j", j2, jj, c.get(CL(w, "j")))
        iha = ind.ih(c.H, "a", {"k": "k", "j": "j"}, [kk, jj])
        ihb = ind.ih(c.H, "b", {"k": k2, "j": j2}, [kk2, jj2])
        ra = c.st("mpd", [ca, iha], CL(LIFT("a", "N", "k"), NJ("j")))
        rb = c.st("mpd", [cb, ihb], CL(LIFT("b", "N", k2), NJ(j2)))
        nj = nnacl_lab(p, c, nn, jj, "N", "j")
        if sb:
            s1 = p.st("nnasuc", [], "( ( N e. _om /\\ j e. _om ) -> ( N +o suc j ) = suc ( N +o j ) )")
            s1b = c.st("syl2anc", [nn, jj, s1], "( N +o suc j ) = suc ( N +o j )")
            rb = rw_cl(p, c, s1b, LIFT("b", "N", k2), "( N +o suc j )", "suc ( N +o j )", rb)
        LA, LB = LIFT("a", "N", "k"), LIFT("b", "N", k2)
        v = kcl_node_val(p, c, op, LA, LB, NJ("j"), "suc ( N +o j )" if sb else NJ("j"), nj, ra, rb)
        e = p.st(LIFTEQ[op], [vex(p, "a"), vex(p, "b")], "( ( N e. _om /\\ k e. _om ) -> %s = %s )" % (LIFT(w, "N", "k"), node(op, LA, LB)))
        eb = c.st("syl2anc", [nn, kk, e], "%s = %s" % (LIFT(w, "N", "k"), node(op, LA, LB)))
        r = transport(p, c, eb, LIFT(w, "N", "k"), node(op, LA, LB), v, NJ("j"))
        labs[op] = p.st("ex", [r], "( %s -> %s )" % (tstr((D_t, BIND)), body(w, {"k": "k", "j": "j"})))
    b = ind.finish_bin(labs)
    R = ind.run(out["bv"], out["so"], out["co"], b)
    wrap(p, R, ind, "A", (("A e. KEx", "N e. _om"), ("K e. _om", "J e. _om"), CL("A", "J")),
         lambda c: c.get("N e. _om"), {"k": "K", "j": "J"}, {"k": "K e. _om", "j": "J e. _om"}, imp_hyp=CL("A", "J"))
    p.done()


gen_kcllift()


def ifboth_da(p, et, phi, A, B, ps_lab, ch_lab, valfun):
    """( et -> if ( phi , A , B ) = 1o ) from ( ( et /\\ phi ) -> A = 1o ) and ( ( et /\\ -. phi ) -> B = 1o )"""
    IF = "if ( %s , %s , %s )" % (phi, A, B)
    h1 = p.st("!cong", [], "( %s = %s -> ( %s = 1o <-> %s = 1o ) )" % (A, IF, A, IF))
    h2 = p.st("!cong", [], "( %s = %s -> ( %s = 1o <-> %s = 1o ) )" % (B, IF, B, IF))
    return p.st("ifbothda", [h1, h2, ps_lab, ch_lab], "( %s -> %s = 1o )" % (et, IF))


# ------------------------------------------------------------------ ClosedN of inst
def gen_kclinst():
    p = P("kclinst", "Instantiating an expression closed below ` J + K + 1 ` at ` K ` by one closed below ` J ` gives one closed below ` J + K ` (Lean4Lean's ` ClosedN.instN ` ).")
    ka_t = (("X e. KEx", "J e. _om"), CL("X", "J"))
    ka = tstr(ka_t)
    JK = lambda k: "( J +o %s )" % k
    body = lambda w, v: "( %s -> %s )" % (CL(w, "suc %s" % JK(v["k"])), CL(INST(w, "X", v["k"]), JK(v["k"])))
    ind = Ind(p, ka, [("k", "_om")], body, ren={"k": "s"})
    out = {}
    BIND = "k e. _om"
    # bvar
    base_t = (ka_t, "i e. _om")
    H2_t = ((base_t, BIND), CL(BV, "suc ( J +o k )"))
    c = Ctx(p, H2_t)
    jj, kk, ii = c.get("J e. _om"), c.get("k e. _om"), c.get("i e. _om")
    jk = nnacl_lab(p, c, jj, kk, "J", "k")
    sjk = suc_lab(p, c, jk, "( J +o k )")
    e1 = p.st("kclbv", [vex(p, "i")], "( suc ( J +o k ) e. _om -> ( ( KCl ` %s ) ` suc ( J +o k ) ) = if ( i e. suc ( J +o k ) , 1o , (/) ) )" % BV)
    e1b = c.st("syl", [sjk, e1], "( ( KCl ` %s ) ` suc ( J +o k ) ) = if ( i e. suc ( J +o k ) , 1o , (/) )" % BV)
    isjk = T(p).cond(c.H, e1b, c.get(CL(BV, "suc ( J +o k )")), "( ( KCl ` %s ) ` suc ( J +o k ) )" % BV, "i e. suc ( J +o k )")
    xs = p.st("kexss", [], "KEx C_ LW")
    xlw = c.st("sselid", [xs, c.get("X e. KEx")], "X e. LW")
    LX = LIFT("X", "k", "(/)")
    BU = "<. (/) , U. i >."
    IF2 = "if ( i = k , %s , %s )" % (LX, BU)
    IF = "if ( i e. k , %s , %s )" % (BV, IF2)
    e2 = p.st("kinstbp", [vex(p, "i")], "( ( X e. LW /\\ k e. _om ) -> %s = %s )" % (INST(BV, "X", "k"), IF))
    e2b = c.st("syl2anc", [xlw, kk, e2], "%s = %s" % (INST(BV, "X", "k"), IF))
    KB = "( ( KCl ` %s ) ` ( J +o k ) )" % BV
    K2 = "( ( KCl ` %s ) ` ( J +o k ) )" % IF2
    KL = "( ( KCl ` %s ) ` ( J +o k ) )" % LX
    KU = "( ( KCl ` %s ) ` ( J +o k ) )" % BU
    u1 = p.st("kuifv", [], "( ( KCl ` %s ) ` ( J +o k ) ) = if ( i e. k , %s , %s )" % (IF, KB, K2))
    u2 = p.st("kuifv", [], "%s = if ( i = k , %s , %s )" % (K2, KL, KU))
    # case i e. k
    c3 = Ctx(p, (H2_t, "i e. k"))
    e3 = p.st("kclbv", [vex(p, "i")], "( ( J +o k ) e. _om -> %s = if ( i e. ( J +o k ) , 1o , (/) ) )" % KB)
    jk3 = c3.st("adantr", [jk], "( J +o k ) e. _om")
    e3b = c3.st("syl", [jk3, e3], "%s = if ( i e. ( J +o k ) , 1o , (/) )" % KB)
    w3 = p.st("nnaword2", [], "( ( k e. _om /\\ J e. _om ) -> k C_ ( J +o k ) )")
    w3b = c3.st("syl2anc", [c3.get("k e. _om"), c3.get("J e. _om"), w3], "k C_ ( J +o k )")
    i3 = c3.st("sseldd", [w3b, c3.get("i e. k")], "i e. ( J +o k )")
    caseA = T(p).val(c3.H, e3b, i3, KB, "i e. ( J +o k )")
    # case -. i e. k
    H3_t = (H2_t, "-. i e. k")
    c4 = Ctx(p, (H3_t, "i = k"))
    kl = p.st("kcllift", [], "( ( ( X e. KEx /\\ k e. _om ) /\\ ( (/) e. _om /\\ J e. _om ) /\\ %s ) -> %s )" % (CL("X", "J"), CL(LX, "( k +o J )")))
    xk = c4.st("jca", [c4.get("X e. KEx"), c4.get("k e. _om")], "( X e. KEx /\\ k e. _om )")
    p0 = c4.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    zj = c4.st("jca", [p0, c4.get("J e. _om")], "( (/) e. _om /\\ J e. _om )")
    kl2 = c4.st("syl3anc", [xk, zj, c4.get(CL("X", "J")), kl], CL(LX, "( k +o J )"))
    cm = p.st("nnacom", [], "( ( k e. _om /\\ J e. _om ) -> ( k +o J ) = ( J +o k ) )")
    cmb = c4.st("syl2anc", [c4.get("k e. _om"), c4.get("J e. _om"), cm], "( k +o J ) = ( J +o k )")
    caseB1 = rw_cl(p, c4, cmb, LX, "( k +o J )", "( J +o k )", kl2)
    c5 = Ctx(p, (H3_t, "-. i = k"))
    ok = c5.st("syl", [c5.get("k e. _om"), p.st("nnord", [], "( k e. _om -> Ord k )")], "Ord k")
    oi = c5.st("syl", [c5.get("i e. _om"), p.st("nnord", [], "( i e. _om -> Ord i )")], "Ord i")
    tri = p.st("ordtri3or", [], "( ( Ord k /\\ Ord i ) -> ( k e. i \\/ k = i \\/ i e. k ) )")
    trib = c5.st("syl2anc", [ok, oi, tri], "( k e. i \\/ k = i \\/ i e. k )")
    nki = c5.st("sylnib", [c5.get("-. i = k"), p.st("eqcom", [], "( i = k <-> k = i )")], "-. k = i")
    ki = c5.st("ecase23d", [nki, c5.get("-. i e. k"), trib], "k e. i")
    i0 = c5.st("syl", [ki, p.st("ne0i", [], "( k e. i -> i =/= (/) )")], "i =/= (/)")
    un = p.st("kuunin", [], "( ( i e. _om /\\ i =/= (/) ) -> ( U. i e. _om /\\ U. i e. i ) )")
    unb = c5.st("syl2anc", [c5.get("i e. _om"), i0, un], "( U. i e. _om /\\ U. i e. i )")
    ui = c5.st("simprd", [unb], "U. i e. i")
    ion = c5.st("syl", [c5.get("i e. _om"), p.st("nnon", [], "( i e. _om -> i e. On )")], "i e. On")
    jk5 = nnacl_lab(p, c5, c5.get("J e. _om"), c5.get("k e. _om"), "J", "k")
    ojk = c5.st("syl", [jk5, p.st("nnord", [], "( ( J +o k ) e. _om -> Ord ( J +o k ) )")], "Ord ( J +o k )")
    ss = p.st("ordsssuc", [], "( ( i e. On /\\ Ord ( J +o k ) ) -> ( i C_ ( J +o k ) <-> i e. suc ( J +o k ) ) )")
    ssb = c5.st("syl2anc", [ion, ojk, ss], "( i C_ ( J +o k ) <-> i e. suc ( J +o k ) )")
    isub = c5.st("mpbird", [lift_to(p, c.H, c5.H, isjk, "i e. suc ( J +o k )"), ssb], "i C_ ( J +o k )")
    uj = c5.st("sseldd", [isub, ui], "U. i e. ( J +o k )")
    e5 = p.st("kclbv", [p.st("vuniex", [], "U. i e. _V")], "( ( J +o k ) e. _om -> %s = if ( U. i e. ( J +o k ) , 1o , (/) ) )" % KU)
    e5b = c5.st("syl", [jk5, e5], "%s = if ( U. i e. ( J +o k ) , 1o , (/) )" % KU)
    caseB2 = T(p).val(c5.H, e5b, uj, KU, "U. i e. ( J +o k )")
    inner = ifboth_da(p, tstr(H3_t), "i = k", KL, KU, caseB1, caseB2, None)
    caseB = p.st("eqtrd", [p.st("a1i", [u2], "( %s -> %s = if ( i = k , %s , %s ) )" % (tstr(H3_t), K2, KL, KU)), inner],
                 "( %s -> %s = 1o )" % (tstr(H3_t), K2))
    outer = ifboth_da(p, c.H, "i e. k", KB, K2, caseA, caseB, None)
    v = c.st("eqtrd", [c.st("a1i", [u1], "( ( KCl ` %s ) ` ( J +o k ) ) = if ( i e. k , %s , %s )" % (IF, KB, K2)), outer], CL(IF, "( J +o k )"))
    r = transport(p, c, e2b, INST(BV, "X", "k"), IF, v, "( J +o k )")
    r2 = p.st("ex", [r], "( %s -> %s )" % (tstr((base_t, BIND)), body(BV, {"k": "k"})))
    out["bv"] = ind.close_leaf(tstr(base_t), r2, BV)
    # sort, const
    for key, w, eqn, cleq, vs, srt in (("so", SO, "kinstsp", "kclsv", ["l"], "l e. %s" % LV),
                                       ("co", CO, "kinstcp", "kclcv", ["c", "u"], ("c e. _om", "u e. %s" % OMM))):
        base_t = (ka_t, srt)
        c = Ctx(p, (base_t, BIND))
        kk, jj = c.get("k e. _om"), c.get("J e. _om")
        xlw = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), c.get("X e. KEx")], "X e. LW")
        e = p.st(eqn, [vex(p, v) for v in vs], "( ( X e. LW /\\ k e. _om ) -> %s = %s )" % (INST(w, "X", "k"), w))
        eb = c.st("syl2anc", [xlw, kk, e], "%s = %s" % (INST(w, "X", "k"), w))
        jk = nnacl_lab(p, c, jj, kk, "J", "k")
        v = p.st(cleq, [vex(p, x) for x in vs], "( ( J +o k ) e. _om -> %s )" % CL(w, "( J +o k )"))
        vb = c.st("syl", [jk, v], CL(w, "( J +o k )"))
        r = transport(p, c, eb, INST(w, "X", "k"), w, vb, "( J +o k )")
        out[key] = ind.close_leaf(tstr(base_t), c.st("a1d", [r], body(w, {"k": "k"})), w)
    # binary
    labs = {}
    D_t = (ka, (("a e. KEx", ind.PH("a", True)), ("b e. KEx", ind.PH("b", True))))
    D_t = (ka_t, D_t[1])
    for op in ("app", "lam", "pi"):
        w = node(op, "a", "b")
        sb = BINDING[op]
        c = Ctx(p, ((D_t, BIND), CL(w, "suc ( J +o k )")))
        jj, kk = c.get("J e. _om"), c.get("k e. _om")
        jk = nnacl_lab(p, c, jj, kk, "J", "k")
        sjk = suc_lab(p, c, jk, "( J +o k )")
        s2 = "suc suc ( J +o k )" if sb else "suc ( J +o k )"
        ca, cb = kcl_node_cond(p, c, op, "a", "b", "suc ( J +o k )", s2, sjk, c.get(CL(w, "suc ( J +o k )")))
        iha = ind.ih(c.H, "a", {"k": "k"}, [kk])
        ra = c.st("mpd", [ca, iha], CL(INST("a", "X", "k"), "( J +o k )"))
        if sb:
            kk2 = suc_lab(p, c, kk, "k")
            ihb = ind.ih(c.H, "b", {"k": "suc k"}, [kk2])
            s1 = p.st("nnasuc", [], "( ( J e. _om /\\ k e. _om ) -> ( J +o suc k ) = suc ( J +o k ) )")
            s1b = c.st("syl2anc", [jj, kk, s1], "( J +o suc k ) = suc ( J +o k )")
            s1c = c.st("suceqd", [s1b], "suc ( J +o suc k ) = suc suc ( J +o k )")
            s1d = c.st("eqcomd", [s1c], "suc suc ( J +o k ) = suc ( J +o suc k )")
            cb2 = rw_cl(p, c, s1d, "b", "suc suc ( J +o k )", "suc ( J +o suc k )", cb)
            rb0 = c.st("mpd", [cb2, ihb], CL(INST("b", "X", "suc k"), "( J +o suc k )"))
            rb = rw_cl(p, c, s1b, INST("b", "X", "suc k"), "( J +o suc k )", "suc ( J +o k )", rb0)
            IB = INST("b", "X", "suc k")
        else:
            ihb = ind.ih(c.H, "b", {"k": "k"}, [kk])
            rb = c.st("mpd", [cb, ihb], CL(INST("b", "X", "k"), "( J +o k )"))
            IB = INST("b", "X", "k")
        IA = INST("a", "X", "k")
        v = kcl_node_val(p, c, op, IA, IB, "( J +o k )", "suc ( J +o k )" if sb else "( J +o k )", jk, ra, rb)
        xlw = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), c.get("X e. KEx")], "X e. LW")
        e = p.st(INSTEQ[op], [vex(p, "a"), vex(p, "b")], "( ( X e. LW /\\ k e. _om ) -> %s = %s )" % (INST(w, "X", "k"), node(op, IA, IB)))
        eb = c.st("syl2anc", [xlw, kk, e], "%s = %s" % (INST(w, "X", "k"), node(op, IA, IB)))
        r = transport(p, c, eb, INST(w, "X", "k"), node(op, IA, IB), v, "( J +o k )")
        labs[op] = p.st("ex", [r], "( %s -> %s )" % (tstr((D_t, BIND)), body(w, {"k": "k"})))
    b = ind.finish_bin(labs)
    R = ind.run(out["bv"], out["so"], out["co"], b)
    wrap(p, R, ind, "A", (("A e. KEx", "X e. KEx"), ("J e. _om", "K e. _om"), (CL("A", "suc ( J +o K )"), CL("X", "J"))),
         lambda c: c.st("jca", [c.st("jca", [c.get("X e. KEx"), c.get("J e. _om")], "( X e. KEx /\\ J e. _om )"), c.get(CL("X", "J"))], ka),
         {"k": "K"}, {"k": "K e. _om"}, imp_hyp=CL("A", "suc ( J +o K )"))
    p.done()


gen_kclinst()


def knm_node_val(p, c, op, X, Y, mlab, labX, labY):
    w = node(op, X, Y)
    cn = cnd2("KNm", X, Y, "M")
    hx = p.st("fvex", [], "%s e. _V" % X) if "`" in X else vex(p, X)
    hy = p.st("fvex", [], "%s e. _V" % Y) if "`" in Y else vex(p, Y)
    e = p.st(BINEQ["KNm"][op], [hx, hy], "( M e. ~P _om -> ( ( KNm ` %s ) ` M ) = if ( %s , 1o , (/) ) )" % (w, cn))
    eb = c.st("syl", [mlab, e], "( ( KNm ` %s ) ` M ) = if ( %s , 1o , (/) )" % (w, cn))
    return T(p).val(c.H, eb, c.st("jca", [labX, labY], cn), "( ( KNm ` %s ) ` M )" % w, cn)


def knm_node_cond(p, c, op, X, Y, mlab, lab):
    w = node(op, X, Y)
    cn = cnd2("KNm", X, Y, "M")
    e = p.st(BINEQ["KNm"][op], [vex(p, X), vex(p, Y)], "( M e. ~P _om -> ( ( KNm ` %s ) ` M ) = if ( %s , 1o , (/) ) )" % (w, cn))
    eb = c.st("syl", [mlab, e], "( ( KNm ` %s ) ` M ) = if ( %s , 1o , (/) )" % (w, cn))
    cc = T(p).cond(c.H, eb, lab, "( ( KNm ` %s ) ` M )" % w, cn)
    return c.st("simpld", [cc], NMk(X, "M")), c.st("simprd", [cc], NMk(Y, "M"))


def transport_nm(p, c, eq_lab, A, B, val_lab):
    f = fap(c, eq_lab, A, B, "KNm", "M")
    return c.st("eqtrd", [f, val_lab], NMk(A, "M"))


# ------------------------------------------------------------------ constants of inst
def gen_knminst():
    p = P("knminst", "The constants of an instantiation lie in a set containing those of both expressions.")
    ka_t = (("X e. KEx", "M e. ~P _om"), NMk("X", "M"))
    ka = tstr(ka_t)
    body = lambda w, v: "( %s -> %s )" % (NMk(w, "M"), NMk(INST(w, "X", v["k"]), "M"))
    ind = Ind(p, ka, [("k", "_om")], body, ren={"k": "s"})
    out = {}
    BIND = "k e. _om"
    # bvar
    base_t = (ka_t, "i e. _om")
    c = Ctx(p, (base_t, BIND))
    mm, kk = c.get("M e. ~P _om"), c.get("k e. _om")
    xlw = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), c.get("X e. KEx")], "X e. LW")
    LX = LIFT("X", "k", "(/)")
    BU = "<. (/) , U. i >."
    IF2 = "if ( i = k , %s , %s )" % (LX, BU)
    IF = "if ( i e. k , %s , %s )" % (BV, IF2)
    e2 = p.st("kinstbp", [vex(p, "i")], "( ( X e. LW /\\ k e. _om ) -> %s = %s )" % (INST(BV, "X", "k"), IF))
    e2b = c.st("syl2anc", [xlw, kk, e2], "%s = %s" % (INST(BV, "X", "k"), IF))
    NB = "( ( KNm ` %s ) ` M )" % BV
    N2 = "( ( KNm ` %s ) ` M )" % IF2
    NL = "( ( KNm ` %s ) ` M )" % LX
    NU = "( ( KNm ` %s ) ` M )" % BU
    u1 = p.st("kuifv", [], "( ( KNm ` %s ) ` M ) = if ( i e. k , %s , %s )" % (IF, NB, N2))
    u2 = p.st("kuifv", [], "%s = if ( i = k , %s , %s )" % (N2, NL, NU))
    nb = c.st("syl", [mm, p.st("knmbv", [vex(p, "i")], "( M e. ~P _om -> %s = 1o )" % NB)], "%s = 1o" % NB)
    nu = c.st("syl", [mm, p.st("knmbv", [p.st("vuniex", [], "U. i e. _V")], "( M e. ~P _om -> %s = 1o )" % NU)], "%s = 1o" % NU)
    kl = p.st("knmlift", [], "( ( ( X e. KEx /\\ k e. _om ) /\\ ( M e. ~P _om /\\ (/) e. _om ) ) -> %s = ( ( KNm ` X ) ` M ) )" % NL)
    xk = c.st("jca", [c.get("X e. KEx"), kk], "( X e. KEx /\\ k e. _om )")
    m0 = c.st("jca", [mm, c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( M e. ~P _om /\\ (/) e. _om )")
    klb = c.st("syl2anc", [xk, m0, kl], "%s = ( ( KNm ` X ) ` M )" % NL)
    nl = c.st("eqtrd", [klb, c.get(NMk("X", "M"))], "%s = 1o" % NL)
    hb1 = p.st("!cong", [], "( %s = if ( i = k , %s , %s ) -> ( %s = 1o <-> if ( i = k , %s , %s ) = 1o ) )" % (NL, NL, NU, NL, NL, NU))
    hb2 = p.st("!cong", [], "( %s = if ( i = k , %s , %s ) -> ( %s = 1o <-> if ( i = k , %s , %s ) = 1o ) )" % (NU, NL, NU, NU, NL, NU))
    ib = p.st("ifboth", [hb1, hb2], "( ( %s = 1o /\\ %s = 1o ) -> if ( i = k , %s , %s ) = 1o )" % (NL, NU, NL, NU))
    ibb = c.st("syl2anc", [nl, nu, ib], "if ( i = k , %s , %s ) = 1o" % (NL, NU))
    n2 = c.st("eqtrd", [c.st("a1i", [u2], "%s = if ( i = k , %s , %s )" % (N2, NL, NU)), ibb], "%s = 1o" % N2)
    hc1 = p.st("!cong", [], "( %s = if ( i e. k , %s , %s ) -> ( %s = 1o <-> if ( i e. k , %s , %s ) = 1o ) )" % (NB, NB, N2, NB, NB, N2))
    hc2 = p.st("!cong", [], "( %s = if ( i e. k , %s , %s ) -> ( %s = 1o <-> if ( i e. k , %s , %s ) = 1o ) )" % (N2, NB, N2, N2, NB, N2))
    ic = p.st("ifboth", [hc1, hc2], "( ( %s = 1o /\\ %s = 1o ) -> if ( i e. k , %s , %s ) = 1o )" % (NB, N2, NB, N2))
    icb = c.st("syl2anc", [nb, n2, ic], "if ( i e. k , %s , %s ) = 1o" % (NB, N2))
    v = c.st("eqtrd", [c.st("a1i", [u1], "( ( KNm ` %s ) ` M ) = if ( i e. k , %s , %s )" % (IF, NB, N2)), icb], NMk(IF, "M"))
    r = transport_nm(p, c, e2b, INST(BV, "X", "k"), IF, v)
    out["bv"] = ind.close_leaf(tstr(base_t), c.st("a1d", [r], body(BV, {"k": "k"})), BV)
    # sort, const
    for key, w, eqn, nmeq, vs, srt in (("so", SO, "kinstsp", "knmsv", ["l"], "l e. %s" % LV),
                                       ("co", CO, "kinstcp", None, ["c", "u"], ("c e. _om", "u e. %s" % OMM))):
        base_t = (ka_t, srt)
        c = Ctx(p, ((base_t, BIND), NMk(w, "M")))
        kk = c.get("k e. _om")
        xlw = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), c.get("X e. KEx")], "X e. LW")
        e = p.st(eqn, [vex(p, v) for v in vs], "( ( X e. LW /\\ k e. _om ) -> %s = %s )" % (INST(w, "X", "k"), w))
        eb = c.st("syl2anc", [xlw, kk, e], "%s = %s" % (INST(w, "X", "k"), w))
        r = transport_nm(p, c, eb, INST(w, "X", "k"), w, c.get(NMk(w, "M")))
        r2 = p.st("ex", [r], "( %s -> %s )" % (tstr((base_t, BIND)), body(w, {"k": "k"})))
        out[key] = ind.close_leaf(tstr(base_t), r2, w)
    # binary
    labs = {}
    D_t = (ka_t, (("a e. KEx", ind.PH("a", True)), ("b e. KEx", ind.PH("b", True))))
    for op in ("app", "lam", "pi"):
        w = node(op, "a", "b")
        sb = BINDING[op]
        c = Ctx(p, ((D_t, BIND), NMk(w, "M")))
        mm, kk = c.get("M e. ~P _om"), c.get("k e. _om")
        k2 = "suc k" if sb else "k"
        kk2 = suc_lab(p, c, kk, "k") if sb else kk
        ca, cb = knm_node_cond(p, c, op, "a", "b", mm, c.get(NMk(w, "M")))
        iha = ind.ih(c.H, "a", {"k": "k"}, [kk])
        ihb = ind.ih(c.H, "b", {"k": k2}, [kk2])
        IA, IB = INST("a", "X", "k"), INST("b", "X", k2)
        ra = c.st("mpd", [ca, iha], NMk(IA, "M"))
        rb = c.st("mpd", [cb, ihb], NMk(IB, "M"))
        v = knm_node_val(p, c, op, IA, IB, mm, ra, rb)
        xlw = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), c.get("X e. KEx")], "X e. LW")
        e = p.st(INSTEQ[op], [vex(p, "a"), vex(p, "b")], "( ( X e. LW /\\ k e. _om ) -> %s = %s )" % (INST(w, "X", "k"), node(op, IA, IB)))
        eb = c.st("syl2anc", [xlw, kk, e], "%s = %s" % (INST(w, "X", "k"), node(op, IA, IB)))
        r = transport_nm(p, c, eb, INST(w, "X", "k"), node(op, IA, IB), v)
        labs[op] = p.st("ex", [r], "( %s -> %s )" % (tstr((D_t, BIND)), body(w, {"k": "k"})))
    b = ind.finish_bin(labs)
    R = ind.run(out["bv"], out["so"], out["co"], b)
    wrap(p, R, ind, "A", (("A e. KEx", "X e. KEx"), ("M e. ~P _om", "K e. _om"), (NMk("A", "M"), NMk("X", "M"))),
         lambda c: c.st("jca", [c.st("jca", [c.get("X e. KEx"), c.get("M e. ~P _om")], "( X e. KEx /\\ M e. ~P _om )"), c.get(NMk("X", "M"))], ka),
         {"k": "K"}, {"k": "K e. _om"}, imp_hyp=NMk("A", "M"))
    p.done()


gen_knminst()

if __name__ == "__main__":
    open("k11a.msrc", "w").write("\n".join(L) + "\n")
