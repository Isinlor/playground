#!/usr/bin/env python3
"""Hand-guided semantic cores ksem<rule> for the k-layer judgment.
Each core proves its CS_<rule> statement (from genkd.py).  The prologue and
epilogue (renaming the premises' bound variables, unpacking the context,
generalizing over the valuation) are shared; the middle is per rule."""
import genkd
from genkd import RULES, conj, leaves, build, VLK, VDQ, split_j, vj, D1, D2, D3, LV, OMM

V = "<. s , <. f , T >. >."
V3 = "( s e. %s /\\ f e. %s /\\ T e. %s )" % (D1, D2, D3)


def IV(e, v=V):
    return "( ( KI ` %s ) ` %s )" % (e, v)


def cbv(p):
    """premise validity with bound s f renamed to d e"""
    return p.replace("A. s e. ", "A. d e. ", 1).replace("A. f e. ", "A. e e. ", 1).replace("<. s , <. f , T >. >.", "<. d , <. e , T >. >.").replace("( f ` ", "( e ` ")


class Core:
    def __init__(self, r):
        self.r = r
        self.lines = []
        self.n = 0
        self.lab = {}

    def st(self, rule, refs, stmt, name=None):
        self.n += 1
        n = name or "z%d" % self.n
        self.lines.append("%s %s %s :: |- %s" % (n, rule, " ".join(refs), stmt))
        return n

    def raw(self, ln):
        self.lines.append(ln)


def core_text(r, body):
    """body(c, ctx) -> label proving ( HS -> CONC ) ; returns full @thm text"""
    name = r["name"]
    c = Core(r)
    srt = genkd.sorts_of(r)
    SORTS = conj(srt)
    K = "( T KMod E /\\ %s )" % SORTS
    prems = [vj(p) for p in r["prem"]]
    prems2 = [cbv(p) for p in prems]
    concl = vj(r["concl"])
    tag, comps = split_j(r["concl"])
    g = comps[0]
    SAT = "( ( KSat ` %s ) ` %s ) = 1o" % (g, V)
    # CONC: the body of concl after "A. s A. f ( SAT -> "
    pre = "A. s e. %s A. f e. %s ( %s -> " % (D1, D2, SAT)
    assert concl.startswith(pre), concl[:200]
    CONC = concl[len(pre):-2]
    if prems:
        PV2 = conj(prems2)
        KP = "( %s /\\ %s )" % (K, PV2)
    else:
        KP = K
    H = "( %s /\\ ( s e. %s /\\ f e. %s ) )" % (KP, D1, D2)
    HS = "( %s /\\ %s )" % (H, SAT)
    ctx = dict(HS=HS, V=V, SAT=SAT, CONC=CONC, prems2=prems2)
    # prologue
    if prems:
        k0 = c.st("simplll", [], "( %s -> %s )" % (HS, K))
    else:
        k0 = c.st("simpll", [], "( %s -> %s )" % (HS, K))
    km = c.st("simpld", [k0], "( %s -> T KMod E )" % HS, "pk")
    c.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3, "pt0")
    c.st("syl", ["pk", "pt0"], "( %s -> T e. %s )" % (HS, D3), "pt")
    so = c.st("simprd", [k0], "( %s -> %s )" % (HS, SORTS))
    lv = leaves(srt, so, HS, lambda l, refs, stmt: c.st(l, refs, stmt))
    for k, (v, s_) in enumerate(r["vars"]):
        c.raw("p_%s idi? %s" % (v, lv[k]))
    if r["side"]:
        c.raw("p_side idi? %s" % lv[len(r["vars"])])
    if prems:
        sf = c.st("simplr", [], "( %s -> ( s e. %s /\\ f e. %s ) )" % (HS, D1, D2))
    else:
        sf = c.st("simplr", [], "( %s -> ( s e. %s /\\ f e. %s ) )" % (HS, D1, D2))
    c.st("simpld", [sf], "( %s -> s e. %s )" % (HS, D1), "ps")
    c.st("simprd", [sf], "( %s -> f e. %s )" % (HS, D2), "pf")
    c.st("simpr", [], "( %s -> %s )" % (HS, SAT), "psat")
    c.st("3jca", ["ps", "pf", "pt"], "( %s -> %s )" % (HS, V3), "pv3")
    if prems:
        pp = c.st("simpllr", [], "( %s -> %s )" % (HS, PV2))
        pls = leaves(prems2, pp, HS, lambda l, refs, stmt: c.st(l, refs, stmt))
        for k, l_ in enumerate(pls):
            c.raw("pp%d idi? %s" % (k + 1, l_))
    goal = body(c, ctx)
    # epilogue
    e1 = c.st("ex", [goal], "( %s -> ( %s -> %s ) )" % (H, SAT, CONC))
    e2 = c.st("ralrimivva", [e1], "( %s -> %s )" % (KP, concl))
    if prems:
        e3 = c.st("ex", [e2], "( %s -> ( %s -> %s ) )" % (K, PV2, concl))
        # ( PV <-> PV2 )
        bis = []
        for p, p2 in zip(prems, prems2):
            # p : A. s e. D1 A. f e. D2 phi(s,f) ; rename
            inner = p[len("A. s e. %s A. f e. %s " % (D1, D2)):]
            inner_s = inner.replace("<. s , <. f , T >. >.", "<. d , <. f , T >. >.")
            inner2 = p2[len("A. d e. %s A. e e. %s " % (D1, D2)):]
            h1 = c.st("!cong", [], "( s = d -> ( %s <-> %s ) )" % (inner, inner_s))
            h2 = c.st("!cong", [], "( f = e -> ( %s <-> %s ) )" % (inner_s, inner2))
            bis.append((c.st("cbvral2vw", [h1, h2], "( %s <-> %s )" % (p, p2)), p, p2))
        def bconj(bs):
            if len(bs) == 1:
                return bs[0]
            if len(bs) == 2:
                l = c.st("anbi12i", [bs[0][0], bs[1][0]], "( %s <-> %s )" % (conj([bs[0][1], bs[1][1]]), conj([bs[0][2], bs[1][2]])))
                return (l, conj([bs[0][1], bs[1][1]]), conj([bs[0][2], bs[1][2]]))
            l = c.st("3anbi123i", [b[0] for b in bs], "( %s <-> %s )" % (conj([b[1] for b in bs]), conj([b[2] for b in bs])))
            return (l, conj([b[1] for b in bs]), conj([b[2] for b in bs]))
        bb = bconj(bis)
        c.st("biimtrid", [bb[0], e3], "( %s -> ( %s -> %s ) )" % (K, conj(prems), concl))
    lines = []
    for ln in c.lines:
        lines.append(ln)
    # resolve "idi?" aliases by renaming labels
    alias = {}
    out = []
    for ln in lines:
        if " idi? " in ln:
            a, b = ln.split(" idi? ")
            alias[a.strip()] = b.strip()
            continue
        out.append(ln)
    def res(tok):
        while tok in alias:
            tok = alias[tok]
        return tok
    out2 = []
    for ln in out:
        left, right = ln.split(" :: ", 1)
        ws = left.split()
        ws = [ws[0], ws[1]] + [res(t) for t in ws[2:]]
        out2.append(" ".join(ws) + " :: " + right)
    txt = ["@thm ksem" + name, "@desc Semantic core of rule %s." % name] + out2 + ["@end", ""]
    return "\n".join(txt)


# ---------------------------------------------------------------- bodies

def LIFT(e): return genkd.lift(e)
SH = "<. s , <. ( v e. _om |-> ( f ` suc v ) ) , T >. >."
SHF = "( v e. _om |-> ( f ` suc v ) )"
KS = "( %s KCons ( f ` (/) ) )" % SHF


def lift_shift(c, x, tag):
    """emit steps: ( HS -> [[lift x]](V) = [[x]](SH) ) given p_x : x e. KEx"""
    HS = c.ctxHS
    a = c.st("kushsplit", [], "( f e. %s -> f = %s )" % (D2, KS))
    b = c.st("syl", ["pf", a], "( %s -> f = %s )" % (HS, KS))
    d = c.st("!cong", [], "( f = %s -> %s = %s )" % (KS, IV(LIFT(x)), IV(LIFT(x), "<. s , <. %s , T >. >." % KS)))
    e = c.st("syl", [b, d], "( %s -> %s = %s )" % (HS, IV(LIFT(x)), IV(LIFT(x), "<. s , <. %s , T >. >." % KS)))
    f1 = c.st("elmapi", [], "( f e. %s -> f : _om --> LW )" % D2)
    f2 = c.st("syl", ["pf", f1], "( %s -> f : _om --> LW )" % HS)
    f3 = c.st("peano1", [], "(/) e. _om")
    f4 = c.st("a1i", [f3], "( %s -> (/) e. _om )" % HS)
    f5 = c.st("ffvelcdmd", [f2, f4], "( %s -> ( f ` (/) ) e. LW )" % HS)
    g1 = c.st("kushcl", [], "( f e. %s -> %s e. %s )" % (D2, SHF, D2))
    g2 = c.st("syl", ["pf", g1], "( %s -> %s e. %s )" % (HS, SHF, D2))
    g3 = c.st("3jca", ["ps", g2, "pt"], "( %s -> ( s e. %s /\\ %s e. %s /\\ T e. %s ) )" % (HS, D1, SHF, D2, D3))
    h1 = c.st("kilift1", [], "( ( %s e. KEx /\\ ( f ` (/) ) e. LW /\\ ( s e. %s /\\ %s e. %s /\\ T e. %s ) ) -> %s = %s )" % (
        x, D1, SHF, D2, D3, IV(LIFT(x), "<. s , <. %s , T >. >." % KS), IV(x, SH)))
    h2 = c.st("syl3anc", ["p_" + x, f5, g3, h1], "( %s -> %s = %s )" % (HS, IV(LIFT(x), "<. s , <. %s , T >. >." % KS), IV(x, SH)))
    return c.st("eqtrd", [e, h2], "( %s -> %s = %s )" % (HS, IV(LIFT(x)), IV(x, SH))), g2


def sat_split(c, a, g):
    HS = c.ctxHS
    va = c.st("vex", [], "%s e. _V" % a)
    vg = c.st("vex", [], "%s e. _V" % g)
    s1 = c.st("ksatsplit", [va, vg], "( %s -> ( ( ( KSat ` <. 1o , <. %s , %s >. >. ) ` %s ) = 1o <-> ( ( f ` (/) ) e. %s /\\ ( ( KSat ` %s ) ` %s ) = 1o ) ) )" % (
        V3, a, g, V, IV(a, SH), g, SH))
    s2 = c.st("syl", ["pv3", s1], "( %s -> ( ( ( KSat ` <. 1o , <. %s , %s >. >. ) ` %s ) = 1o <-> ( ( f ` (/) ) e. %s /\\ ( ( KSat ` %s ) ` %s ) = 1o ) ) )" % (
        HS, a, g, V, IV(a, SH), g, SH))
    return c.st("mpbid", ["psat", s2], "( %s -> ( ( f ` (/) ) e. %s /\\ ( ( KSat ` %s ) ` %s ) = 1o ) )" % (HS, IV(a, SH), g, SH))


def inst_prem(c, k, dterm, eterm, body_from, body_to):
    """instantiate premise k (bound d e) at d := dterm, e := eterm.
    body_from: inner formula with d e; returns label of ( dterm e. D1 /\\ eterm e. D2 ) -> ( P' -> inner(dterm,eterm) )"""
    p2 = c.ctx["prems2"][k - 1]
    inner = p2[len("A. d e. %s A. e e. %s " % (D1, D2)):]
    mid = inner.replace("<. d , <. e , T >. >.", "<. %s , <. e , T >. >." % dterm)
    fin = mid.replace("<. %s , <. e , T >. >." % dterm, "<. %s , <. %s , T >. >." % (dterm, eterm)).replace("( e ` ", "( %s ` " % eterm)
    h1 = c.st("!cong", [], "( d = %s -> ( %s <-> %s ) )" % (dterm, inner, mid))
    h2 = c.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (eterm, mid, fin))
    r = c.st("rspc2v", [h1, h2], "( ( %s e. %s /\\ %s e. %s ) -> ( %s -> %s ) )" % (dterm, D1, eterm, D2, p2, fin))
    return r, fin


def at_sf(c, k):
    """( HS -> premise k instance at (s,f) ) ; premise inner is ( SAT -> X ); returns label of ( HS -> X ) and X"""
    HS = c.ctxHS
    r, fin = inst_prem(c, k, "s", "f", None, None)
    sf = c.st("jca", ["ps", "pf"], "( %s -> ( s e. %s /\\ f e. %s ) )" % (HS, D1, D2))
    a = c.st("sylc", [sf, "pp%d" % k, r], "( %s -> %s )" % (HS, fin))
    # fin = ( SAT -> X )
    assert fin.startswith("( " + c.ctx["SAT"] + " -> ")
    X = fin[len("( " + c.ctx["SAT"] + " -> "):-2]
    return c.st("mpd", ["psat", a], "( %s -> %s )" % (HS, X)), X


def B_lk0(c, ctx):
    a1 = sat_split(c, "a", "g")
    a2 = c.st("simpld", [a1], "( %s -> ( f ` (/) ) e. %s )" % (c.ctxHS, IV("a", SH)))
    l, _ = lift_shift(c, "a", "a")
    return c.st("eleqtrrd", [a2, l], "( %s -> ( f ` (/) ) e. %s )" % (c.ctxHS, IV(LIFT("a"))))


def B_lks(c, ctx):
    HS = c.ctxHS
    a1 = sat_split(c, "a", "g")
    a2 = c.st("simprd", [a1], "( %s -> ( ( KSat ` g ) ` %s ) = 1o )" % (HS, SH))
    l, g2 = lift_shift(c, "b", "b")
    r, fin = inst_prem(c, 1, "s", SHF, None, None)
    j = c.st("jca", ["ps", g2], "( %s -> ( s e. %s /\\ %s e. %s ) )" % (HS, D1, SHF, D2))
    b1 = c.st("sylc", [j, "pp1", r], "( %s -> %s )" % (HS, fin))
    X = "( %s ` i ) e. %s" % (SHF, IV("b", SH))
    b2 = c.st("mpd", [a2, b1], "( %s -> %s )" % (HS, X))
    f1 = c.st("!cong", [], "( v = i -> ( f ` suc v ) = ( f ` suc i ) )")
    f2 = c.st("eqid", [], "%s = %s" % (SHF, SHF))
    f3 = c.st("fvmptg", [f1, f2], "( ( i e. _om /\\ ( f ` suc i ) e. _V ) -> ( %s ` i ) = ( f ` suc i ) )" % SHF)
    f4 = c.st("fvex", [], "( f ` suc i ) e. _V")
    f5 = c.st("mpan2", [f4, f3], "( i e. _om -> ( %s ` i ) = ( f ` suc i ) )" % SHF)
    f6 = c.st("syl", ["p_i", f5], "( %s -> ( %s ` i ) = ( f ` suc i ) )" % (HS, SHF))
    b3 = c.st("eqeltrrd", [f6, b2], "( %s -> ( f ` suc i ) e. %s )" % (HS, IV("b", SH)))
    return c.st("eleqtrrd", [b3, l], "( %s -> ( f ` suc i ) e. %s )" % (HS, IV(LIFT("b"))))


def B_bvar(c, ctx):
    HS = c.ctxHS
    p, X = at_sf(c, 1)
    vi = c.st("vex", [], "i e. _V")
    k1 = c.st("kibt", [vi], "( %s -> %s = ( f ` i ) )" % (V3, IV("<. (/) , i >.")))
    k2 = c.st("syl", ["pv3", k1], "( %s -> %s = ( f ` i ) )" % (HS, IV("<. (/) , i >.")))
    e = c.st("eqidd", [], "( %s -> %s = %s )" % (HS, IV("<. (/) , i >."), IV("<. (/) , i >.")))
    m = c.st("eqeltrd", [k2, p], "( %s -> %s e. %s )" % (HS, IV("<. (/) , i >."), IV("a")))
    return c.st("jca", [e, m], "( %s -> %s )" % (HS, ctx["CONC"]))


def B_symm(c, ctx):
    HS = c.ctxHS
    p, X = at_sf(c, 1)
    e = c.st("simpld", [p], "( %s -> %s = %s )" % (HS, IV("x"), IV("w")))
    m = c.st("simprd", [p], "( %s -> %s e. %s )" % (HS, IV("x"), IV("a")))
    e2 = c.st("eqcomd", [e], "( %s -> %s = %s )" % (HS, IV("w"), IV("x")))
    m2 = c.st("eqeltrd", [e2, m], "( %s -> %s e. %s )" % (HS, IV("w"), IV("a")))
    return c.st("jca", [e2, m2], "( %s -> %s )" % (HS, ctx["CONC"]))


def B_trans(c, ctx):
    HS = c.ctxHS
    p, X = at_sf(c, 1)
    q, Y = at_sf(c, 2)
    e = c.st("simpld", [p], "( %s -> %s = %s )" % (HS, IV("x"), IV("w")))
    m = c.st("simprd", [p], "( %s -> %s e. %s )" % (HS, IV("x"), IV("a")))
    e2 = c.st("simpld", [q], "( %s -> %s = %s )" % (HS, IV("w"), IV("z")))
    e3 = c.st("eqtrd", [e, e2], "( %s -> %s = %s )" % (HS, IV("x"), IV("z")))
    return c.st("jca", [e3, m], "( %s -> %s )" % (HS, ctx["CONC"]))


BODIES = dict(lk0=B_lk0, lks=B_lks, bvar=B_bvar, symm=B_symm, trans=B_trans)

def kist(c, lv, lvex):
    """( HS -> [[sort lv]](V) = ( LSort ` ( ( KEv ` lv ) ` s ) ) )"""
    HS = c.ctxHS
    a = c.st("kist", [lvex], "( %s -> %s = ( LSort ` ( ( KEv ` %s ) ` s ) ) )" % (V3, IV("<. 1o , %s >." % lv), lv))
    return c.st("syl", ["pv3", a], "( %s -> %s = ( LSort ` ( ( KEv ` %s ) ` s ) ) )" % (HS, IV("<. 1o , %s >." % lv), lv))


def vexl(c, v):
    return c.st("vex", [], "%s e. _V" % v)


def B_sortdf(c, ctx):
    HS = c.ctxHS
    side = "A. q e. %s ( ( KEv ` l ) ` q ) = ( ( KEv ` m ) ` q )" % D1
    a = c.st("!cong", [], "( q = s -> ( ( ( KEv ` l ) ` q ) = ( ( KEv ` m ) ` q ) <-> ( ( KEv ` l ) ` s ) = ( ( KEv ` m ) ` s ) ) )")
    b = c.st("rspcv", [a], "( s e. %s -> ( %s -> ( ( KEv ` l ) ` s ) = ( ( KEv ` m ) ` s ) ) )" % (D1, side))
    d = c.st("sylc", ["ps", "p_side", b], "( %s -> ( ( KEv ` l ) ` s ) = ( ( KEv ` m ) ` s ) )" % HS)
    e = c.st("fveq2d", [d], "( %s -> ( LSort ` ( ( KEv ` l ) ` s ) ) = ( LSort ` ( ( KEv ` m ) ` s ) ) )" % HS)
    k1 = kist(c, "l", vexl(c, "l"))
    k2 = kist(c, "m", vexl(c, "m"))
    o = c.st("opex", [], "<. 1o , l >. e. _V")
    k3 = kist(c, "<. 1o , l >.", o)
    k4a = c.st("kevsv", [vexl(c, "l")], "( s e. %s -> ( ( KEv ` <. 1o , l >. ) ` s ) = suc ( ( KEv ` l ) ` s ) )" % D1)
    k4b = c.st("syl", ["ps", k4a], "( %s -> ( ( KEv ` <. 1o , l >. ) ` s ) = suc ( ( KEv ` l ) ` s ) )" % HS)
    k4 = c.st("fveq2d", [k4b], "( %s -> ( LSort ` ( ( KEv ` <. 1o , l >. ) ` s ) ) = ( LSort ` suc ( ( KEv ` l ) ` s ) ) )" % HS)
    k5a = c.st("kevom", [], "( ( s e. %s /\\ l e. %s ) -> ( ( KEv ` l ) ` s ) e. _om )" % (D1, LV))
    k5 = c.st("syl2anc", ["ps", "p_l", k5a], "( %s -> ( ( KEv ` l ) ` s ) e. _om )" % HS)
    k6a = c.st("lsortel", [], "( ( ( KEv ` l ) ` s ) e. _om -> ( LSort ` ( ( KEv ` l ) ` s ) ) e. ( LSort ` suc ( ( KEv ` l ) ` s ) ) )")
    k6 = c.st("syl", [k5, k6a], "( %s -> ( LSort ` ( ( KEv ` l ) ` s ) ) e. ( LSort ` suc ( ( KEv ` l ) ` s ) ) )" % HS)
    q1 = c.st("eqtrd", [k1, e], "( %s -> %s = ( LSort ` ( ( KEv ` m ) ` s ) ) )" % (HS, IV("<. 1o , l >.")))
    q2 = c.st("eqtr4d", [q1, k2], "( %s -> %s = %s )" % (HS, IV("<. 1o , l >."), IV("<. 1o , m >.")))
    q3 = c.st("eqtrd", [k3, k4], "( %s -> %s = ( LSort ` suc ( ( KEv ` l ) ` s ) ) )" % (HS, IV("<. 1o , <. 1o , l >. >.")))
    q4 = c.st("eleqtrrd", [k6, q3], "( %s -> ( LSort ` ( ( KEv ` l ) ` s ) ) e. %s )" % (HS, IV("<. 1o , <. 1o , l >. >.")))
    q5 = c.st("eqeltrd", [k1, q4], "( %s -> %s e. %s )" % (HS, IV("<. 1o , l >."), IV("<. 1o , <. 1o , l >. >.")))
    return c.st("jca", [q2, q5], "( %s -> %s )" % (HS, ctx["CONC"]))


SUN = "( n e. _om |-> ( ( KEv ` ( u ` n ) ) ` s ) )"
SWN = "( n e. _om |-> ( ( KEv ` ( w ` n ) ) ` s ) )"
SUJ = "( j e. _om |-> ( ( KEv ` ( u ` j ) ) ` s ) )"


def sucl(c):
    """( HS -> SUJ e. D1 )"""
    a = c.st("kusucl", [], "( ( s e. %s /\\ u e. %s ) -> %s e. %s )" % (D1, OMM, SUJ, D1))
    return c.st("syl2anc", ["ps", "p_u", a], "( %s -> %s e. %s )" % (c.ctxHS, SUJ, D1))


def cbv_sf(c, phi_sf, lab_fact):
    """from ( HS -> A. s e. D1 A. f e. D2 phi(s,f) ) give ( HS -> A. d A. e phi(d,e) )"""
    HS = c.ctxHS
    phi_df = phi_sf.replace("<. s , <. f , T >. >.", "<. d , <. f , T >. >.").replace("( ( T ` c ) ` s )", "( ( T ` c ) ` d )")
    phi_de = phi_df.replace("<. d , <. f , T >. >.", "<. d , <. e , T >. >.")
    h1 = c.st("!cong", [], "( s = d -> ( %s <-> %s ) )" % (phi_sf, phi_df))
    h2 = c.st("!cong", [], "( f = e -> ( %s <-> %s ) )" % (phi_df, phi_de))
    full1 = "A. s e. %s A. f e. %s %s" % (D1, D2, phi_sf)
    full2 = "A. d e. %s A. e e. %s %s" % (D1, D2, phi_de)
    b = c.st("cbvral2vw", [h1, h2], "( %s <-> %s )" % (full1, full2))
    return c.st("sylib", [lab_fact, b], "( %s -> %s )" % (HS, full2)), phi_de


def inst_de(c, lab, phi_de, dterm, eterm, dmem, emem):
    HS = c.ctxHS
    mid = phi_de.replace("<. d , <. e , T >. >.", "<. %s , <. e , T >. >." % dterm).replace("( ( T ` c ) ` d )", "( ( T ` c ) ` %s )" % dterm)
    fin = mid.replace("<. %s , <. e , T >. >." % dterm, "<. %s , <. %s , T >. >." % (dterm, eterm))
    h1 = c.st("!cong", [], "( d = %s -> ( %s <-> %s ) )" % (dterm, phi_de, mid))
    h2 = c.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (eterm, mid, fin))
    full2 = "A. d e. %s A. e e. %s %s" % (D1, D2, phi_de)
    r = c.st("rspc2v", [h1, h2], "( ( %s e. %s /\\ %s e. %s ) -> ( %s -> %s ) )" % (dterm, D1, eterm, D2, full2, fin))
    j = c.st("jca", [dmem, emem], "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (HS, dterm, D1, eterm, D2))
    return c.st("sylc", [j, lab, r], "( %s -> %s )" % (HS, fin)), fin


MODT = "( T e. %s /\\ A. n e. _om A. j e. _om A. y e. KEx ( <. n , <. j , y >. >. e. ( 1st ` E ) -> A. s e. %s A. f e. %s ( ( T ` n ) ` s ) e. ( ( KI ` y ) ` <. s , <. f , T >. >. ) ) /\\ A. j e. _om A. v e. KEx A. d e. KEx A. y e. KEx ( <. j , <. v , <. d , y >. >. >. e. ( 2nd ` E ) -> A. s e. %s A. f e. %s ( ( ( KI ` v ) ` <. s , <. f , T >. >. ) = ( ( KI ` d ) ` <. s , <. f , T >. >. ) /\\ ( ( KI ` v ) ` <. s , <. f , T >. >. ) e. ( ( KI ` y ) ` <. s , <. f , T >. >. ) ) ) )" % (D3, D1, D2, D1, D2)


def B_constdf(c, ctx):
    HS = c.ctxHS
    vc, vu, vw = vexl(c, "c"), vexl(c, "u"), vexl(c, "w")
    c1a = c.st("kict", [vc, vu], "( %s -> %s = ( ( T ` c ) ` %s ) )" % (V3, IV("<. 2o , <. c , u >. >."), SUN))
    c1 = c.st("syl", ["pv3", c1a], "( %s -> %s = ( ( T ` c ) ` %s ) )" % (HS, IV("<. 2o , <. c , u >. >."), SUN))
    c2a = c.st("kict", [vc, vw], "( %s -> %s = ( ( T ` c ) ` %s ) )" % (V3, IV("<. 2o , <. c , w >. >."), SWN))
    c2 = c.st("syl", ["pv3", c2a], "( %s -> %s = ( ( T ` c ) ` %s ) )" % (HS, IV("<. 2o , <. c , w >. >."), SWN))
    side2 = "A. o e. _om A. q e. %s ( ( KEv ` ( u ` o ) ) ` q ) = ( ( KEv ` ( w ` o ) ) ` q )" % D1
    sd = c.st("simprd", ["p_side"], "( %s -> %s )" % (HS, side2))
    h1 = c.st("!cong", [], "( o = n -> ( ( ( KEv ` ( u ` o ) ) ` q ) = ( ( KEv ` ( w ` o ) ) ` q ) <-> ( ( KEv ` ( u ` n ) ) ` q ) = ( ( KEv ` ( w ` n ) ) ` q ) ) )")
    h2 = c.st("!cong", [], "( q = s -> ( ( ( KEv ` ( u ` n ) ) ` q ) = ( ( KEv ` ( w ` n ) ) ` q ) <-> ( ( KEv ` ( u ` n ) ) ` s ) = ( ( KEv ` ( w ` n ) ) ` s ) ) )")
    r = c.st("rspc2v", [h1, h2], "( ( n e. _om /\\ s e. %s ) -> ( %s -> ( ( KEv ` ( u ` n ) ) ` s ) = ( ( KEv ` ( w ` n ) ) ` s ) ) )" % (D1, side2))
    HN = "( %s /\\ n e. _om )" % HS
    n1 = c.st("simpr", [], "( %s -> n e. _om )" % HN)
    n2 = c.st("adantr", ["ps"], "( %s -> s e. %s )" % (HN, D1))
    n3 = c.st("jca", [n1, n2], "( %s -> ( n e. _om /\\ s e. %s ) )" % (HN, D1))
    n4 = c.st("adantr", [sd], "( %s -> %s )" % (HN, side2))
    n5 = c.st("sylc", [n3, n4, r], "( %s -> ( ( KEv ` ( u ` n ) ) ` s ) = ( ( KEv ` ( w ` n ) ) ` s ) )" % HN)
    m = c.st("mpteq2dva", [n5], "( %s -> %s = %s )" % (HS, SUN, SWN))
    m2 = c.st("fveq2d", [m], "( %s -> ( ( T ` c ) ` %s ) = ( ( T ` c ) ` %s ) )" % (HS, SUN, SWN))
    eqa = c.st("eqtrd", [c1, m2], "( %s -> %s = ( ( T ` c ) ` %s ) )" % (HS, IV("<. 2o , <. c , u >. >."), SWN))
    eq = c.st("eqtr4d", [eqa, c2], "( %s -> %s = %s )" % (HS, IV("<. 2o , <. c , u >. >."), IV("<. 2o , <. c , w >. >.")))
    # model
    k1 = c.st("kmodbr", [], "( T KMod E -> %s )" % MODT)
    k2 = c.st("syl", ["pk", k1], "( %s -> %s )" % (HS, MODT))
    A3 = "A. n e. _om A. j e. _om A. y e. KEx ( <. n , <. j , y >. >. e. ( 1st ` E ) -> A. s e. %s A. f e. %s ( ( T ` n ) ` s ) e. ( ( KI ` y ) ` <. s , <. f , T >. >. ) )" % (D1, D2)
    k3 = c.st("simp2d", [k2], "( %s -> %s )" % (HS, A3))
    F1 = "( <. n , <. j , y >. >. e. ( 1st ` E ) -> A. s e. %s A. f e. %s ( ( T ` n ) ` s ) e. ( ( KI ` y ) ` <. s , <. f , T >. >. ) )" % (D1, D2)
    F2 = F1.replace("<. n ,", "<. c ,").replace("( T ` n )", "( T ` c )")
    F3 = F2.replace("<. j , y >.", "<. k , y >.")
    F4 = F3.replace("<. k , y >.", "<. k , t >.").replace("( KI ` y )", "( KI ` t )")
    g1 = c.st("!cong", [], "( n = c -> ( %s <-> %s ) )" % (F1, F2))
    g2 = c.st("!cong", [], "( j = k -> ( %s <-> %s ) )" % (F2, F3))
    g3 = c.st("!cong", [], "( y = t -> ( %s <-> %s ) )" % (F3, F4))
    g4 = c.st("rspc3v", [g1, g2, g3], "( ( c e. _om /\\ k e. _om /\\ t e. KEx ) -> ( %s -> %s ) )" % (A3, F4))
    g5 = c.st("3jca", ["p_c", "p_k", "p_t"], "( %s -> ( c e. _om /\\ k e. _om /\\ t e. KEx ) )" % HS)
    g6 = c.st("sylc", [g5, k3, g4], "( %s -> %s )" % (HS, F4))
    g7 = c.st("simpld", ["p_side"], "( %s -> <. c , <. k , t >. >. e. ( 1st ` E ) )" % HS)
    phi = "( ( T ` c ) ` s ) e. ( ( KI ` t ) ` <. s , <. f , T >. >. )"
    g8 = c.st("mpd", [g7, g6], "( %s -> A. s e. %s A. f e. %s %s )" % (HS, D1, D2, phi))
    g9, phide = cbv_sf(c, phi, g8)
    e_jn0 = c.st("!cong", [], "( j = n -> ( ( KEv ` ( u ` j ) ) ` s ) = ( ( KEv ` ( u ` n ) ) ` s ) )")
    e_jn = c.st("cbvmptv", [e_jn0], "%s = %s" % (SUJ, SUN))
    su = sucl(c)
    sun = c.st("eqeltrrid", [e_jn, su], "( %s -> %s e. %s )" % (HS, SUN, D1))
    g10, fin = inst_de(c, g9, phide, SUN, "f", sun, "pf")
    ki = c.st("kiinsl", [], "( ( t e. KEx /\\ u e. %s /\\ %s ) -> %s = %s )" % (OMM, V3, IV("( ( KInsL ` t ) ` u )"), IV("t", "<. %s , <. f , T >. >." % SUJ)))
    ki2 = c.st("syl3anc", ["p_t", "p_u", "pv3", ki], "( %s -> %s = %s )" % (HS, IV("( ( KInsL ` t ) ` u )"), IV("t", "<. %s , <. f , T >. >." % SUJ)))
    cg = c.st("!cong", [], "( %s = %s -> %s = %s )" % (SUJ, SUN, IV("t", "<. %s , <. f , T >. >." % SUJ), IV("t", "<. %s , <. f , T >. >." % SUN)))
    cg2 = c.st("ax-mp", [e_jn, cg], "%s = %s" % (IV("t", "<. %s , <. f , T >. >." % SUJ), IV("t", "<. %s , <. f , T >. >." % SUN)))
    ki3 = c.st("eqtrdi", [ki2, cg2], "( %s -> %s = %s )" % (HS, IV("( ( KInsL ` t ) ` u )"), IV("t", "<. %s , <. f , T >. >." % SUN)))
    mm = c.st("eleqtrrd", [g10, ki3], "( %s -> ( ( T ` c ) ` %s ) e. %s )" % (HS, SUN, IV("( ( KInsL ` t ) ` u )")))
    mem = c.st("eqeltrd", [c1, mm], "( %s -> %s e. %s )" % (HS, IV("<. 2o , <. c , u >. >."), IV("( ( KInsL ` t ) ` u )")))
    return c.st("jca", [eq, mem], "( %s -> %s )" % (HS, ctx["CONC"]))


FY = "<. s , <. ( f KCons y ) , T >. >."


def kilw(c, e):
    a = c.st("kilw", [], "( ( %s e. KEx /\\ %s ) -> %s e. LW )" % (e, V3, IV(e)))
    return c.st("syl2anc", ["p_" + e, "pv3", a], "( %s -> %s e. LW )" % (c.ctxHS, IV(e)))


def B_appdf(c, ctx):
    HS = c.ctxHS
    p1, X1 = at_sf(c, 1)
    p2, X2 = at_sf(c, 2)
    e1 = c.st("simpld", [p1], "( %s -> %s = %s )" % (HS, IV("o"), IV("h")))
    m1 = c.st("simprd", [p1], "( %s -> %s e. %s )" % (HS, IV("o"), IV("<. 5o , <. a , b >. >.")))
    e2 = c.st("simpld", [p2], "( %s -> %s = %s )" % (HS, IV("x"), IV("w")))
    m2 = c.st("simprd", [p2], "( %s -> %s e. %s )" % (HS, IV("x"), IV("a")))
    a1a = c.st("kiat", [vexl(c, "o"), vexl(c, "x")], "( %s -> %s = ( %s \" { %s } ) )" % (V3, IV("<. 3o , <. o , x >. >."), IV("o"), IV("x")))
    a1 = c.st("syl", ["pv3", a1a], "( %s -> %s = ( %s \" { %s } ) )" % (HS, IV("<. 3o , <. o , x >. >."), IV("o"), IV("x")))
    a2a = c.st("kiat", [vexl(c, "h"), vexl(c, "w")], "( %s -> %s = ( %s \" { %s } ) )" % (V3, IV("<. 3o , <. h , w >. >."), IV("h"), IV("w")))
    a2 = c.st("syl", ["pv3", a2a], "( %s -> %s = ( %s \" { %s } ) )" % (HS, IV("<. 3o , <. h , w >. >."), IV("h"), IV("w")))
    s1 = c.st("sneqd", [e2], "( %s -> { %s } = { %s } )" % (HS, IV("x"), IV("w")))
    a3 = c.st("imaeq12d", [e1, s1], "( %s -> ( %s \" { %s } ) = ( %s \" { %s } ) )" % (HS, IV("o"), IV("x"), IV("h"), IV("w")))
    eq = c.st("3eqtr4d", [a3, a1, a2], "( %s -> %s = %s )" % (HS, IV("<. 3o , <. o , x >. >."), IV("<. 3o , <. h , w >. >.")))
    PI = "PiL y e. ( %s i^i LW ) %s" % (IV("a"), IV("b", FY))
    a4a = c.st("kift", [vexl(c, "a"), vexl(c, "b")], "( %s -> %s = %s )" % (V3, IV("<. 5o , <. a , b >. >."), PI))
    a4 = c.st("syl", ["pv3", a4a], "( %s -> %s = %s )" % (HS, IV("<. 5o , <. a , b >. >."), PI))
    a5 = c.st("eleqtrd", [m1, a4], "( %s -> %s e. %s )" % (HS, IV("o"), PI))
    a6 = kilw(c, "x")
    a7 = c.st("elind", [m2, a6], "( %s -> %s e. ( %s i^i LW ) )" % (HS, IV("x"), IV("a")))
    FX = "<. s , <. ( f KCons %s ) , T >. >." % IV("x")
    hy = c.st("!cong", [], "( y = %s -> %s = %s )" % (IV("x"), IV("b", FY), IV("b", FX)))
    a8 = c.st("pilapp", [hy], "( ( %s e. %s /\\ %s e. ( %s i^i LW ) ) -> ( %s \" { %s } ) e. %s )" % (IV("o"), PI, IV("x"), IV("a"), IV("o"), IV("x"), IV("b", FX)))
    a9 = c.st("syl2anc", [a5, a7, a8], "( %s -> ( %s \" { %s } ) e. %s )" % (HS, IV("o"), IV("x"), IV("b", FX)))
    INB = "( ( KInst ` b ) ` <. x , (/) >. )"
    a10a = c.st("kiinst0", [], "( ( b e. KEx /\\ x e. KEx /\\ %s ) -> %s = %s )" % (V3, IV(INB), IV("b", FX)))
    a10 = c.st("syl3anc", ["p_b", "p_x", "pv3", a10a], "( %s -> %s = %s )" % (HS, IV(INB), IV("b", FX)))
    a11 = c.st("eleqtrrd", [a9, a10], "( %s -> ( %s \" { %s } ) e. %s )" % (HS, IV("o"), IV("x"), IV(INB)))
    mem = c.st("eqeltrd", [a1, a11], "( %s -> %s e. %s )" % (HS, IV("<. 3o , <. o , x >. >."), IV(INB)))
    return c.st("jca", [eq, mem], "( %s -> %s )" % (HS, ctx["CONC"]))


def ext_sat(c, HY, ymem_lw, ymem_a, a, g):
    """in context HY: ( HY -> SAT(cons a g)(FY) ) and ( HY -> ( f KCons y ) e. D2 )"""
    k1 = c.st("kconscl", [], "( ( f e. %s /\\ y e. LW ) -> ( f KCons y ) e. %s )" % (D2, D2))
    pf = c.st("adantr", ["pf"], "( %s -> f e. %s )" % (HY, D2))
    k2 = c.st("syl2anc", [pf, ymem_lw, k1], "( %s -> ( f KCons y ) e. %s )" % (HY, D2))
    va, vg = vexl(c, a), vexl(c, g)
    s1 = c.st("ksatcons", [va, vg], "( ( f e. %s /\\ y e. LW /\\ ( s e. %s /\\ T e. %s ) ) -> ( ( ( KSat ` <. 1o , <. %s , %s >. >. ) ` %s ) = 1o <-> ( y e. %s /\\ ( ( KSat ` %s ) ` %s ) = 1o ) ) )" % (
        D2, D1, D3, a, g, FY, IV(a), g, V))
    ps = c.st("adantr", ["ps"], "( %s -> s e. %s )" % (HY, D1))
    pt = c.st("adantr", ["pt"], "( %s -> T e. %s )" % (HY, D3))
    st_ = c.st("jca", [ps, pt], "( %s -> ( s e. %s /\\ T e. %s ) )" % (HY, D1, D3))
    s2 = c.st("syl3anc", [pf, ymem_lw, st_, s1], "( %s -> ( ( ( KSat ` <. 1o , <. %s , %s >. >. ) ` %s ) = 1o <-> ( y e. %s /\\ ( ( KSat ` %s ) ` %s ) = 1o ) ) )" % (
        HY, a, g, FY, IV(a), g, V))
    sat = c.st("adantr", ["psat"], "( %s -> ( ( KSat ` %s ) ` %s ) = 1o )" % (HY, g, V))
    j = c.st("jca", [ymem_a, sat], "( %s -> ( y e. %s /\\ ( ( KSat ` %s ) ` %s ) = 1o ) )" % (HY, IV(a), g, V))
    s3 = c.st("mpbird", [j, s2], "( %s -> ( ( KSat ` <. 1o , <. %s , %s >. >. ) ` %s ) = 1o )" % (HY, a, g, FY))
    return s3, k2, ps


def prem_at_y(c, k, HY, ps, fk, sat):
    """instantiate premise k at (s, f KCons y) under HY ; returns label ( HY -> X ) and X"""
    r, fin = inst_prem(c, k, "s", "( f KCons y )", None, None)
    j = c.st("jca", [ps, fk], "( %s -> ( s e. %s /\\ ( f KCons y ) e. %s ) )" % (HY, D1, D2))
    pp = c.st("adantr", ["pp%d" % k], "( %s -> %s )" % (HY, c.ctx["prems2"][k - 1]))
    a = c.st("sylc", [j, pp, r], "( %s -> %s )" % (HY, fin))
    # fin = ( SATY -> X )
    import re
    i = fin.index(" = 1o -> ")
    X = fin[i + len(" = 1o -> "):-2]
    return c.st("mpd", [sat, a], "( %s -> %s )" % (HY, X)), X


def B_lamdf(c, ctx):
    HS = c.ctxHS
    p1, X1 = at_sf(c, 1)
    eqa = c.st("simpld", [p1], "( %s -> %s = %s )" % (HS, IV("a"), IV("b")))
    HY = "( %s /\\ y e. ( %s i^i LW ) )" % (HS, IV("a"))
    y1 = c.st("simpr", [], "( %s -> y e. ( %s i^i LW ) )" % (HY, IV("a")))
    y2 = c.st("elin2d", [y1], "( %s -> y e. LW )" % HY)
    y3 = c.st("elin1d", [y1], "( %s -> y e. %s )" % (HY, IV("a")))
    sat, fk, ps = ext_sat(c, HY, y2, y3, "a", "g")
    p2, X2 = prem_at_y(c, 2, HY, ps, fk, sat)
    bx = c.st("simpld", [p2], "( %s -> %s = %s )" % (HY, IV("x", FY), IV("w", FY)))
    bm = c.st("simprd", [p2], "( %s -> %s e. %s )" % (HY, IV("x", FY), IV("t", FY)))
    LA = "LamL y e. ( %s i^i LW ) %s" % (IV("a"), IV("x", FY))
    LB = "LamL y e. ( %s i^i LW ) %s" % (IV("b"), IV("w", FY))
    LAW = "LamL y e. ( %s i^i LW ) %s" % (IV("a"), IV("w", FY))
    l1a = c.st("kilt", [vexl(c, "a"), vexl(c, "x")], "( %s -> %s = %s )" % (V3, IV("<. 4o , <. a , x >. >."), LA))
    l1 = c.st("syl", ["pv3", l1a], "( %s -> %s = %s )" % (HS, IV("<. 4o , <. a , x >. >."), LA))
    l2a = c.st("kilt", [vexl(c, "b"), vexl(c, "w")], "( %s -> %s = %s )" % (V3, IV("<. 4o , <. b , w >. >."), LB))
    l2 = c.st("syl", ["pv3", l2a], "( %s -> %s = %s )" % (HS, IV("<. 4o , <. b , w >. >."), LB))
    l3 = c.st("lameq2dva", [bx], "( %s -> %s = %s )" % (HS, LA, LAW))
    i1 = c.st("ineq1d", [eqa], "( %s -> ( %s i^i LW ) = ( %s i^i LW ) )" % (HS, IV("a"), IV("b")))
    i2 = c.st("eqidd", [], "( %s -> %s = %s )" % (HS, IV("w", FY), IV("w", FY)))
    l4 = c.st("lameq12d", [i1, i2], "( %s -> %s = %s )" % (HS, LAW, LB))
    q1 = c.st("eqtrd", [l1, l3], "( %s -> %s = %s )" % (HS, IV("<. 4o , <. a , x >. >."), LAW))
    q2 = c.st("eqtrd", [q1, l4], "( %s -> %s = %s )" % (HS, IV("<. 4o , <. a , x >. >."), LB))
    eq = c.st("eqtr4d", [q2, l2], "( %s -> %s = %s )" % (HS, IV("<. 4o , <. a , x >. >."), IV("<. 4o , <. b , w >. >.")))
    PT = "PiL y e. ( %s i^i LW ) %s" % (IV("a"), IV("t", FY))
    r1 = c.st("ralrimiva", [bm], "( %s -> A. y e. ( %s i^i LW ) %s e. %s )" % (HS, IV("a"), IV("x", FY), IV("t", FY)))
    f1 = c.st("fvex", [], "%s e. _V" % IV("a"))
    f2 = c.st("inex1", [f1], "( %s i^i LW ) e. _V" % IV("a"))
    lp = c.st("lamlpi", [], "( ( ( %s i^i LW ) e. _V /\\ A. y e. ( %s i^i LW ) %s e. %s ) -> %s e. %s )" % (IV("a"), IV("a"), IV("x", FY), IV("t", FY), LA, PT))
    lp2 = c.st("mpan", [f2, lp], "( A. y e. ( %s i^i LW ) %s e. %s -> %s e. %s )" % (IV("a"), IV("x", FY), IV("t", FY), LA, PT))
    lp3 = c.st("syl", [r1, lp2], "( %s -> %s e. %s )" % (HS, LA, PT))
    k1a = c.st("kift", [vexl(c, "a"), vexl(c, "t")], "( %s -> %s = %s )" % (V3, IV("<. 5o , <. a , t >. >."), PT))
    k1 = c.st("syl", ["pv3", k1a], "( %s -> %s = %s )" % (HS, IV("<. 5o , <. a , t >. >."), PT))
    k2 = c.st("eleqtrrd", [lp3, k1], "( %s -> %s e. %s )" % (HS, LA, IV("<. 5o , <. a , t >. >.")))
    mem = c.st("eqeltrd", [l1, k2], "( %s -> %s e. %s )" % (HS, IV("<. 4o , <. a , x >. >."), IV("<. 5o , <. a , t >. >.")))
    return c.st("jca", [eq, mem], "( %s -> %s )" % (HS, ctx["CONC"]))


def B_defeqdf(c, ctx):
    HS = c.ctxHS
    p1, X1 = at_sf(c, 1)
    p2, X2 = at_sf(c, 2)
    eqa = c.st("simpld", [p1], "( %s -> %s = %s )" % (HS, IV("a"), IV("b")))
    e2 = c.st("simpld", [p2], "( %s -> %s = %s )" % (HS, IV("x"), IV("w")))
    m2 = c.st("simprd", [p2], "( %s -> %s e. %s )" % (HS, IV("x"), IV("a")))
    m3 = c.st("eleqtrd", [m2, eqa], "( %s -> %s e. %s )" % (HS, IV("x"), IV("b")))
    return c.st("jca", [e2, m3], "( %s -> %s )" % (HS, ctx["CONC"]))


def B_pirr(c, ctx):
    HS = c.ctxHS
    p1, X1 = at_sf(c, 1)
    p2, X2 = at_sf(c, 2)
    p3, X3 = at_sf(c, 3)
    m1 = c.st("simprd", [p1], "( %s -> %s e. %s )" % (HS, IV("p"), IV("<. 1o , <. (/) , (/) >. >.")))
    o = c.st("opex", [], "<. (/) , (/) >. e. _V")
    k1 = kist(c, "<. (/) , (/) >.", o)
    k2a = c.st("kev0v", [], "( s e. %s -> ( ( KEv ` <. (/) , (/) >. ) ` s ) = (/) )" % D1)
    k2b = c.st("syl", ["ps", k2a], "( %s -> ( ( KEv ` <. (/) , (/) >. ) ` s ) = (/) )" % HS)
    k2 = c.st("fveq2d", [k2b], "( %s -> ( LSort ` ( ( KEv ` <. (/) , (/) >. ) ` s ) ) = ( LSort ` (/) ) )" % HS)
    k3 = c.st("lsort0", [], "( LSort ` (/) ) = 2o")
    k4 = c.st("eqtrd", [k1, k2], "( %s -> %s = ( LSort ` (/) ) )" % (HS, IV("<. 1o , <. (/) , (/) >. >.")))
    k5 = c.st("eqtrdi", [k4, k3], "( %s -> %s = 2o )" % (HS, IV("<. 1o , <. (/) , (/) >. >.")))
    m1b = c.st("eleqtrd", [m1, k5], "( %s -> %s e. 2o )" % (HS, IV("p")))
    m2 = c.st("simprd", [p2], "( %s -> %s e. %s )" % (HS, IV("h"), IV("p")))
    m3 = c.st("simprd", [p3], "( %s -> %s e. %s )" % (HS, IV("q"), IV("p")))
    lp = c.st("lpirr", [], "( ( %s e. 2o /\\ %s e. %s /\\ %s e. %s ) -> %s = %s )" % (IV("p"), IV("h"), IV("p"), IV("q"), IV("p"), IV("h"), IV("q")))
    eq = c.st("syl3anc", [m1b, m2, m3, lp], "( %s -> %s = %s )" % (HS, IV("h"), IV("q")))
    return c.st("jca", [eq, m2], "( %s -> %s )" % (HS, ctx["CONC"]))


BODIES.update(sortdf=B_sortdf, constdf=B_constdf, appdf=B_appdf, lamdf=B_lamdf, defeqdf=B_defeqdf, pirr=B_pirr)

def B_beta(c, ctx):
    HS = c.ctxHS
    p2, X2 = at_sf(c, 2)
    m2 = c.st("simprd", [p2], "( %s -> %s e. %s )" % (HS, IV("w"), IV("a")))
    Z = IV("w")
    zl = kilw(c, "w")
    FZ = "<. s , <. ( f KCons %s ) , T >. >." % Z
    k1 = c.st("kconscl", [], "( ( f e. %s /\\ %s e. LW ) -> ( f KCons %s ) e. %s )" % (D2, Z, Z, D2))
    fk = c.st("syl2anc", ["pf", zl, k1], "( %s -> ( f KCons %s ) e. %s )" % (HS, Z, D2))
    va, vg = vexl(c, "a"), vexl(c, "g")
    s1 = c.st("ksatcons", [va, vg], "( ( f e. %s /\\ %s e. LW /\\ ( s e. %s /\\ T e. %s ) ) -> ( ( ( KSat ` <. 1o , <. a , g >. >. ) ` %s ) = 1o <-> ( %s e. %s /\\ ( ( KSat ` g ) ` %s ) = 1o ) ) )" % (
        D2, Z, D1, D3, FZ, Z, IV("a"), V))
    st_ = c.st("jca", ["ps", "pt"], "( %s -> ( s e. %s /\\ T e. %s ) )" % (HS, D1, D3))
    s2 = c.st("syl3anc", ["pf", zl, st_, s1], "( %s -> ( ( ( KSat ` <. 1o , <. a , g >. >. ) ` %s ) = 1o <-> ( %s e. %s /\\ ( ( KSat ` g ) ` %s ) = 1o ) ) )" % (HS, FZ, Z, IV("a"), V))
    j = c.st("jca", [m2, "psat"], "( %s -> ( %s e. %s /\\ ( ( KSat ` g ) ` %s ) = 1o ) )" % (HS, Z, IV("a"), V))
    sat = c.st("mpbird", [j, s2], "( %s -> ( ( KSat ` <. 1o , <. a , g >. >. ) ` %s ) = 1o )" % (HS, FZ))
    r, fin = inst_prem(c, 1, "s", "( f KCons %s )" % Z, None, None)
    jj = c.st("jca", ["ps", fk], "( %s -> ( s e. %s /\\ ( f KCons %s ) e. %s ) )" % (HS, D1, Z, D2))
    a = c.st("sylc", [jj, "pp1", r], "( %s -> %s )" % (HS, fin))
    i = fin.index(" = 1o -> ")
    X = fin[i + len(" = 1o -> "):-2]
    b = c.st("mpd", [sat, a], "( %s -> %s )" % (HS, X))
    xm = c.st("simprd", [b], "( %s -> %s e. %s )" % (HS, IV("x", FZ), IV("b", FZ)))
    LAM = "<. 4o , <. a , x >. >."
    LA = "LamL y e. ( %s i^i LW ) %s" % (IV("a"), IV("x", FY))
    o = c.st("opex", [], "%s e. _V" % LAM)
    a1a = c.st("kiat", [o, vexl(c, "w")], "( %s -> %s = ( %s \" { %s } ) )" % (V3, IV("<. 3o , <. %s , w >. >." % LAM), IV(LAM), Z))
    a1 = c.st("syl", ["pv3", a1a], "( %s -> %s = ( %s \" { %s } ) )" % (HS, IV("<. 3o , <. %s , w >. >." % LAM), IV(LAM), Z))
    l1a = c.st("kilt", [va, vexl(c, "x")], "( %s -> %s = %s )" % (V3, IV(LAM), LA))
    l1 = c.st("syl", ["pv3", l1a], "( %s -> %s = %s )" % (HS, IV(LAM), LA))
    l2 = c.st("imaeq1d", [l1], "( %s -> ( %s \" { %s } ) = ( %s \" { %s } ) )" % (HS, IV(LAM), Z, LA, Z))
    hb = c.st("!cong", [], "( y = %s -> %s = %s )" % (Z, IV("x", FY), IV("x", FZ)))
    lb = c.st("lamlbeta", [hb], "( %s e. ( %s i^i LW ) -> ( %s \" { %s } ) = %s )" % (Z, IV("a"), LA, Z, IV("x", FZ)))
    zin = c.st("elind", [m2, zl], "( %s -> %s e. ( %s i^i LW ) )" % (HS, Z, IV("a")))
    lb2 = c.st("syl", [zin, lb], "( %s -> ( %s \" { %s } ) = %s )" % (HS, LA, Z, IV("x", FZ)))
    q1 = c.st("3eqtrd", [a1, l2, lb2], "( %s -> %s = %s )" % (HS, IV("<. 3o , <. %s , w >. >." % LAM), IV("x", FZ)))
    IX = "( ( KInst ` x ) ` <. w , (/) >. )"
    IB = "( ( KInst ` b ) ` <. w , (/) >. )"
    k2a = c.st("kiinst0", [], "( ( x e. KEx /\\ w e. KEx /\\ %s ) -> %s = %s )" % (V3, IV(IX), IV("x", FZ)))
    k2 = c.st("syl3anc", ["p_x", "p_w", "pv3", k2a], "( %s -> %s = %s )" % (HS, IV(IX), IV("x", FZ)))
    k3a = c.st("kiinst0", [], "( ( b e. KEx /\\ w e. KEx /\\ %s ) -> %s = %s )" % (V3, IV(IB), IV("b", FZ)))
    k3 = c.st("syl3anc", ["p_b", "p_w", "pv3", k3a], "( %s -> %s = %s )" % (HS, IV(IB), IV("b", FZ)))
    eq = c.st("eqtr4d", [q1, k2], "( %s -> %s = %s )" % (HS, IV("<. 3o , <. %s , w >. >." % LAM), IV(IX)))
    mm = c.st("eleqtrrd", [xm, k3], "( %s -> %s e. %s )" % (HS, IV("x", FZ), IV(IB)))
    mem = c.st("eqeltrd", [q1, mm], "( %s -> %s e. %s )" % (HS, IV("<. 3o , <. %s , w >. >." % LAM), IV(IB)))
    return c.st("jca", [eq, mem], "( %s -> %s )" % (HS, ctx["CONC"]))


def B_eta(c, ctx):
    HS = c.ctxHS
    p1, X1 = at_sf(c, 1)
    m1 = c.st("simprd", [p1], "( %s -> %s e. %s )" % (HS, IV("x"), IV("<. 5o , <. a , b >. >.")))
    LX = "( ( KLift ` x ) ` <. 1o , (/) >. )"
    BODY = "<. 3o , <. %s , <. (/) , (/) >. >. >." % LX
    LAM = "<. 4o , <. a , %s >. >." % BODY
    D = "( %s i^i LW )" % IV("a")
    LA = "LamL y e. %s %s" % (D, IV(BODY, FY))
    LA2 = "LamL y e. %s ( %s \" { y } )" % (D, IV("x"))
    o = c.st("opex", [], "%s e. _V" % BODY)
    l1a = c.st("kilt", [vexl(c, "a"), o], "( %s -> %s = %s )" % (V3, IV(LAM), LA))
    l1 = c.st("syl", ["pv3", l1a], "( %s -> %s = %s )" % (HS, IV(LAM), LA))
    HY = "( %s /\\ y e. %s )" % (HS, D)
    y1 = c.st("simpr", [], "( %s -> y e. %s )" % (HY, D))
    y2 = c.st("elin2d", [y1], "( %s -> y e. LW )" % HY)
    k1 = c.st("kconscl", [], "( ( f e. %s /\\ y e. LW ) -> ( f KCons y ) e. %s )" % (D2, D2))
    pf = c.st("adantr", ["pf"], "( %s -> f e. %s )" % (HY, D2))
    fk = c.st("syl2anc", [pf, y2, k1], "( %s -> ( f KCons y ) e. %s )" % (HY, D2))
    ps = c.st("adantr", ["ps"], "( %s -> s e. %s )" % (HY, D1))
    pt = c.st("adantr", ["pt"], "( %s -> T e. %s )" % (HY, D3))
    v3y = c.st("3jca", [ps, fk, pt], "( %s -> ( s e. %s /\\ ( f KCons y ) e. %s /\\ T e. %s ) )" % (HY, D1, D2, D3))
    fl = c.st("fvex", [], "%s e. _V" % LX)
    o0 = c.st("opex", [], "<. (/) , (/) >. e. _V")
    b1a = c.st("kiat", [fl, o0], "( ( s e. %s /\\ ( f KCons y ) e. %s /\\ T e. %s ) -> %s = ( %s \" { %s } ) )" % (D1, D2, D3, IV(BODY, FY), IV(LX, FY), IV("<. (/) , (/) >.", FY)))
    b1 = c.st("syl", [v3y, b1a], "( %s -> %s = ( %s \" { %s } ) )" % (HY, IV(BODY, FY), IV(LX, FY), IV("<. (/) , (/) >.", FY)))
    b2a = c.st("kilift1", [], "( ( x e. KEx /\\ y e. LW /\\ ( s e. %s /\\ f e. %s /\\ T e. %s ) ) -> %s = %s )" % (D1, D2, D3, IV(LX, FY), IV("x")))
    px = c.st("adantr", ["p_x"], "( %s -> x e. KEx )" % HY)
    v3 = c.st("adantr", ["pv3"], "( %s -> %s )" % (HY, V3))
    b2 = c.st("syl3anc", [px, y2, v3, b2a], "( %s -> %s = %s )" % (HY, IV(LX, FY), IV("x")))
    z0 = c.st("0ex", [], "(/) e. _V")
    b3a = c.st("kibt", [z0], "( ( s e. %s /\\ ( f KCons y ) e. %s /\\ T e. %s ) -> %s = ( ( f KCons y ) ` (/) ) )" % (D1, D2, D3, IV("<. (/) , (/) >.", FY)))
    b3 = c.st("syl", [v3y, b3a], "( %s -> %s = ( ( f KCons y ) ` (/) ) )" % (HY, IV("<. (/) , (/) >.", FY)))
    b4a = c.st("kconsv0", [], "( ( f e. %s /\\ y e. LW ) -> ( ( f KCons y ) ` (/) ) = y )" % D2)
    b4 = c.st("syl2anc", [pf, y2, b4a], "( %s -> ( ( f KCons y ) ` (/) ) = y )" % HY)
    b5 = c.st("eqtrd", [b3, b4], "( %s -> %s = y )" % (HY, IV("<. (/) , (/) >.", FY)))
    b6 = c.st("sneqd", [b5], "( %s -> { %s } = { y } )" % (HY, IV("<. (/) , (/) >.", FY)))
    b7 = c.st("imaeq12d", [b2, b6], "( %s -> ( %s \" { %s } ) = ( %s \" { y } ) )" % (HY, IV(LX, FY), IV("<. (/) , (/) >.", FY), IV("x")))
    b8 = c.st("eqtrd", [b1, b7], "( %s -> %s = ( %s \" { y } ) )" % (HY, IV(BODY, FY), IV("x")))
    l2 = c.st("lameq2dva", [b8], "( %s -> %s = %s )" % (HS, LA, LA2))
    PB = "PiL y e. %s %s" % (D, IV("b", FY))
    FZz = "<. s , <. ( f KCons z ) , T >. >."
    PBz = "PiL z e. %s %s" % (D, IV("b", FZz))
    k1a = c.st("kift", [vexl(c, "a"), vexl(c, "b")], "( %s -> %s = %s )" % (V3, IV("<. 5o , <. a , b >. >."), PB))
    k1b = c.st("syl", ["pv3", k1a], "( %s -> %s = %s )" % (HS, IV("<. 5o , <. a , b >. >."), PB))
    cv = c.st("!cong", [], "( y = z -> %s = %s )" % (IV("b", FY), IV("b", FZz)))
    cb = c.st("kupilcbv", [cv], "%s = %s" % (PB, PBz))
    k2 = c.st("eqtrdi", [k1b, cb], "( %s -> %s = %s )" % (HS, IV("<. 5o , <. a , b >. >."), PBz))
    m2 = c.st("eleqtrd", [m1, k2], "( %s -> %s e. %s )" % (HS, IV("x"), PBz))
    pe = c.st("pileta", [], "( %s e. %s -> %s = %s )" % (IV("x"), PBz, LA2, IV("x")))
    pe2 = c.st("syl", [m2, pe], "( %s -> %s = %s )" % (HS, LA2, IV("x")))
    eq = c.st("3eqtrd", [l1, l2, pe2], "( %s -> %s = %s )" % (HS, IV(LAM), IV("x")))
    mem = c.st("eqeltrd", [eq, m1], "( %s -> %s e. %s )" % (HS, IV(LAM), IV("<. 5o , <. a , b >. >.")))
    return c.st("jca", [eq, mem], "( %s -> %s )" % (HS, ctx["CONC"]))


def B_extra(c, ctx):
    HS = c.ctxHS
    k1 = c.st("kmodbr", [], "( T KMod E -> %s )" % MODT)
    k2 = c.st("syl", ["pk", k1], "( %s -> %s )" % (HS, MODT))
    inner = "( <. j , <. v , <. d , y >. >. >. e. ( 2nd ` E ) -> A. s e. %s A. f e. %s ( ( ( KI ` v ) ` <. s , <. f , T >. >. ) = ( ( KI ` d ) ` <. s , <. f , T >. >. ) /\\ ( ( KI ` v ) ` <. s , <. f , T >. >. ) e. ( ( KI ` y ) ` <. s , <. f , T >. >. ) ) )" % (D1, D2)
    A4 = "A. j e. _om A. v e. KEx A. d e. KEx A. y e. KEx " + inner
    k3 = c.st("simp3d", [k2], "( %s -> %s )" % (HS, A4))
    B2 = "A. d e. KEx A. y e. KEx " + inner
    i1 = B2.replace("<. j , <. v ,", "<. k , <. v ,")
    i2 = i1.replace("<. k , <. v ,", "<. k , <. l ,").replace("( KI ` v )", "( KI ` l )")
    g1 = c.st("!cong", [], "( j = k -> ( %s <-> %s ) )" % (B2, i1))
    g2 = c.st("!cong", [], "( v = l -> ( %s <-> %s ) )" % (i1, i2))
    g3 = c.st("rspc2v", [g1, g2], "( ( k e. _om /\\ l e. KEx ) -> ( %s -> %s ) )" % (A4, i2))
    g4 = c.st("jca", ["p_k", "p_l"], "( %s -> ( k e. _om /\\ l e. KEx ) )" % HS)
    g5 = c.st("sylc", [g4, k3, g3], "( %s -> %s )" % (HS, i2))
    C0 = i2[len("A. d e. KEx A. y e. KEx "):]
    C1 = C0.replace("<. d , y >.", "<. r , y >.").replace("( KI ` d )", "( KI ` r )")
    C2 = C1.replace("<. r , y >.", "<. r , t >.").replace("( KI ` y )", "( KI ` t )")
    h1 = c.st("!cong", [], "( d = r -> ( %s <-> %s ) )" % (C0, C1))
    h2 = c.st("!cong", [], "( y = t -> ( %s <-> %s ) )" % (C1, C2))
    h3 = c.st("rspc2v", [h1, h2], "( ( r e. KEx /\\ t e. KEx ) -> ( %s -> %s ) )" % (i2, C2))
    h4 = c.st("jca", ["p_r", "p_t"], "( %s -> ( r e. KEx /\\ t e. KEx ) )" % HS)
    h5 = c.st("sylc", [h4, g5, h3], "( %s -> %s )" % (HS, C2))
    h6 = c.st("mpd", ["p_side", h5], "( %s -> A. s e. %s A. f e. %s ( %s = %s /\\ %s e. %s ) )" % (HS, D1, D2, IV("l"), IV("r"), IV("l"), IV("t")))
    phi = "( %s = %s /\\ %s e. %s )" % (IV("l"), IV("r"), IV("l"), IV("t"))
    h7, phide = cbv_sf(c, phi, h6)
    su = sucl(c)
    h8, fin = inst_de(c, h7, phide, SUJ, "f", su, "pf")
    VU = "<. %s , <. f , T >. >." % SUJ
    eqs = []
    for e in ["l", "r", "t"]:
        a = c.st("kiinsl", [], "( ( %s e. KEx /\\ u e. %s /\\ %s ) -> %s = %s )" % (e, OMM, V3, IV("( ( KInsL ` %s ) ` u )" % e), IV(e, VU)))
        eqs.append(c.st("syl3anc", ["p_" + e, "p_u", "pv3", a], "( %s -> %s = %s )" % (HS, IV("( ( KInsL ` %s ) ` u )" % e), IV(e, VU))))
    x1 = c.st("simpld", [h8], "( %s -> %s = %s )" % (HS, IV("l", VU), IV("r", VU)))
    x2 = c.st("simprd", [h8], "( %s -> %s e. %s )" % (HS, IV("l", VU), IV("t", VU)))
    q1 = c.st("eqtrd", [eqs[0], x1], "( %s -> %s = %s )" % (HS, IV("( ( KInsL ` l ) ` u )"), IV("r", VU)))
    eq = c.st("eqtr4d", [q1, eqs[1]], "( %s -> %s = %s )" % (HS, IV("( ( KInsL ` l ) ` u )"), IV("( ( KInsL ` r ) ` u )")))
    q2 = c.st("eleqtrrd", [x2, eqs[2]], "( %s -> %s e. %s )" % (HS, IV("l", VU), IV("( ( KInsL ` t ) ` u )")))
    mem = c.st("eqeltrd", [eqs[0], q2], "( %s -> %s e. %s )" % (HS, IV("( ( KInsL ` l ) ` u )"), IV("( ( KInsL ` t ) ` u )")))
    return c.st("jca", [eq, mem], "( %s -> %s )" % (HS, ctx["CONC"]))


BODIES.update(beta=B_beta, eta=B_eta, extra=B_extra)

def B_pidf(c, ctx):
    HS = c.ctxHS
    p1, X1 = at_sf(c, 1)
    eqa = c.st("simpld", [p1], "( %s -> %s = %s )" % (HS, IV("a"), IV("b")))
    m1 = c.st("simprd", [p1], "( %s -> %s e. %s )" % (HS, IV("a"), IV("<. 1o , u >.")))
    ku = kist(c, "u", vexl(c, "u"))
    LU = "( LSort ` ( ( KEv ` u ) ` s ) )"
    LL = "( LSort ` ( ( KEv ` l ) ` s ) )"
    ma = c.st("eleqtrd", [m1, ku], "( %s -> %s e. %s )" % (HS, IV("a"), LU))
    om1 = c.st("kevom", [], "( ( s e. %s /\\ u e. %s ) -> ( ( KEv ` u ) ` s ) e. _om )" % (D1, LV))
    mw = c.st("syl2anc", ["ps", "p_u", om1], "( %s -> ( ( KEv ` u ) ` s ) e. _om )" % HS)
    om2 = c.st("kevom", [], "( ( s e. %s /\\ l e. %s ) -> ( ( KEv ` l ) ` s ) e. _om )" % (D1, LV))
    nw = c.st("syl2anc", ["ps", "p_l", om2], "( %s -> ( ( KEv ` l ) ` s ) e. _om )" % HS)
    lw1 = c.st("lsortlw", [], "( ( ( ( KEv ` u ) ` s ) e. _om /\\ %s e. %s ) -> %s e. LW )" % (IV("a"), LU, IV("a")))
    alw = c.st("syl2anc", [mw, ma, lw1], "( %s -> %s e. LW )" % (HS, IV("a")))
    gu = c.st("lwuniv", [], "LW e. Univ")
    ge = c.st("gruelss", [], "( ( LW e. Univ /\\ %s e. LW ) -> %s C_ LW )" % (IV("a"), IV("a")))
    ge2 = c.st("mpan", [gu, ge], "( %s e. LW -> %s C_ LW )" % (IV("a"), IV("a")))
    ass = c.st("syl", [alw, ge2], "( %s -> %s C_ LW )" % (HS, IV("a")))
    df = c.st("dfss2", [], "( %s C_ LW <-> ( %s i^i LW ) = %s )" % (IV("a"), IV("a"), IV("a")))
    d1 = c.st("sylib", [ass, df], "( %s -> ( %s i^i LW ) = %s )" % (HS, IV("a"), IV("a")))
    i1 = c.st("ineq1d", [eqa], "( %s -> ( %s i^i LW ) = ( %s i^i LW ) )" % (HS, IV("a"), IV("b")))
    d2 = c.st("eqtr3d", [i1, d1], "( %s -> ( %s i^i LW ) = %s )" % (HS, IV("b"), IV("a")))
    HY = "( %s /\\ y e. %s )" % (HS, IV("a"))
    y1 = c.st("simpr", [], "( %s -> y e. %s )" % (HY, IV("a")))
    as2 = c.st("adantr", [ass], "( %s -> %s C_ LW )" % (HY, IV("a")))
    y2 = c.st("sseldd", [as2, y1], "( %s -> y e. LW )" % HY)
    sat, fk, ps = ext_sat(c, HY, y2, y1, "a", "g")
    p2, X2 = prem_at_y(c, 2, HY, ps, fk, sat)
    bx = c.st("simpld", [p2], "( %s -> %s = %s )" % (HY, IV("x", FY), IV("w", FY)))
    bm = c.st("simprd", [p2], "( %s -> %s e. %s )" % (HY, IV("x", FY), IV("<. 1o , l >.", FY)))
    pt = c.st("adantr", ["pt"], "( %s -> T e. %s )" % (HY, D3))
    v3y = c.st("3jca", [ps, fk, pt], "( %s -> ( s e. %s /\\ ( f KCons y ) e. %s /\\ T e. %s ) )" % (HY, D1, D2, D3))
    kl = c.st("kist", [vexl(c, "l")], "( ( s e. %s /\\ ( f KCons y ) e. %s /\\ T e. %s ) -> %s = %s )" % (D1, D2, D3, IV("<. 1o , l >.", FY), LL))
    kl2 = c.st("syl", [v3y, kl], "( %s -> %s = %s )" % (HY, IV("<. 1o , l >.", FY), LL))
    bm2 = c.st("eleqtrd", [bm, kl2], "( %s -> %s e. %s )" % (HY, IV("x", FY), LL))
    r1 = c.st("ralrimiva", [bm2], "( %s -> A. y e. %s %s e. %s )" % (HS, IV("a"), IV("x", FY), LL))
    PX = "PiL y e. ( %s i^i LW ) %s" % (IV("a"), IV("x", FY))
    PW = "PiL y e. ( %s i^i LW ) %s" % (IV("b"), IV("w", FY))
    PXa = "PiL y e. %s %s" % (IV("a"), IV("x", FY))
    PWa = "PiL y e. %s %s" % (IV("a"), IV("w", FY))
    k1a = c.st("kift", [vexl(c, "a"), vexl(c, "x")], "( %s -> %s = %s )" % (V3, IV("<. 5o , <. a , x >. >."), PX))
    k1 = c.st("syl", ["pv3", k1a], "( %s -> %s = %s )" % (HS, IV("<. 5o , <. a , x >. >."), PX))
    k2a = c.st("kift", [vexl(c, "b"), vexl(c, "w")], "( %s -> %s = %s )" % (V3, IV("<. 5o , <. b , w >. >."), PW))
    k2 = c.st("syl", ["pv3", k2a], "( %s -> %s = %s )" % (HS, IV("<. 5o , <. b , w >. >."), PW))
    ex = c.st("eqidd", [], "( %s -> %s = %s )" % (HS, IV("x", FY), IV("x", FY)))
    ew = c.st("eqidd", [], "( %s -> %s = %s )" % (HS, IV("w", FY), IV("w", FY)))
    e1 = c.st("pileq12d", [d1, ex], "( %s -> %s = %s )" % (HS, PX, PXa))
    e2 = c.st("pileq12d", [d2, ew], "( %s -> %s = %s )" % (HS, PW, PWa))
    e3 = c.st("pileq2dva", [bx], "( %s -> %s = %s )" % (HS, PXa, PWa))
    q1 = c.st("3eqtrd", [k1, e1, e3], "( %s -> %s = %s )" % (HS, IV("<. 5o , <. a , x >. >."), PWa))
    q2 = c.st("eqtrd", [k2, e2], "( %s -> %s = %s )" % (HS, IV("<. 5o , <. b , w >. >."), PWa))
    eq = c.st("eqtr4d", [q1, q2], "( %s -> %s = %s )" % (HS, IV("<. 5o , <. a , x >. >."), IV("<. 5o , <. b , w >. >.")))
    IF = "if ( ( ( KEv ` l ) ` s ) = (/) , (/) , ( ( ( KEv ` u ) ` s ) u. ( ( KEv ` l ) ` s ) ) )"
    mn = c.st("jca", [mw, nw], "( %s -> ( ( ( KEv ` u ) ` s ) e. _om /\\ ( ( KEv ` l ) ` s ) e. _om ) )" % HS)
    lp = c.st("lsortpi", [], "( ( ( ( ( KEv ` u ) ` s ) e. _om /\\ ( ( KEv ` l ) ` s ) e. _om ) /\\ %s e. %s /\\ A. y e. %s %s e. %s ) -> %s e. ( LSort ` %s ) )" % (
        IV("a"), LU, IV("a"), IV("x", FY), LL, PXa, IF))
    lp2 = c.st("syl3anc", [mn, ma, r1, lp], "( %s -> %s e. ( LSort ` %s ) )" % (HS, PXa, IF))
    IM = "<. 3o , <. u , l >. >."
    o = c.st("opex", [], "%s e. _V" % IM)
    ki = kist(c, IM, o)
    kv = c.st("keviv", [vexl(c, "u"), vexl(c, "l")], "( s e. %s -> ( ( KEv ` %s ) ` s ) = %s )" % (D1, IM, IF))
    kv2 = c.st("syl", ["ps", kv], "( %s -> ( ( KEv ` %s ) ` s ) = %s )" % (HS, IM, IF))
    kv3 = c.st("fveq2d", [kv2], "( %s -> ( LSort ` ( ( KEv ` %s ) ` s ) ) = ( LSort ` %s ) )" % (HS, IM, IF))
    ki2 = c.st("eqtrd", [ki, kv3], "( %s -> %s = ( LSort ` %s ) )" % (HS, IV("<. 1o , %s >." % IM), IF))
    mm = c.st("eleqtrrd", [lp2, ki2], "( %s -> %s e. %s )" % (HS, PXa, IV("<. 1o , %s >." % IM)))
    q3 = c.st("eqtrd", [k1, e1], "( %s -> %s = %s )" % (HS, IV("<. 5o , <. a , x >. >."), PXa))
    mem = c.st("eqeltrd", [q3, mm], "( %s -> %s e. %s )" % (HS, IV("<. 5o , <. a , x >. >."), IV("<. 1o , %s >." % IM)))
    return c.st("jca", [eq, mem], "( %s -> %s )" % (HS, ctx["CONC"]))


BODIES.update(pidf=B_pidf)


def main():
    out = []
    for r in RULES:
        if r["name"] not in BODIES:
            continue
        def body(c, ctx, r=r):
            c.ctxHS = ctx["HS"]
            c.ctx = ctx
            return BODIES[r["name"]](c, ctx)
        out.append(core_text(r, body))
    open("k5h.msrc", "w").write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
