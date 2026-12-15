#!/usr/bin/env python3
"""Step 4b (k34, discharging the semantic hypotheses of the environment
step, second part): rebasing reached valuations.  ` RB ( y , N , Q ) ` keeps
the first ` N ` values of ` y ` and puts the base ` Q ` below them.  Adding
a value commutes with rebasing ( krbcons ); rebasing at ` (/) ` gives the
base ( krb0 ); a valuation reached through ` N ` binders from ` R ` , rebased
onto ` Q ` , is reached from ` Q ` (at a second assignment) when the binder
domains take the same values at corresponding valuations ( kxtrb ); then
the iterated lambdas into ` 1o ` over the binders agree ( kcurb ).  Writes
k34b.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import up, KPS, KI, W
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
import k20d as K20D
from karith import Arith
from k30y import pick
del kh.L[:]

RB = lambda V, n, r: "( u e. _om |-> if ( u e. %s , ( %s ` u ) , ( %s ` ( KSb ` <. u , %s >. ) ) ) )" % (n, V, r, n)
RBt = lambda V, n, r, t: "if ( %s e. %s , ( %s ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (t, n, V, t, r, t, n)
KCN = lambda g, x: "( %s KCons %s )" % (g, x)
KRBCONS_H = (("G e. %s" % D2, "X e. LW"), ("M e. _om", "Q e. %s" % D2))
KRBCONS = "%s = %s" % (RB(KCN("G", "X"), "suc M", "Q"), KCN(RB("G", "M", "Q"), "X"))


def rb_fv(p, c, V, n, r, t, tl):
    """( c.H -> ( RB ( V , n , r ) ` t ) = RBt ( V , n , r , t ) )"""
    F = RB(V, n, r)
    vl = p.st("ifex", [p.st("fvex", [], "( %s ` %s ) e. _V" % (V, t)), p.st("fvex", [], "( %s ` ( KSb ` <. %s , %s >. ) ) e. _V" % (r, t, n))], "%s e. _V" % RBt(V, n, r, t))
    return c.st("syl", [tl, K20D.fv_mpt(p, "u", F, lambda u: RBt(V, n, r, u), t, vl)], "( %s ` %s ) = %s" % (F, t, RBt(V, n, r, t)))


def gen_krbcons():
    p = P("krbcons", "Adding a value below a valuation commutes with rebasing it.")
    c = Ctx(p, KRBCONS_H)
    g = c.get
    sG, sX, sM, sQ = g("G e. %s" % D2), g("X e. LW"), g("M e. _om"), g("Q e. %s" % D2)
    GX = KCN("G", "X")
    RG = RB("G", "M", "Q")
    gV, xV = c.st("elexd", [sG], "G e. _V"), c.st("elexd", [sX], "X e. _V")
    rgV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % RG)], "%s e. _V" % RG)
    kc = c.st("syl2anc", [rgV, xV, p.st("kconsval", [], "( ( %s e. _V /\\ X e. _V ) -> %s = ( j e. _om |-> if ( j = (/) , X , ( %s ` U. j ) ) ) )" % (RG, KCN(RG, "X"), RG))],
              "%s = ( j e. _om |-> if ( j = (/) , X , ( %s ` U. j ) ) )" % (KCN(RG, "X"), RG))
    LT = lambda t: RBt(GX, "suc M", "Q", t)
    RT = lambda t: "if ( %s = (/) , X , ( %s ` U. %s ) )" % (t, RG, t)
    ct = Ctx(p, (c.t, "t e. _om"))
    ch = [c.H, ct.H]
    L = lambda lab, st: up(p, lab, st, ch)
    tl = ct.get("t e. _om")
    mO = ct.st("syl", [L(sM, "M e. _om"), p.st("nnord", [], "( M e. _om -> Ord M )")], "Ord M")
    # t = (/)
    c0 = Ctx(p, (ct.t, "t = (/)"))
    t0 = c0.get("t = (/)")
    in0 = up(p, ct.st("syl", [mO, p.st("0elsuc", [], "( Ord M -> (/) e. suc M )")], "(/) e. suc M"), "(/) e. suc M", [ct.H, c0.H])
    ins = c0.st("mpbird", [in0, c0.st("syl", [t0, p.st("eleq1", [], "( t = (/) -> ( t e. suc M <-> (/) e. suc M ) )")], "( t e. suc M <-> (/) e. suc M )")], "t e. suc M")
    l1 = c0.st("syl", [ins, p.st("iftrue", [], "( t e. suc M -> %s = ( %s ` t ) )" % (LT("t"), GX))], "%s = ( %s ` t )" % (LT("t"), GX))
    l2 = c0.st("fveq2d", [t0], "( %s ` t ) = ( %s ` (/) )" % (GX, GX))
    l3 = up(p, c.st("syl2anc", [sG, sX, p.st("kconsv0", [], "( ( G e. %s /\\ X e. LW ) -> ( %s ` (/) ) = X )" % (D2, GX))], "( %s ` (/) ) = X" % GX), "( %s ` (/) ) = X" % GX, [c.H, ct.H, c0.H])
    r1 = c0.st("syl", [t0, p.st("iftrue", [], "( t = (/) -> %s = X )" % RT("t"))], "%s = X" % RT("t"))
    a0 = c0.st("eqtr4d", [c0.st("eqtrd", [c0.st("eqtrd", [l1, l2], "%s = ( %s ` (/) )" % (LT("t"), GX)), l3], "%s = X" % LT("t")), r1], "%s = %s" % (LT("t"), RT("t")))
    # t = suc w
    toks = set(tstr(ct.t).split()) | {"u", "j", "t"}
    WV, ZV = pick(toks, 2)
    cs = Ctx(p, (ct.t, ("%s e. _om" % WV, "t = suc %s" % WV)))
    chs = [c.H, ct.H, cs.H]
    wl = cs.get("%s e. _om" % WV)
    ts = cs.get("t = suc %s" % WV)
    sw = "suc %s" % WV
    wO = cs.st("syl", [wl, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (WV, WV))], "Ord %s" % WV)
    mOs = up(p, mO, "Ord M", [ct.H, cs.H])
    # the value at suc w of both sides
    nz = cs.st("a1i", [p.st("nsuceq0", [], "%s =/= (/)" % sw)], "%s =/= (/)" % sw)
    r0 = cs.st("syl", [cs.st("neneqd", [nz], "-. %s = (/)" % sw), p.st("iffalse", [], "( -. %s = (/) -> %s = ( %s ` U. %s ) )" % (sw, RT(sw), RG, sw))], "%s = ( %s ` U. %s )" % (RT(sw), RG, sw))
    us = cs.st("syl", [wO, p.st("ordunisuc", [], "( Ord %s -> U. %s = %s )" % (WV, sw, WV))], "U. %s = %s" % (sw, WV))
    r1 = cs.st("eqtrd", [r0, cs.st("fveq2d", [us], "( %s ` U. %s ) = ( %s ` %s )" % (RG, sw, RG, WV))], "%s = ( %s ` %s )" % (RT(sw), RG, WV))
    r2 = cs.st("eqtrd", [r1, rb_fv(p, cs, "G", "M", "Q", WV, wl)], "%s = %s" % (RT(sw), RBt("G", "M", "Q", WV)))
    es = cs.st("syl", [mOs, p.st("ordsucelsuc", [], "( Ord M -> ( %s e. M <-> %s e. suc M ) )" % (WV, sw))], "( %s e. M <-> %s e. suc M )" % (WV, sw))
    gs = cs.st("syl3anc", [up(p, sG, "G e. %s" % D2, chs), up(p, sX, "X e. LW", chs), wl, p.st("kconsvs", [], "( ( G e. %s /\\ X e. LW /\\ %s e. _om ) -> ( %s ` %s ) = ( G ` %s ) )" % (D2, WV, GX, sw, WV))],
               "( %s ` %s ) = ( G ` %s )" % (GX, sw, WV))
    # inside M
    ci = Ctx(p, (cs.t, "%s e. M" % WV))
    wi = ci.get("%s e. M" % WV)
    ui = ci.st("mpbid", [wi, up(p, es, "( %s e. M <-> %s e. suc M )" % (WV, sw), [cs.H, ci.H])], "%s e. suc M" % sw)
    li = ci.st("eqtrd", [ci.st("syl", [ui, p.st("iftrue", [], "( %s e. suc M -> %s = ( %s ` %s ) )" % (sw, LT(sw), GX, sw))], "%s = ( %s ` %s )" % (LT(sw), GX, sw)), up(p, gs, "( %s ` %s ) = ( G ` %s )" % (GX, sw, WV), [cs.H, ci.H])],
                    "%s = ( G ` %s )" % (LT(sw), WV))
    ri = ci.st("syl", [wi, p.st("iftrue", [], "( %s e. M -> %s = ( G ` %s ) )" % (WV, RBt("G", "M", "Q", WV), WV))], "%s = ( G ` %s )" % (RBt("G", "M", "Q", WV), WV))
    ai = ci.st("eqtr4d", [li, ri], "%s = %s" % (LT(sw), RBt("G", "M", "Q", WV)))
    # outside M
    co = Ctx(p, (cs.t, "-. %s e. M" % WV))
    cho = chs + [co.H]
    wn = co.get("-. %s e. M" % WV)
    un = co.st("mtbid", [wn, up(p, es, "( %s e. M <-> %s e. suc M )" % (WV, sw), [cs.H, co.H])], "-. %s e. suc M" % sw)
    lo = co.st("syl", [un, p.st("iffalse", [], "( -. %s e. suc M -> %s = ( Q ` ( KSb ` <. %s , suc M >. ) ) )" % (sw, LT(sw), sw))], "%s = ( Q ` ( KSb ` <. %s , suc M >. ) )" % (LT(sw), sw))
    ro = co.st("syl", [wn, p.st("iffalse", [], "( -. %s e. M -> %s = ( Q ` ( KSb ` <. %s , M >. ) ) )" % (WV, RBt("G", "M", "Q", WV), WV))], "%s = ( Q ` ( KSb ` <. %s , M >. ) )" % (RBt("G", "M", "Q", WV), WV))
    ml = up(p, sM, "M e. _om", cho)
    wlo = up(p, wl, "%s e. _om" % WV, [cs.H, co.H])
    mss = co.st("mpbird", [wn, co.st("syl2anc", [up(p, mOs, "Ord M", [cs.H, co.H]), up(p, wO, "Ord %s" % WV, [cs.H, co.H]), p.st("ordtri1", [], "( ( Ord M /\\ Ord %s ) -> ( M C_ %s <-> -. %s e. M ) )" % (WV, WV, WV))],
                                         "( M C_ %s <-> -. %s e. M )" % (WV, WV))], "M C_ %s" % WV)
    ex = co.st("mpbid", [mss, co.st("syl2anc", [ml, wlo, p.st("nnawordex", [], "( ( M e. _om /\\ %s e. _om ) -> ( M C_ %s <-> E. %s e. _om ( M +o %s ) = %s ) )" % (WV, WV, ZV, ZV, WV))],
                                    "( M C_ %s <-> E. %s e. _om ( M +o %s ) = %s )" % (WV, ZV, ZV, WV))], "E. %s e. _om ( M +o %s ) = %s" % (ZV, ZV, WV))
    cz = Ctx(p, (co.t, ("%s e. _om" % ZV, "( M +o %s ) = %s" % (ZV, WV))))
    chz = cho + [cz.H]
    zl, ze = cz.get("%s e. _om" % ZV), cz.get("( M +o %s ) = %s" % (ZV, WV))
    mlz = up(p, sM, "M e. _om", chz)
    k1 = cz.st("syl2anc", [mlz, zl, p.st("ksbadd", [], "( ( M e. _om /\\ %s e. _om ) -> ( KSb ` <. ( M +o %s ) , M >. ) = %s )" % (ZV, ZV, ZV))], "( KSb ` <. ( M +o %s ) , M >. ) = %s" % (ZV, ZV))
    k1b = cz.st("eqtr3d", [cz.st("fveq2d", [cz.st("opeq1d", [ze], "<. ( M +o %s ) , M >. = <. %s , M >." % (ZV, WV))], "( KSb ` <. ( M +o %s ) , M >. ) = ( KSb ` <. %s , M >. )" % (ZV, WV)), k1],
                   "( KSb ` <. %s , M >. ) = %s" % (WV, ZV))
    sml = cz.st("syl", [mlz, p.st("peano2", [], "( M e. _om -> suc M e. _om )")], "suc M e. _om")
    k2 = cz.st("syl2anc", [sml, zl, p.st("ksbadd", [], "( ( suc M e. _om /\\ %s e. _om ) -> ( KSb ` <. ( suc M +o %s ) , suc M >. ) = %s )" % (ZV, ZV, ZV))], "( KSb ` <. ( suc M +o %s ) , suc M >. ) = %s" % (ZV, ZV))
    A_ = Arith(p, cz, {"M": mlz, ZV: zl})
    eA = A_.eq("( suc M +o %s )" % ZV, "suc ( M +o %s )" % ZV)
    eB = cz.st("eqtrd", [eA, cz.st("suceqd", [ze], "suc ( M +o %s ) = %s" % (ZV, sw))], "( suc M +o %s ) = %s" % (ZV, sw))
    k2b = cz.st("eqtr3d", [cz.st("fveq2d", [cz.st("opeq1d", [eB], "<. ( suc M +o %s ) , suc M >. = <. %s , suc M >." % (ZV, sw))], "( KSb ` <. ( suc M +o %s ) , suc M >. ) = ( KSb ` <. %s , suc M >. )" % (ZV, sw)), k2],
                    "( KSb ` <. %s , suc M >. ) = %s" % (sw, ZV))
    kk = cz.st("eqtr4d", [k2b, k1b], "( KSb ` <. %s , suc M >. ) = ( KSb ` <. %s , M >. )" % (sw, WV))
    GOALO = "( Q ` ( KSb ` <. %s , suc M >. ) ) = ( Q ` ( KSb ` <. %s , M >. ) )" % (sw, WV)
    kq = cz.st("fveq2d", [kk], GOALO)
    kq2 = co.st("mpd", [ex, p.st("rexlimdva", [p.st("expr", [kq], "( %s -> ( ( M +o %s ) = %s -> %s ) )" % (tstr((co.t, "%s e. _om" % ZV)), ZV, WV, GOALO))],
                                  "( %s -> ( E. %s e. _om ( M +o %s ) = %s -> %s ) )" % (co.H, ZV, ZV, WV, GOALO))], GOALO)
    ao = co.st("eqtr4d", [co.st("eqtrd", [lo, kq2], "%s = ( Q ` ( KSb ` <. %s , M >. ) )" % (LT(sw), WV)), ro], "%s = %s" % (LT(sw), RBt("G", "M", "Q", WV)))
    asw0 = p.st("pm2.61dan", [ai, ao], "( %s -> %s = %s )" % (cs.H, LT(sw), RBt("G", "M", "Q", WV)))
    asw = cs.st("eqtr4d", [asw0, r2], "%s = %s" % (LT(sw), RT(sw)))
    tr = cs.st("syl", [ts, p.st("!cong", [], "( t = %s -> ( %s = %s <-> %s = %s ) )" % (sw, LT("t"), RT("t"), LT(sw), RT(sw)))], "( %s = %s <-> %s = %s )" % (LT("t"), RT("t"), LT(sw), RT(sw)))
    asuc = cs.st("mpbird", [asw, tr], "%s = %s" % (LT("t"), RT("t")))
    GT = "%s = %s" % (LT("t"), RT("t"))
    ns = ct.st("syl", [tl, p.st("nn0suc", [], "( t e. _om -> ( t = (/) \\/ E. %s e. _om t = suc %s ) )" % (WV, WV))], "( t = (/) \\/ E. %s e. _om t = suc %s )" % (WV, WV))
    bsuc = p.st("rexlimdvaa", [asuc], "( %s -> ( E. %s e. _om t = suc %s -> %s ) )" % (ct.H, WV, WV, GT))
    bt = ct.st("mpjaod", [p.st("ex", [a0], "( %s -> ( t = (/) -> %s ) )" % (ct.H, GT)), bsuc, ns], GT)
    mm = p.st("mpteq2dva", [bt], "( %s -> ( t e. _om |-> %s ) = ( t e. _om |-> %s ) )" % (c.H, LT("t"), RT("t")))
    cl = p.st("cbvmptv", [p.st("!cong", [], "( u = t -> %s = %s )" % (LT("u"), LT("t")))], "%s = ( t e. _om |-> %s )" % (RB(GX, "suc M", "Q"), LT("t")))
    cr = p.st("cbvmptv", [p.st("!cong", [], "( t = j -> %s = %s )" % (RT("t"), RT("j")))], "( t e. _om |-> %s ) = ( j e. _om |-> %s )" % (RT("t"), RT("j")))
    x1 = c.st("eqtrd", [c.st("eqtrd", [c.st("a1i", [cl], "%s = ( t e. _om |-> %s )" % (RB(GX, "suc M", "Q"), LT("t"))), mm], "%s = ( t e. _om |-> %s )" % (RB(GX, "suc M", "Q"), RT("t"))),
                        c.st("a1i", [cr], "( t e. _om |-> %s ) = ( j e. _om |-> %s )" % (RT("t"), RT("j")))], "%s = ( j e. _om |-> %s )" % (RB(GX, "suc M", "Q"), RT("j")))
    c.st("eqtr4d", [x1, kc], KRBCONS)
    p.done()



# ------------------------------------------------------------------ krb0
KRB0 = "%s = Q" % RB("R", "(/)", "Q")


def gen_krb0():
    p = P("krb0", "Rebasing at ` (/) ` gives the new base.")
    c = Ctx(p, "Q e. %s" % D2)
    sQ = c.get("Q e. %s" % D2)
    ct = Ctx(p, (c.t, "t e. _om"))
    tl = ct.get("t e. _om")
    B = lambda t: RBt("R", "(/)", "Q", t)
    f1 = ct.st("a1i", [p.st("ax-mp", [p.st("noel", [], "-. t e. (/)"), p.st("iffalse", [], "( -. t e. (/) -> %s = ( Q ` ( KSb ` <. t , (/) >. ) ) )" % B("t"))], "%s = ( Q ` ( KSb ` <. t , (/) >. ) )" % B("t"))],
               "%s = ( Q ` ( KSb ` <. t , (/) >. ) )" % B("t"))
    z0 = ct.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    k0 = ct.st("syl2anc", [z0, tl, p.st("ksbadd", [], "( ( (/) e. _om /\\ t e. _om ) -> ( KSb ` <. ( (/) +o t ) , (/) >. ) = t )")], "( KSb ` <. ( (/) +o t ) , (/) >. ) = t")
    na = ct.st("syl", [tl, p.st("nna0r", [], "( t e. _om -> ( (/) +o t ) = t )")], "( (/) +o t ) = t")
    k1 = ct.st("eqtr3d", [ct.st("fveq2d", [ct.st("opeq1d", [na], "<. ( (/) +o t ) , (/) >. = <. t , (/) >.")], "( KSb ` <. ( (/) +o t ) , (/) >. ) = ( KSb ` <. t , (/) >. )"), k0], "( KSb ` <. t , (/) >. ) = t")
    b = ct.st("eqtrd", [f1, ct.st("fveq2d", [k1], "( Q ` ( KSb ` <. t , (/) >. ) ) = ( Q ` t )")], "%s = ( Q ` t )" % B("t"))
    mm = p.st("mpteq2dva", [b], "( %s -> ( t e. _om |-> %s ) = ( t e. _om |-> ( Q ` t ) ) )" % (c.H, B("t")))
    cl = p.st("cbvmptv", [p.st("!cong", [], "( u = t -> %s = %s )" % (B("u"), B("t")))], "%s = ( t e. _om |-> %s )" % (RB("R", "(/)", "Q"), B("t")))
    fn = c.st("syl", [c.st("syl", [sQ, p.st("elmapi", [], "( Q e. %s -> Q : _om --> LW )" % D2)], "Q : _om --> LW"), p.st("ffn", [], "( Q : _om --> LW -> Q Fn _om )")], "Q Fn _om")
    qe = c.st("sylib", [fn, p.st("dffn5", [], "( Q Fn _om <-> Q = ( t e. _om |-> ( Q ` t ) ) )")], "Q = ( t e. _om |-> ( Q ` t ) )")
    c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cl], "%s = ( t e. _om |-> %s )" % (RB("R", "(/)", "Q"), B("t"))), mm], "%s = ( t e. _om |-> ( Q ` t ) )" % RB("R", "(/)", "Q")), qe], KRB0)
    p.done()


# ------------------------------------------------------------------ kxtrb
from k16a import DM
from k24a import KXT
DMI = lambda E, o, q, t: KI(DM(E, o), W("S", q, t))
AGB = "A. o e. N A. q e. %s %s = %s" % (KXT("E", "o", "S", "R", "T"), DMI("E", "o", "q", "T"), DMI("E", "o", RB("q", "o", "Q"), "V"))
KXTRB_H = (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("Q e. %s" % D2, "V e. %s" % D3), (("E e. KEx", "N e. _om", KPS("E", "N")), AGB))
KXTRB_C = lambda m, y="y": "A. %s e. %s %s e. %s" % (y, KXT("E", m, "S", "R", "T"), RB(y, m, "Q"), KXT("E", m, "S", "Q", "V"))
KXTRB = KXTRB_C("N")


def snoc_set(E, m, r, t):
    return "U_ g e. %s U_ y e. ( %s i^i LW ) { ( g KCons y ) }" % (KXT(E, m, "S", r, t), DMI(E, m, "g", t))


def gen_kxtrb():
    from k24n import xtsh2
    p = P("kxtrb", "A valuation reached through ` N ` binders from ` R ` , rebased onto ` Q ` , is reached from ` Q ` at the assignment ` V ` when the binder domains take the same values at the corresponding valuations.")
    TA_t = KXTRB_H
    TA = tstr(TA_t)
    toks = set(TA.split()) | set(KXTRB.split()) | {"g", "y", "u", "t", "j", "a", "b", "q", "v", "o", "k", "e", "r", "z", "x", "w"}
    MV, NV, YV, GV, XV = pick(toks, 5)
    BOD = lambda m: "( %s C_ N -> %s )" % (m, KXTRB_C(m))
    PH = lambda m: "( %s -> %s )" % (TA, BOD(m))
    f = [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (MV, v, PH(MV), PH(v))) for v in ("(/)", NV, "suc %s" % NV, "N")]
    # base
    c0 = Ctx(p, TA_t)
    g0 = c0.get
    sS, sR, sT, sQ, sV, sE = g0("S e. %s" % D1), g0("R e. %s" % D2), g0("T e. %s" % D3), g0("Q e. %s" % D2), g0("V e. %s" % D3), g0("E e. KEx")
    x0 = lambda r, rl, t, tl: c0.st("syl2anc", [c0.st("3jca", [sS, rl, tl], "( S e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, r, D2, t, D3)), sE,
                                                p.st("kxt0r", [], "( ( ( S e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ E e. KEx ) -> %s = { %s } )" % (D1, r, D2, t, D3, KXT("E", "(/)", "S", r, t), r))],
                                    "%s = { %s }" % (KXT("E", "(/)", "S", r, t), r))
    xR, xQ = x0("R", sR, "T", sT), x0("Q", sQ, "V", sV)
    qq = c0.st("syl", [sQ, p.st("krb0", [], "( Q e. %s -> %s = Q )" % (D2, RB("R", "(/)", "Q")))], "%s = Q" % RB("R", "(/)", "Q"))

    def pb(c2):
        ch = [c0.H, c2.H]
        yl = c2.st("eleqtrd", [c2.get("%s e. %s" % (YV, KXT("E", "(/)", "S", "R", "T"))), up(p, xR, "%s = { R }" % KXT("E", "(/)", "S", "R", "T"), ch)], "%s e. { R }" % YV)
        ye = c2.st("syl", [yl, p.st("elsni", [], "( %s e. { R } -> %s = R )" % (YV, YV))], "%s = R" % YV)
        e1 = c2.st("syl", [ye, p.st("!cong", [], "( %s = R -> %s = %s )" % (YV, RB(YV, "(/)", "Q"), RB("R", "(/)", "Q")))], "%s = %s" % (RB(YV, "(/)", "Q"), RB("R", "(/)", "Q")))
        e2 = c2.st("eqtrd", [e1, up(p, qq, "%s = Q" % RB("R", "(/)", "Q"), ch)], "%s = Q" % RB(YV, "(/)", "Q"))
        qs = c2.st("a1i", [p.st("snidg", [], "( Q e. %s -> Q e. { Q } )" % D2)], "( Q e. %s -> Q e. { Q } )" % D2)
        qs2 = c2.st("mpd", [up(p, sQ, "Q e. %s" % D2, ch), qs], "Q e. { Q }")
        q3 = c2.st("eleqtrrd", [qs2, up(p, xQ, "%s = { Q }" % KXT("E", "(/)", "S", "Q", "V"), ch)], "Q e. %s" % KXT("E", "(/)", "S", "Q", "V"))
        return c2.st("eqeltrd", [e2, q3], "%s e. %s" % (RB(YV, "(/)", "Q"), KXT("E", "(/)", "S", "Q", "V")))
    b0 = ral_intro(p, c0, "y", YV, KXT("E", "(/)", "S", "R", "T"), lambda y: "%s e. %s" % (RB(y, "(/)", "Q"), KXT("E", "(/)", "S", "Q", "V")), pb)
    base = c0.st("a1d", [b0], BOD("(/)"))
    # step
    sn = "suc %s" % NV
    c = Ctx(p, ((("%s e. _om" % NV, PH(NV)), TA_t), "%s C_ N" % sn))
    g = c.get
    sS, sR, sT, sQ, sV, sE, sN = g("S e. %s" % D1), g("R e. %s" % D2), g("T e. %s" % D3), g("Q e. %s" % D2), g("V e. %s" % D3), g("E e. KEx"), g("N e. _om")
    nl = g("%s e. _om" % NV)
    ssn = c.st("sstrd", [c.st("a1i", [p.st("sssucid", [], "%s C_ %s" % (NV, sn))], "%s C_ %s" % (NV, sn)), g("%s C_ N" % sn)], "%s C_ N" % NV)
    ih0 = c.st("mpd", [c.get(TA), g(PH(NV))], BOD(NV))
    ih = c.st("mpd", [ssn, ih0], KXTRB_C(NV))
    nN = c.st("syl", [g("%s C_ N" % sn), p.st("ax-mp", [p.st("vex", [], "%s e. _V" % NV), p.st("sucssel", [], "( %s e. _V -> ( %s C_ N -> %s e. N ) )" % (NV, sn, NV))], "( %s C_ N -> %s e. N )" % (sn, NV))], "%s e. N" % NV)
    kps = c.st("mpd", [g(KPS("E", "N")), c.st("syl", [g("%s C_ N" % sn), p.st("ssralv", [], "( %s C_ N -> ( %s -> %s ) )" % (sn, KPS("E", "N"), KPS("E", sn)))], "( %s -> %s )" % (KPS("E", "N"), KPS("E", sn)))], KPS("E", sn))
    kpsn = c.st("mpd", [g(KPS("E", "N")), c.st("syl", [ssn, p.st("ssralv", [], "( %s C_ N -> ( %s -> %s ) )" % (NV, KPS("E", "N"), KPS("E", NV)))], "( %s -> %s )" % (KPS("E", "N"), KPS("E", NV)))], KPS("E", NV))
    snoc = lambda r, rl, t, tl: c.st("syl2anc", [c.st("3jca", [sS, rl, tl], "( S e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, r, D2, t, D3)), c.st("3jca", [sE, nl, kps], "( E e. KEx /\\ %s e. _om /\\ %s )" % (NV, KPS("E", sn))),
                                                 p.st("kxtsnoc", [], "( ( ( S e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( E e. KEx /\\ %s e. _om /\\ %s ) ) -> %s = %s )" % (D1, r, D2, t, D3, NV, KPS("E", sn), KXT("E", sn, "S", r, t), snoc_set("E", NV, r, t)))],
                                     "%s = %s" % (KXT("E", sn, "S", r, t), snoc_set("E", NV, r, t)))
    sR_, sQ_ = snoc("R", sR, "T", sT), snoc("Q", sQ, "V", sV)
    GOAL = lambda y: "%s e. %s" % (RB(y, sn, "Q"), KXT("E", sn, "S", "Q", "V"))

    def ps(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        yin = c2.st("eleqtrd", [c2.get("%s e. %s" % (YV, KXT("E", sn, "S", "R", "T"))), L2(sR_, "%s = %s" % (KXT("E", sn, "S", "R", "T"), snoc_set("E", NV, "R", "T")))], "%s e. %s" % (YV, snoc_set("E", NV, "R", "T")))
        IN2 = lambda gg: "U_ y e. ( %s i^i LW ) { ( %s KCons y ) }" % (DMI("E", NV, gg, "T"), gg)
        e1 = c2.st("sylib", [yin, p.st("eliun", [], "( %s e. %s <-> E. g e. %s %s e. %s )" % (YV, snoc_set("E", NV, "R", "T"), KXT("E", NV, "S", "R", "T"), YV, IN2("g")))],
                   "E. g e. %s %s e. %s" % (KXT("E", NV, "S", "R", "T"), YV, IN2("g")))
        e1b = c2.st("sylib", [e1, p.st("cbvrexvw", [p.st("!cong", [], "( g = %s -> ( %s e. %s <-> %s e. %s ) )" % (GV, YV, IN2("g"), YV, IN2(GV)))],
                                                    "( E. g e. %s %s e. %s <-> E. %s e. %s %s e. %s )" % (KXT("E", NV, "S", "R", "T"), YV, IN2("g"), GV, KXT("E", NV, "S", "R", "T"), YV, IN2(GV)))],
                    "E. %s e. %s %s e. %s" % (GV, KXT("E", NV, "S", "R", "T"), YV, IN2(GV)))
        c3 = Ctx(p, (c2.t, ("%s e. %s" % (GV, KXT("E", NV, "S", "R", "T")), "%s e. %s" % (YV, IN2(GV)))))
        ch3 = ch2 + [c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        gX, yI = c3.get("%s e. %s" % (GV, KXT("E", NV, "S", "R", "T"))), c3.get("%s e. %s" % (YV, IN2(GV)))
        DGS = "( %s i^i LW )" % DMI("E", NV, GV, "T")
        e2 = c3.st("sylib", [yI, p.st("eliun", [], "( %s e. %s <-> E. y e. %s %s e. { ( %s KCons y ) } )" % (YV, IN2(GV), DGS, YV, GV))], "E. y e. %s %s e. { ( %s KCons y ) }" % (DGS, YV, GV))
        e2b = c3.st("sylib", [e2, p.st("cbvrexvw", [p.st("!cong", [], "( y = %s -> ( %s e. { ( %s KCons y ) } <-> %s e. { ( %s KCons %s ) } ) )" % (XV, YV, GV, YV, GV, XV))],
                                                    "( E. y e. %s %s e. { ( %s KCons y ) } <-> E. %s e. %s %s e. { ( %s KCons %s ) } )" % (DGS, YV, GV, XV, DGS, YV, GV, XV))],
                    "E. %s e. %s %s e. { ( %s KCons %s ) }" % (XV, DGS, YV, GV, XV))
        c4 = Ctx(p, (c3.t, ("%s e. %s" % (XV, DGS), "%s e. { ( %s KCons %s ) }" % (YV, GV, XV))))
        ch4 = ch3 + [c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        xD, ys = c4.get("%s e. %s" % (XV, DGS)), c4.get("%s e. { ( %s KCons %s ) }" % (YV, GV, XV))
        ye = c4.st("syl", [ys, p.st("elsni", [], "( %s e. { ( %s KCons %s ) } -> %s = ( %s KCons %s ) )" % (YV, GV, XV, YV, GV, XV))], "%s = ( %s KCons %s )" % (YV, GV, XV))
        xI = c4.st("elin1d", [xD], "%s e. %s" % (XV, DMI("E", NV, GV, "T")))
        xL = c4.st("elin2d", [xD], "%s e. LW" % XV)
        gsh = xtsh2(p, c4, "E", L4(sE, "E e. KEx"), "R", L4(sR, "R e. %s" % D2), NV, L4(nl, "%s e. _om" % NV), L4(kpsn, KPS("E", NV)), "T", L4(sT, "T e. %s" % D3), GV, up(p, gX, "%s e. %s" % (GV, KXT("E", NV, "S", "R", "T")), [c3.H, c4.H]))
        gD = c4.st("simpld", [gsh], "%s e. %s" % (GV, D2))
        RBG = RB(GV, NV, "Q")
        rc = kasm.apply(p, c4, "krbcons", tinst(KRBCONS_H, {"G": GV, "X": XV, "M": NV}), tsub(KRBCONS, {"G": GV, "X": XV, "M": NV}),
                        {"%s e. %s" % (GV, D2): gD, "%s e. LW" % XV: xL, "%s e. _om" % NV: L4(nl, "%s e. _om" % NV), "Q e. %s" % D2: L4(sQ, "Q e. %s" % D2)})
        r1 = c4.st("syl", [ye, p.st("!cong", [], "( %s = ( %s KCons %s ) -> %s = %s )" % (YV, GV, XV, RB(YV, sn, "Q"), RB("( %s KCons %s )" % (GV, XV), sn, "Q")))], "%s = %s" % (RB(YV, sn, "Q"), RB("( %s KCons %s )" % (GV, XV), sn, "Q")))
        r2 = c4.st("eqtrd", [r1, rc], "%s = ( %s KCons %s )" % (RB(YV, sn, "Q"), RBG, XV))
        # the rebased parts
        gQ = rsp_at(p, c4, "y", GV, KXT("E", NV, "S", "R", "T"), lambda y: "%s e. %s" % (RB(y, NV, "Q"), KXT("E", NV, "S", "Q", "V")), L4(ih, KXTRB_C(NV)), up(p, gX, "%s e. %s" % (GV, KXT("E", NV, "S", "R", "T")), [c3.H, c4.H]))
        ag1 = rsp_at(p, c4, "o", NV, "N", lambda o: "A. q e. %s %s = %s" % (KXT("E", o, "S", "R", "T"), DMI("E", o, "q", "T"), DMI("E", o, RB("q", o, "Q"), "V")), L4(g(AGB), AGB), L4(nN, "%s e. N" % NV))
        ag2 = rsp_at(p, c4, "q", GV, KXT("E", NV, "S", "R", "T"), lambda q: "%s = %s" % (DMI("E", NV, q, "T"), DMI("E", NV, RB(q, NV, "Q"), "V")), ag1, up(p, gX, "%s e. %s" % (GV, KXT("E", NV, "S", "R", "T")), [c3.H, c4.H]))
        xI2 = c4.st("eleqtrd", [xI, ag2], "%s e. %s" % (XV, DMI("E", NV, RBG, "V")))
        DQS = "( %s i^i LW )" % DMI("E", NV, RBG, "V")
        xD2 = c4.st("elind", [xI2, xL], "%s e. %s" % (XV, DQS))
        sng = c4.st("a1i", [p.st("snid", [p.st("ovex", [], "( %s KCons %s ) e. _V" % (RBG, XV))], "( %s KCons %s ) e. { ( %s KCons %s ) }" % (RBG, XV, RBG, XV))], "( %s KCons %s ) e. { ( %s KCons %s ) }" % (RBG, XV, RBG, XV))
        IN2Q = lambda gg: "U_ y e. ( %s i^i LW ) { ( %s KCons y ) }" % (DMI("E", NV, gg, "V"), gg)
        m1 = c4.st("syl2anc", [xD2, sng, p.st("rspcev", [p.st("!cong", [], "( y = %s -> ( ( %s KCons %s ) e. { ( %s KCons y ) } <-> ( %s KCons %s ) e. { ( %s KCons %s ) } ) )" % (XV, RBG, XV, RBG, RBG, XV, RBG, XV))],
                                                            "( ( %s e. %s /\\ ( %s KCons %s ) e. { ( %s KCons %s ) } ) -> E. y e. %s ( %s KCons %s ) e. { ( %s KCons y ) } )" % (XV, DQS, RBG, XV, RBG, XV, DQS, RBG, XV, RBG))],
                    "E. y e. %s ( %s KCons %s ) e. { ( %s KCons y ) }" % (DQS, RBG, XV, RBG))
        m2 = c4.st("mpbird", [m1, c4.st("a1i", [p.st("eliun", [], "( ( %s KCons %s ) e. %s <-> E. y e. %s ( %s KCons %s ) e. { ( %s KCons y ) } )" % (RBG, XV, IN2Q(RBG), DQS, RBG, XV, RBG))],
                                        "( ( %s KCons %s ) e. %s <-> E. y e. %s ( %s KCons %s ) e. { ( %s KCons y ) } )" % (RBG, XV, IN2Q(RBG), DQS, RBG, XV, RBG))], "( %s KCons %s ) e. %s" % (RBG, XV, IN2Q(RBG)))
        m3 = c4.st("syl2anc", [gQ, m2, p.st("rspcev", [p.st("!cong", [], "( g = %s -> ( ( %s KCons %s ) e. %s <-> ( %s KCons %s ) e. %s ) )" % (RBG, RBG, XV, IN2Q("g"), RBG, XV, IN2Q(RBG)))],
                                                       "( ( %s e. %s /\\ ( %s KCons %s ) e. %s ) -> E. g e. %s ( %s KCons %s ) e. %s )" % (RBG, KXT("E", NV, "S", "Q", "V"), RBG, XV, IN2Q(RBG), KXT("E", NV, "S", "Q", "V"), RBG, XV, IN2Q("g")))],
                    "E. g e. %s ( %s KCons %s ) e. %s" % (KXT("E", NV, "S", "Q", "V"), RBG, XV, IN2Q("g")))
        m4 = c4.st("mpbird", [m3, c4.st("a1i", [p.st("eliun", [], "( ( %s KCons %s ) e. %s <-> E. g e. %s ( %s KCons %s ) e. %s )" % (RBG, XV, snoc_set("E", NV, "Q", "V"), KXT("E", NV, "S", "Q", "V"), RBG, XV, IN2Q("g")))],
                                        "( ( %s KCons %s ) e. %s <-> E. g e. %s ( %s KCons %s ) e. %s )" % (RBG, XV, snoc_set("E", NV, "Q", "V"), KXT("E", NV, "S", "Q", "V"), RBG, XV, IN2Q("g")))],
                    "( %s KCons %s ) e. %s" % (RBG, XV, snoc_set("E", NV, "Q", "V")))
        m5 = c4.st("eleqtrrd", [m4, L4(sQ_, "%s = %s" % (KXT("E", sn, "S", "Q", "V"), snoc_set("E", NV, "Q", "V")))], "( %s KCons %s ) e. %s" % (RBG, XV, KXT("E", sn, "S", "Q", "V")))
        g4 = c4.st("eqeltrd", [r2, m5], GOAL(YV))
        g3 = c3.st("mpd", [e2b, p.st("rexlimdva", [p.st("expr", [g4], "( %s -> ( %s e. { ( %s KCons %s ) } -> %s ) )" % (tstr((c3.t, "%s e. %s" % (XV, DGS))), YV, GV, XV, GOAL(YV)))],
                                                 "( %s -> ( E. %s e. %s %s e. { ( %s KCons %s ) } -> %s ) )" % (c3.H, XV, DGS, YV, GV, XV, GOAL(YV)))], GOAL(YV))
        return c2.st("mpd", [e1b, p.st("rexlimdva", [p.st("expr", [g3], "( %s -> ( %s e. %s -> %s ) )" % (tstr((c2.t, "%s e. %s" % (GV, KXT("E", NV, "S", "R", "T")))), YV, IN2(GV), GOAL(YV)))],
                                                    "( %s -> ( E. %s e. %s %s e. %s -> %s ) )" % (c2.H, GV, KXT("E", NV, "S", "R", "T"), YV, IN2(GV), GOAL(YV)))], GOAL(YV))
    fin0 = ral_intro(p, c, "y", YV, KXT("E", sn, "S", "R", "T"), GOAL, ps)
    H0 = "( ( %s e. _om /\\ %s ) /\\ %s )" % (NV, PH(NV), TA)
    s1 = p.st("ex", [fin0], "( %s -> %s )" % (H0, BOD(sn)))
    s2 = p.st("ex", [s1], "( ( %s e. _om /\\ %s ) -> %s )" % (NV, PH(NV), PH(sn)))
    s3 = p.st("ex", [s2], "( %s e. _om -> ( %s -> %s ) )" % (NV, PH(NV), PH(sn)))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PH("N"))
    cF = Ctx(p, KXTRB_H)
    a = cF.st("syl", [cF.get("N e. _om"), fin], PH("N"))
    b = cF.st("mpd", [cF.get(TA), a], BOD("N"))
    cF.st("mpi", [b, p.st("ssid", [], "N C_ N")], KXTRB)
    p.done()



# ------------------------------------------------------------------ kcurb
from k24a import KCU, ONE
from k24b import one_fd, FD
SWP = {"R": "Q", "Q": "R", "T": "V", "V": "T"}
AGB2 = tsub(AGB, SWP)
KCURB_H = (KXTRB_H[0], KXTRB_H[1], (KXTRB_H[2][0], (AGB, AGB2)))
KCURB = "%s = %s" % (KCU("E", "N", ONE, "S", "R", "T"), KCU("E", "N", ONE, "S", "Q", "V"))


def gen_kcurb():
    p = P("kcurb", "The iterated lambdas into ` 1o ` over the first ` N ` binders from two bases agree when the binder domains take the same values at the corresponding valuations, both ways.")
    c = Ctx(p, KCURB_H)
    g = c.get
    toks = set(c.H.split()) | set(KCURB.split()) | {"g", "y", "u", "t", "j", "a", "b", "q", "v", "o", "k", "e", "r", "z", "x", "w", "h"}
    ZV, QV, KV = pick(toks, 3)
    sS, sN, sE, kps = g("S e. %s" % D1), g("N e. _om"), g("E e. KEx"), g(KPS("E", "N"))
    oneF = one_fd(p, c)
    one1 = lambda cx, q, ql: cx.st("syl", [ql, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> 1o = 1o )" % q), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                                           "( %s e. %s -> ( %s ` %s ) = 1o )" % (q, D2, ONE, q))], "( %s ` %s ) = 1o" % (ONE, q))
    ctq = Ctx(p, (c.t, "%s e. %s" % (QV, D2)))
    oss = ral_intro(p, c, "q", QV, D2, lambda q: "( %s ` %s ) C_ 1o" % (ONE, q),
                    lambda c2: c2.st("eqsstrd", [one1(c2, QV, c2.get("%s e. %s" % (QV, D2))), c2.st("a1i", [p.st("ssid", [], "1o C_ 1o")], "1o C_ 1o")], "( %s ` %s ) C_ 1o" % (ONE, QV)))
    xr1 = kasm.apply(p, c, "kxtrb", KXTRB_H, KXTRB, {})
    xr2 = kasm.apply(p, c, "kxtrb", tinst(KXTRB_H, SWP), tsub(KXTRB, SWP), {AGB2: g(AGB2)})

    def inc(rA, tA, rB, tB, xr):
        rAl, tAl = g("%s e. %s" % (rA, D2)), g("%s e. %s" % (tA, D3))
        tBl = g("%s e. %s" % (tB, D3))
        CA, CB = KCU("E", "N", ONE, "S", rA, tA), KCU("E", "N", ONE, "S", rB, tB)
        XA, XB = KXT("E", "N", "S", rA, tA), KXT("E", "N", "S", rB, tB)
        INV = lambda e, r: "( %s -> A. z e. %s E. q e. %s ( z = ( q KTu N ) /\\ (/) e. ( %s ` q ) ) )" % (KPS(e, "N"), KCU(e, "N", ONE, "S", r, tA), KXT(e, "N", "S", r, tA), ONE)
        ki = p.st("kcuinv", [], "( N e. _om -> ( ( ( S e. %s /\\ %s e. %s ) /\\ ( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o ) ) -> A. e e. KEx A. r e. %s %s ) )" % (D1, tA, D3, ONE, FD, D2, ONE, D2, INV("e", "r")))
        ki1 = c.st("sylc", [sN, c.st("jca", [c.st("jca", [sS, tAl], "( S e. %s /\\ %s e. %s )" % (D1, tA, D3)), c.st("jca", [oneF, oss], "( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o )" % (ONE, FD, D2, ONE))],
                                            "( ( S e. %s /\\ %s e. %s ) /\\ ( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o ) )" % (D1, tA, D3, ONE, FD, D2, ONE)), ki], "A. e e. KEx A. r e. %s %s" % (D2, INV("e", "r")))
        r2 = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (INV("e", "r"), INV("E", "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (rA, INV("E", "r"), INV("E", rA)))],
                  "( ( E e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (rA, D2, D2, INV("e", "r"), INV("E", rA)))
        ki2 = c.st("mpd", [kps, c.st("sylc", [c.st("jca", [sE, rAl], "( E e. KEx /\\ %s e. %s )" % (rA, D2)), ki1, r2], INV("E", rA))],
                   "A. z e. %s E. q e. %s ( z = ( q KTu N ) /\\ (/) e. ( %s ` q ) )" % (CA, XA, ONE))
        TU = lambda e, r: "( %s -> A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu N ) e. %s ) )" % (KPS(e, "N"), KXT(e, "N", "S", r, tB), ONE, KCU(e, "N", ONE, "S", r, tB))
        kt = p.st("kcutu", [], "( N e. _om -> ( ( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (D1, tB, D3, ONE, FD, D2, TU("e", "r")))
        kt1 = c.st("sylc", [sN, c.st("jca", [c.st("jca", [sS, tBl], "( S e. %s /\\ %s e. %s )" % (D1, tB, D3)), oneF], "( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s )" % (D1, tB, D3, ONE, FD)), kt],
                   "A. e e. KEx A. r e. %s %s" % (D2, TU("e", "r")))
        rBl = g("%s e. %s" % (rB, D2))
        r3 = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (TU("e", "r"), TU("E", "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (rB, TU("E", "r"), TU("E", rB)))],
                  "( ( E e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (rB, D2, D2, TU("e", "r"), TU("E", rB)))
        kt2 = c.st("mpd", [kps, c.st("sylc", [c.st("jca", [sE, rBl], "( E e. KEx /\\ %s e. %s )" % (rB, D2)), kt1, r3], TU("E", rB))],
                   "A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu N ) e. %s )" % (XB, ONE, CB))

        def pz(c2):
            ch2 = [c.H, c2.H]
            L2 = lambda lab, st: up(p, lab, st, ch2)
            zl = c2.get("%s e. %s" % (ZV, CA))
            ex = rsp_at(p, c2, "z", ZV, CA, lambda z: "E. q e. %s ( %s = ( q KTu N ) /\\ (/) e. ( %s ` q ) )" % (XA, z, ONE), L2(ki2, "A. z e. %s E. q e. %s ( z = ( q KTu N ) /\\ (/) e. ( %s ` q ) )" % (CA, XA, ONE)), zl)
            exb = c2.st("sylib", [ex, p.st("cbvrexvw", [p.st("!cong", [], "( q = %s -> ( ( %s = ( q KTu N ) /\\ (/) e. ( %s ` q ) ) <-> ( %s = ( %s KTu N ) /\\ (/) e. ( %s ` %s ) ) ) )" % (QV, ZV, ONE, ZV, QV, ONE, QV))],
                                                      "( E. q e. %s ( %s = ( q KTu N ) /\\ (/) e. ( %s ` q ) ) <-> E. %s e. %s ( %s = ( %s KTu N ) /\\ (/) e. ( %s ` %s ) ) )" % (XA, ZV, ONE, QV, XA, ZV, QV, ONE, QV))],
                        "E. %s e. %s ( %s = ( %s KTu N ) /\\ (/) e. ( %s ` %s ) )" % (QV, XA, ZV, QV, ONE, QV))
            c3 = Ctx(p, (c2.t, ("%s e. %s" % (QV, XA), ("%s = ( %s KTu N )" % (ZV, QV), "(/) e. ( %s ` %s )" % (ONE, QV)))))
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, st: up(p, lab, st, ch3)
            qX = c3.get("%s e. %s" % (QV, XA))
            RBQ = RB(QV, "N", rB)
            rX = rsp_at(p, c3, "y", QV, XA, lambda y: "%s e. %s" % (RB(y, "N", rB), XB), L3(xr, "A. y e. %s %s e. %s" % (XA, RB("y", "N", rB), XB)), qX)
            from k24n import xtsh2
            rsh = xtsh2(p, c3, "E", L3(sE, "E e. KEx"), rB, L3(rBl, "%s e. %s" % (rB, D2)), "N", L3(sN, "N e. _om"), L3(kps, KPS("E", "N")), tB, L3(tBl, "%s e. %s" % (tB, D3)), RBQ, rX)
            rD = c3.st("simpld", [rsh], "%s e. %s" % (RBQ, D2))
            o1 = one1(c3, RBQ, rD)
            e0 = c3.st("eleqtrrd", [c3.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), o1], "(/) e. ( %s ` %s )" % (ONE, RBQ))
            tu = rsp_at(p, c3, "q", RBQ, XB, lambda q: "( (/) e. ( %s ` %s ) -> ( %s KTu N ) e. %s )" % (ONE, q, q, CB), L3(kt2, "A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu N ) e. %s )" % (XB, ONE, CB)), rX)
            tu2 = c3.st("mpd", [e0, tu], "( %s KTu N ) e. %s" % (RBQ, CB))
            # the tuples agree

            def pk(c4):
                kN = c4.get("%s e. N" % KV)
                ko = c4.st("syl2anc", [kN, up(p, sN, "N e. _om", ch3 + [c4.H]), p.st("elnn", [], "( ( %s e. N /\\ N e. _om ) -> %s e. _om )" % (KV, KV))], "%s e. _om" % KV)
                fv = rb_fv(p, c4, QV, "N", rB, KV, ko)
                it = c4.st("syl", [kN, p.st("iftrue", [], "( %s e. N -> %s = ( %s ` %s ) )" % (KV, RBt(QV, "N", rB, KV), QV, KV))], "%s = ( %s ` %s )" % (RBt(QV, "N", rB, KV), QV, KV))
                return c4.st("eqtrd", [fv, it], "( %s ` %s ) = ( %s ` %s )" % (RBQ, KV, QV, KV))
            ag = ral_intro(p, c3, "k", KV, "N", lambda k: "( %s ` %s ) = ( %s ` %s )" % (RBQ, k, QV, k), pk)
            te = c3.st("syl2anc", [c3.st("jca", [c3.st("jca", [c3.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % RBQ)], "%s e. _V" % RBQ), c3.st("a1i", [p.st("vex", [], "%s e. _V" % QV)], "%s e. _V" % QV)],
                                                          "( %s e. _V /\\ %s e. _V )" % (RBQ, QV)), L3(sN, "N e. _om")], "( ( %s e. _V /\\ %s e. _V ) /\\ N e. _om )" % (RBQ, QV)), ag,
                                   p.st("ktueq", [], "( ( ( ( %s e. _V /\\ %s e. _V ) /\\ N e. _om ) /\\ A. k e. N ( %s ` k ) = ( %s ` k ) ) -> ( %s KTu N ) = ( %s KTu N ) )" % (RBQ, QV, RBQ, QV, RBQ, QV))],
                       "( %s KTu N ) = ( %s KTu N )" % (RBQ, QV))
            zq = c3.st("eqtr4d", [c3.get("%s = ( %s KTu N )" % (ZV, QV)), te], "%s = ( %s KTu N )" % (ZV, RBQ))
            g3 = c3.st("eqeltrd", [zq, tu2], "%s e. %s" % (ZV, CB))
            BODQ = "( %s = ( %s KTu N ) /\\ (/) e. ( %s ` %s ) )" % (ZV, QV, ONE, QV)
            return c2.st("mpd", [exb, p.st("rexlimdva", [p.st("expr", [g3], "( %s -> ( %s -> %s e. %s ) )" % (tstr((c2.t, "%s e. %s" % (QV, XA))), BODQ, ZV, CB))],
                                                        "( %s -> ( E. %s e. %s %s -> %s e. %s ) )" % (c2.H, QV, XA, BODQ, ZV, CB))], "%s e. %s" % (ZV, CB))
        al = ral_intro(p, c, "z", ZV, CA, lambda z: "%s e. %s" % (z, CB), pz)
        return c.st("sylibr", [al, p.st("dfss3", [], "( %s C_ %s <-> A. z e. %s z e. %s )" % (CA, CB, CA, CB))], "%s C_ %s" % (CA, CB))
    i1 = inc("R", "T", "Q", "V", xr1)
    i2 = inc("Q", "V", "R", "T", xr2)
    c.st("eqssd", [i1, i2], KCURB)
    p.done()


if __name__ == "__main__":
    gen_krbcons()
    gen_krb0()
    gen_kxtrb()
    gen_kcurb()
    open("k34b.msrc", "w").write("\n".join(kh.L) + "\n")
