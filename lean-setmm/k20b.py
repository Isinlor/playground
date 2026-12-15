#!/usr/bin/env python3
"""Step 4a (k20, second part): model surgery for several names at once.  A
model of a scoped environment stays a model under any assignment agreeing
with it on the declared names ( kmodagr ); adding a set of constant entries
or of definitional equalities that hold in the model keeps a model
( kmodx1 , kmodx2 ).  Writes k20b.msrc."""
import kh
from kh import P, D1, D2, D3, IV, VS, rsp_chain
from kind import Ctx, tstr
from k13b import trep, rw, up
from k13c import ral_intro, rsp_at
from k6b import NM as NME, INV1, INV2, INV, MK1, MK2, MK2body, MODT
del kh.L[:]

AGD = "A. o e. dom ( 1st ` E ) ( T ` o ) = ( U ` o )"
ENT = "<. n , <. j , y >. >."
ENT2 = "<. j , <. v , <. d , y >. >. >."
NJY = "( n e. _om /\\ j e. _om /\\ y e. KEx )"
JVDY = "( j e. _om /\\ ( v e. KEx /\\ d e. KEx /\\ y e. KEx ) )"
SF = "( s e. %s /\\ f e. %s )" % (D1, D2)
VT_, VU_ = VS("s", "f", "T"), VS("s", "f", "U")


def nm_val(p, c, X, nml, sl, fl, tl):
    """( c.H -> KI(X)(T) = KI(X)(U) ) from ( c.H -> NME(E, X) ), through the witness h"""
    c2 = Ctx(p, (c.t, ("h e. ~P _om", ("h C_ dom ( 1st ` E )", "( ( KNm ` %s ) ` h ) = 1o" % X))))
    ch = [c.H, c2.H]
    hs, hn, hp = c2.get("h C_ dom ( 1st ` E )"), c2.get("( ( KNm ` %s ) ` h ) = 1o" % X), c2.get("h e. ~P _om")
    agh = c2.st("mpd", [c2.get(AGD), c2.st("syl", [hs, p.st("ssralv", [], "( h C_ dom ( 1st ` E ) -> ( %s -> A. o e. h ( T ` o ) = ( U ` o ) ) )" % AGD)],
                                                 "( %s -> A. o e. h ( T ` o ) = ( U ` o ) )" % AGD)], "A. o e. h ( T ` o ) = ( U ` o )")
    xK = c2.get("%s e. KEx" % X)
    km = p.st("kinmo", [], "( ( ( %s e. KEx /\\ h e. ~P _om /\\ ( ( KNm ` %s ) ` h ) = 1o ) /\\ ( s e. %s /\\ f e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ A. o e. h ( T ` o ) = ( U ` o ) ) ) -> %s = %s )" % (
        X, X, D1, D2, D3, D3, IV(X, VT_), IV(X, VU_)))
    e = c2.st("syl3anc", [c2.st("3jca", [xK, hp, hn], "( %s e. KEx /\\ h e. ~P _om /\\ ( ( KNm ` %s ) ` h ) = 1o )" % (X, X)), c2.st("jca", [up(p, sl, "s e. %s" % D1, ch), up(p, fl, "f e. %s" % D2, ch)], SF),
                          c2.st("jca", [c2.st("jca", [up(p, tl, "T e. %s" % D3, ch), c2.get("U e. %s" % D3)], "( T e. %s /\\ U e. %s )" % (D3, D3)), agh], "( ( T e. %s /\\ U e. %s ) /\\ A. o e. h ( T ` o ) = ( U ` o ) )" % (D3, D3)), km],
              "%s = %s" % (IV(X, VT_), IV(X, VU_)))
    return p.st("rexlimddv", [nml, e], "( %s -> %s = %s )" % (c.H, IV(X, VT_), IV(X, VU_)))


KMODAGR_H = (("T KMod E", "E e. KScp"), ("U e. %s" % D3, AGD))


def gen_kmodagr():
    p = P("kmodagr", "A model of a scoped environment stays a model under any assignment that agrees with it on the declared names.")
    c = Ctx(p, KMODAGR_H)
    g = c.get
    modt = c.st("syl", [g("T KMod E"), p.st("kmodbr", [], "( T KMod E -> %s )" % MODT("T", "E"))], MODT("T", "E"))
    tD = c.st("simp1d", [modt], "T e. %s" % D3)
    mk1, mk2 = c.st("simp2d", [modt], MK1("T", "E")), c.st("simp3d", [modt], MK2("T", "E"))
    eV = c.st("syl", [g("T KMod E"), p.st("brrelex2i", [p.st("kmodrel", [], "Rel KMod")], "( T KMod E -> E e. _V )")], "E e. _V")
    inv = c.st("syl", [g("E e. KScp"), p.st("kscpi", [], "( E e. KScp -> %s )" % INV("E"))], INV("E"))
    inv1, inv2 = c.st("simpld", [inv], INV1("E")), c.st("simprd", [inv], INV2("E"))
    # constants
    PT = lambda t: "( ( %s ` n ) ` s ) e. %s" % (t, IV("y", VS("s", "f", t)))
    NJYt = ("n e. _om", "j e. _om", "y e. KEx")
    c1 = Ctx(p, (((c.t, NJYt), "%s e. ( 1st ` E )" % ENT), ("s e. %s" % D1, "f e. %s" % D2)))
    L1 = lambda lab, st: up(p, lab, st, [c.H, tstr((c.t, NJYt)), tstr(((c.t, NJYt), "%s e. ( 1st ` E )" % ENT)), c1.H])
    nn, jj, yy = c1.get("n e. _om"), c1.get("j e. _om"), c1.get("y e. KEx")
    ss, ff, ea = c1.get("s e. %s" % D1), c1.get("f e. %s" % D2), c1.get("%s e. ( 1st ` E )" % ENT)
    BODY1 = "( %s e. ( 1st ` E ) -> A. s e. %s A. f e. %s %s )" % (ENT, D1, D2, PT("T"))
    r4 = rsp_chain(p, c1.H, L1(mk1, MK1("T", "E")), [("n", "_om", nn), ("j", "_om", jj), ("y", "KEx", yy)], BODY1)
    r6 = rsp_chain(p, c1.H, c1.st("mpd", [ea, r4], "A. s e. %s A. f e. %s %s" % (D1, D2, PT("T"))), [("s", D1, ss), ("f", D2, ff)], PT("T"))
    nd = c1.st("syl", [ea, p.st("opeldm", [p.st("vex", [], "n e. _V"), p.st("opex", [], "<. j , y >. e. _V")], "( %s e. ( 1st ` E ) -> n e. dom ( 1st ` E ) )" % ENT)], "n e. dom ( 1st ` E )")
    tn = rsp_at(p, c1, "o", "n", "dom ( 1st ` E )", lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), c1.get(AGD), nd)
    i3 = L1(inv1, INV1("E"))
    BI = lambda P_, Q_, R_: "( <. %s , <. %s , %s >. >. e. ( 1st ` E ) -> %s )" % (P_, Q_, R_, NME("E", R_))
    q1 = p.st("!cong", [], "( p = n -> ( %s <-> %s ) )" % (BI("p", "q", "r"), BI("n", "q", "r")))
    q2 = p.st("!cong", [], "( q = j -> ( %s <-> %s ) )" % (BI("n", "q", "r"), BI("n", "j", "r")))
    q3 = p.st("!cong", [], "( r = y -> ( %s <-> %s ) )" % (BI("n", "j", "r"), BI("n", "j", "y")))
    q5 = p.st("rspc3v", [q1, q2, q3], "( %s -> ( %s -> %s ) )" % (NJY, INV1("E"), BI("n", "j", "y")))
    q6 = c1.st("sylc", [c1.get(NJY), i3, q5], BI("n", "j", "y"))
    nmy = c1.st("mpd", [ea, q6], NME("E", "y"))
    ky = nm_val(p, c1, "y", nmy, ss, ff, L1(tD, "T e. %s" % D3))
    g1 = c1.st("eqeltrrd", [c1.st("fveq1d", [tn], "( ( T ` n ) ` s ) = ( ( U ` n ) ` s )"), r6], "( ( U ` n ) ` s ) e. %s" % IV("y", VT_))
    g2 = c1.st("eleqtrd", [g1, ky], PT("U"))
    g3 = p.st("ralrimivva", [g2], "( %s -> A. s e. %s A. f e. %s %s )" % (tstr(((c.t, NJY), "%s e. ( 1st ` E )" % ENT)), D1, D2, PT("U")))
    g4 = p.st("ex", [g3], "( %s -> ( %s e. ( 1st ` E ) -> A. s e. %s A. f e. %s %s ) )" % (tstr((c.t, NJY)), ENT, D1, D2, PT("U")))
    m1 = p.st("ralrimivvva", [g4], "( %s -> %s )" % (c.H, MK1("U", "E")))
    # definitional equalities
    JV_t = ((c.t, "j e. _om"), ("v e. KEx", "d e. KEx", "y e. KEx"))
    c2 = Ctx(p, ((JV_t, "%s e. ( 2nd ` E )" % ENT2), ("s e. %s" % D1, "f e. %s" % D2)))
    L2 = lambda lab, st: up(p, lab, st, [c.H, tstr((c.t, "j e. _om")), tstr(JV_t), tstr((JV_t, "%s e. ( 2nd ` E )" % ENT2)), c2.H])
    jj, vv, dd, yy = c2.get("j e. _om"), c2.get("v e. KEx"), c2.get("d e. KEx"), c2.get("y e. KEx")
    ss, ff, ea = c2.get("s e. %s" % D1), c2.get("f e. %s" % D2), c2.get("%s e. ( 2nd ` E )" % ENT2)
    BODY2 = "( %s e. ( 2nd ` E ) -> A. s e. %s A. f e. %s %s )" % (ENT2, D1, D2, MK2body("T"))
    r4 = rsp_chain(p, c2.H, L2(mk2, MK2("T", "E")), [("j", "_om", jj), ("v", "KEx", vv), ("d", "KEx", dd), ("y", "KEx", yy)], BODY2)
    r6 = rsp_chain(p, c2.H, c2.st("mpd", [ea, r4], "A. s e. %s A. f e. %s %s" % (D1, D2, MK2body("T"))), [("s", D1, ss), ("f", D2, ff)], MK2body("T"))
    eqT, memT = c2.st("simpld", [r6], "%s = %s" % (IV("v", VT_), IV("d", VT_))), c2.st("simprd", [r6], "%s e. %s" % (IV("v", VT_), IV("y", VT_)))
    B2 = lambda Q_, A_, B_, R_: "( <. %s , <. %s , <. %s , %s >. >. >. e. ( 2nd ` E ) -> ( %s /\\ %s /\\ %s ) )" % (Q_, A_, B_, R_, NME("E", A_), NME("E", B_), NME("E", R_))
    t1 = p.st("!cong", [], "( q = j -> ( %s <-> %s ) )" % (B2("q", "a", "b", "r"), B2("j", "a", "b", "r")))
    t2 = p.st("!cong", [], "( a = v -> ( %s <-> %s ) )" % (B2("j", "a", "b", "r"), B2("j", "v", "b", "r")))
    t3 = p.st("!cong", [], "( b = d -> ( %s <-> %s ) )" % (B2("j", "v", "b", "r"), B2("j", "v", "d", "r")))
    t4 = p.st("!cong", [], "( r = y -> ( %s <-> %s ) )" % (B2("j", "v", "d", "r"), B2("j", "v", "d", "y")))
    JV = "( ( j e. _om /\\ v e. KEx ) /\\ ( d e. KEx /\\ y e. KEx ) )"
    i4 = p.st("rspc4v", [t1, t2, t3, t4], "( %s -> ( %s -> %s ) )" % (JV, INV2("E"), B2("j", "v", "d", "y")))
    w3 = c2.st("jca", [c2.st("jca", [jj, vv], "( j e. _om /\\ v e. KEx )"), c2.st("jca", [dd, yy], "( d e. KEx /\\ y e. KEx )")], JV)
    i6 = c2.st("mpd", [ea, c2.st("sylc", [w3, L2(inv2, INV2("E")), i4], B2("j", "v", "d", "y"))], "( %s /\\ %s /\\ %s )" % (NME("E", "v"), NME("E", "d"), NME("E", "y")))
    kv = nm_val(p, c2, "v", c2.st("simp1d", [i6], NME("E", "v")), ss, ff, L2(tD, "T e. %s" % D3))
    kd = nm_val(p, c2, "d", c2.st("simp2d", [i6], NME("E", "d")), ss, ff, L2(tD, "T e. %s" % D3))
    ky = nm_val(p, c2, "y", c2.st("simp3d", [i6], NME("E", "y")), ss, ff, L2(tD, "T e. %s" % D3))
    eqU = c2.st("eqtr3d", [kv, c2.st("eqtrd", [eqT, kd], "%s = %s" % (IV("v", VT_), IV("d", VU_)))], "%s = %s" % (IV("v", VU_), IV("d", VU_)))
    memU = c2.st("eleqtrd", [c2.st("eqeltrrd", [kv, memT], "%s e. %s" % (IV("v", VU_), IV("y", VT_))), ky], "%s e. %s" % (IV("v", VU_), IV("y", VU_)))
    BOD2 = "( %s e. ( 2nd ` E ) -> A. s e. %s A. f e. %s %s )" % (ENT2, D1, D2, MK2body("U"))
    h3 = p.st("ralrimivva", [c2.st("jca", [eqU, memU], MK2body("U"))], "( %s -> A. s e. %s A. f e. %s %s )" % (tstr((JV_t, "%s e. ( 2nd ` E )" % ENT2)), D1, D2, MK2body("U")))
    h4 = p.st("ex", [h3], "( %s -> %s )" % (tstr(JV_t), BOD2))
    h5 = p.st("ralrimivvva", [h4], "( %s -> A. v e. KEx A. d e. KEx A. y e. KEx %s )" % (tstr((c.t, "j e. _om")), BOD2))
    m2 = p.st("ralrimiva", [h5], "( %s -> %s )" % (c.H, MK2("U", "E")))
    MU = "( U e. %s /\\ %s /\\ %s )" % (D3, MK1("U", "E"), MK2("U", "E"))
    c.st("syl2anc", [eV, c.st("3jca", [g("U e. %s" % D3), m1, m2], MU), p.st("kmodi", [], "( ( E e. _V /\\ %s ) -> U KMod E )" % MU)], "U KMod E")
    p.done()


# ------------------------------------------------------------------ kmodx1, kmodx2
SX1B = lambda n_, j_, y_: "( <. %s , <. %s , %s >. >. e. X -> A. s e. %s A. f e. %s ( ( T ` %s ) ` s ) e. %s )" % (n_, j_, y_, D1, D2, n_, IV(y_, VT_))
SEMX1 = "A. p e. _om A. q e. _om A. r e. KEx %s" % SX1B("p", "q", "r")
MB2 = lambda a_, b_, r_: "( %s = %s /\\ %s e. %s )" % (IV(a_, VT_), IV(b_, VT_), IV(a_, VT_), IV(r_, VT_))
SX2B = lambda q_, a_, b_, r_: "( <. %s , <. %s , <. %s , %s >. >. >. e. X -> A. s e. %s A. f e. %s %s )" % (q_, a_, b_, r_, D1, D2, MB2(a_, b_, r_))
SEMX2 = "A. q e. _om A. a e. KEx A. b e. KEx A. r e. KEx %s" % SX2B("q", "a", "b", "r")
EX1 = "<. ( ( 1st ` E ) u. X ) , ( 2nd ` E ) >."
EX2 = "<. ( 1st ` E ) , ( ( 2nd ` E ) u. X ) >."


def gen_kmodx(which):
    lab = "kmodx%d" % which
    p = P(lab, "Adding a set of %s that hold in the model keeps a model." % ("constant entries" if which == 1 else "definitional equalities"))
    SEM, E2 = (SEMX1, EX1) if which == 1 else (SEMX2, EX2)
    c = Ctx(p, (("T KMod E", "X e. _V"), SEM))
    g = c.get
    modt = c.st("syl", [g("T KMod E"), p.st("kmodbr", [], "( T KMod E -> %s )" % MODT("T", "E"))], MODT("T", "E"))
    tD, mk1, mk2 = c.st("simp1d", [modt], "T e. %s" % D3), c.st("simp2d", [modt], MK1("T", "E")), c.st("simp3d", [modt], MK2("T", "E"))
    A1 = "( ( 1st ` E ) u. X )" if which == 1 else "( 1st ` E )"
    B1 = "( 2nd ` E )" if which == 1 else "( ( 2nd ` E ) u. X )"
    vA = c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 1st ` E ) e. _V")], "( 1st ` E ) e. _V"), g("X e. _V")], "%s e. _V" % A1) if which == 1 else c.st("a1i", [p.st("fvex", [], "( 1st ` E ) e. _V")], "( 1st ` E ) e. _V")
    vB = c.st("a1i", [p.st("fvex", [], "( 2nd ` E ) e. _V")], "( 2nd ` E ) e. _V") if which == 1 else c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 2nd ` E ) e. _V")], "( 2nd ` E ) e. _V"), g("X e. _V")], "%s e. _V" % B1)
    o1 = c.st("syl2anc", [vA, vB, p.st("op1stg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = %s )" % (A1, B1, E2, A1))], "( 1st ` %s ) = %s" % (E2, A1))
    o2 = c.st("syl2anc", [vA, vB, p.st("op2ndg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (A1, B1, E2, B1))], "( 2nd ` %s ) = %s" % (E2, B1))
    if which == 1:
        PT = "( ( T ` n ) ` s ) e. %s" % IV("y", VT_)
        NJYt = ("n e. _om", "j e. _om", "y e. KEx")
        ci = Ctx(p, ((c.t, NJYt), "%s e. %s" % (ENT, A1)))
        L = lambda lab_, st: up(p, lab_, st, [c.H, tstr((c.t, NJYt)), ci.H])
        nn, jj, yy, ea = ci.get("n e. _om"), ci.get("j e. _om"), ci.get("y e. KEx"), ci.get("%s e. %s" % (ENT, A1))
        cA = Ctx(p, (ci.t, "%s e. ( 1st ` E )" % ENT))
        LA = lambda lab_, st: up(p, lab_, st, [ci.H, cA.H])
        BODY = "( %s e. ( 1st ` E ) -> A. s e. %s A. f e. %s %s )" % (ENT, D1, D2, PT)
        ra = rsp_chain(p, cA.H, LA(L(mk1, MK1("T", "E")), MK1("T", "E")), [("n", "_om", LA(nn, "n e. _om")), ("j", "_om", LA(jj, "j e. _om")), ("y", "KEx", LA(yy, "y e. KEx"))], BODY)
        la = cA.st("mpd", [cA.get("%s e. ( 1st ` E )" % ENT), ra], "A. s e. %s A. f e. %s %s" % (D1, D2, PT))
        cX = Ctx(p, (ci.t, "%s e. X" % ENT))
        LX = lambda lab_, st: up(p, lab_, st, [ci.H, cX.H])
        BODYX = SX1B("n", "j", "y")
        r3 = p.st("rspc3v", [p.st("!cong", [], "( p = n -> ( %s <-> %s ) )" % (SX1B("p", "q", "r"), SX1B("n", "q", "r"))), p.st("!cong", [], "( q = j -> ( %s <-> %s ) )" % (SX1B("n", "q", "r"), SX1B("n", "j", "r"))),
                                p.st("!cong", [], "( r = y -> ( %s <-> %s ) )" % (SX1B("n", "j", "r"), SX1B("n", "j", "y")))], "( ( n e. _om /\\ j e. _om /\\ y e. KEx ) -> ( %s -> %s ) )" % (SEM, BODYX))
        rx = cX.st("sylc", [cX.st("3jca", [LX(nn, "n e. _om"), LX(jj, "j e. _om"), LX(yy, "y e. KEx")], "( n e. _om /\\ j e. _om /\\ y e. KEx )"), LX(L(g(SEM), SEM), SEM), r3], BODYX)
        lx = cX.st("mpd", [cX.get("%s e. X" % ENT), rx], "A. s e. %s A. f e. %s %s" % (D1, D2, PT))
        el = ci.st("sylib", [ea, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` E ) \\/ %s e. X ) )" % (ENT, A1, ENT, ENT))], "( %s e. ( 1st ` E ) \\/ %s e. X )" % (ENT, ENT))
        res = p.st("jaodan", [la, lx], "( ( %s /\\ ( %s e. ( 1st ` E ) \\/ %s e. X ) ) -> A. s e. %s A. f e. %s %s )" % (ci.H, ENT, ENT, D1, D2, PT))
        res2 = ci.st("mpdan", [el, res], "A. s e. %s A. f e. %s %s" % (D1, D2, PT))
        h4 = p.st("ex", [res2], "( %s -> ( %s e. %s -> A. s e. %s A. f e. %s %s ) )" % (tstr((c.t, NJYt)), ENT, A1, D1, D2, PT))
        m1x = p.st("ralrimivvva", [h4], "( %s -> A. n e. _om A. j e. _om A. y e. KEx ( %s e. %s -> A. s e. %s A. f e. %s %s ) )" % (c.H, ENT, A1, D1, D2, PT))
        m1, _ = rw(p, c, m1x, "A. n e. _om A. j e. _om A. y e. KEx ( %s e. %s -> A. s e. %s A. f e. %s %s )" % (ENT, A1, D1, D2, PT), c.st("eqcomd", [o1], "%s = ( 1st ` %s )" % (A1, E2)), A1, "( 1st ` %s )" % E2)
        m2, _ = rw(p, c, mk2, MK2("T", "E"), c.st("eqcomd", [o2], "%s = ( 2nd ` %s )" % (B1, E2)), "( 2nd ` E )", "( 2nd ` %s )" % E2)
    else:
        JV_t = ((c.t, "j e. _om"), ("v e. KEx", "d e. KEx", "y e. KEx"))
        ci = Ctx(p, (JV_t, "%s e. %s" % (ENT2, B1)))
        L = lambda lab_, st: up(p, lab_, st, [c.H, tstr((c.t, "j e. _om")), tstr(JV_t), ci.H])
        jj, vv, dd, yy, ea = ci.get("j e. _om"), ci.get("v e. KEx"), ci.get("d e. KEx"), ci.get("y e. KEx"), ci.get("%s e. %s" % (ENT2, B1))
        BL = [("j", "_om", None), ("v", "KEx", None), ("d", "KEx", None), ("y", "KEx", None)]
        RES = "A. s e. %s A. f e. %s %s" % (D1, D2, MK2body("T"))
        cA = Ctx(p, (ci.t, "%s e. ( 2nd ` E )" % ENT2))
        LA = lambda lab_, st: up(p, lab_, st, [ci.H, cA.H])
        ra = rsp_chain(p, cA.H, LA(L(mk2, MK2("T", "E")), MK2("T", "E")), [(x, X, LA(l, "%s e. %s" % (x, X))) for (x, X, _), l in zip(BL, [jj, vv, dd, yy])], "( %s e. ( 2nd ` E ) -> %s )" % (ENT2, RES))
        la = cA.st("mpd", [cA.get("%s e. ( 2nd ` E )" % ENT2), ra], RES)
        cX = Ctx(p, (ci.t, "%s e. X" % ENT2))
        LX = lambda lab_, st: up(p, lab_, st, [ci.H, cX.H])
        JV4 = "( ( j e. _om /\\ v e. KEx ) /\\ ( d e. KEx /\\ y e. KEx ) )"
        r4 = p.st("rspc4v", [p.st("!cong", [], "( q = j -> ( %s <-> %s ) )" % (SX2B("q", "a", "b", "r"), SX2B("j", "a", "b", "r"))), p.st("!cong", [], "( a = v -> ( %s <-> %s ) )" % (SX2B("j", "a", "b", "r"), SX2B("j", "v", "b", "r"))),
                                p.st("!cong", [], "( b = d -> ( %s <-> %s ) )" % (SX2B("j", "v", "b", "r"), SX2B("j", "v", "d", "r"))), p.st("!cong", [], "( r = y -> ( %s <-> %s ) )" % (SX2B("j", "v", "d", "r"), SX2B("j", "v", "d", "y")))],
                  "( %s -> ( %s -> %s ) )" % (JV4, SEM, SX2B("j", "v", "d", "y")))
        w4 = cX.st("jca", [cX.st("jca", [LX(jj, "j e. _om"), LX(vv, "v e. KEx")], "( j e. _om /\\ v e. KEx )"), cX.st("jca", [LX(dd, "d e. KEx"), LX(yy, "y e. KEx")], "( d e. KEx /\\ y e. KEx )")], JV4)
        rx = cX.st("sylc", [w4, LX(L(g(SEM), SEM), SEM), r4], SX2B("j", "v", "d", "y"))
        assert SX2B("j", "v", "d", "y") == "( %s e. X -> %s )" % (ENT2, RES)
        lx = cX.st("mpd", [cX.get("%s e. X" % ENT2), rx], RES)
        el = ci.st("sylib", [ea, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` E ) \\/ %s e. X ) )" % (ENT2, B1, ENT2, ENT2))], "( %s e. ( 2nd ` E ) \\/ %s e. X )" % (ENT2, ENT2))
        res = p.st("jaodan", [la, lx], "( ( %s /\\ ( %s e. ( 2nd ` E ) \\/ %s e. X ) ) -> %s )" % (ci.H, ENT2, ENT2, RES))
        res2 = ci.st("mpdan", [el, res], RES)
        BOD2 = "( %s e. %s -> %s )" % (ENT2, B1, RES)
        h4 = p.st("ex", [res2], "( %s -> %s )" % (tstr(JV_t), BOD2))
        h5 = p.st("ralrimivvva", [h4], "( %s -> A. v e. KEx A. d e. KEx A. y e. KEx %s )" % (tstr((c.t, "j e. _om")), BOD2))
        m2x = p.st("ralrimiva", [h5], "( %s -> A. j e. _om A. v e. KEx A. d e. KEx A. y e. KEx %s )" % (c.H, BOD2))
        m2, _ = rw(p, c, m2x, "A. j e. _om A. v e. KEx A. d e. KEx A. y e. KEx %s" % BOD2, c.st("eqcomd", [o2], "%s = ( 2nd ` %s )" % (B1, E2)), B1, "( 2nd ` %s )" % E2)
        m1, _ = rw(p, c, mk1, MK1("T", "E"), c.st("eqcomd", [o1], "%s = ( 1st ` %s )" % (A1, E2)), "( 1st ` E )", "( 1st ` %s )" % E2)
    MU = "( T e. %s /\\ %s /\\ %s )" % (D3, MK1("T", E2), MK2("T", E2))
    c.st("syl2anc", [c.st("a1i", [p.st("opex", [], "%s e. _V" % E2)], "%s e. _V" % E2), c.st("3jca", [tD, m1, m2], MU), p.st("kmodi", [], "( ( %s e. _V /\\ %s ) -> T KMod %s )" % (E2, MU, E2))], "T KMod %s" % E2)
    p.done()


if __name__ == "__main__":
    gen_kmodagr()
    gen_kmodx(1)
    gen_kmodx(2)
    open("k20b.msrc", "w").write("\n".join(kh.L) + "\n")
