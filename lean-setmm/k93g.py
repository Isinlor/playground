#!/usr/bin/env python3
"""v2 (k93, seventh part): the reverse of k24f's ` kzrxt ` , for the onto
direction of ` KTw ` at a Step 4b former.  A valuation ` x ` reached through
the first ` n ` fields of a constructor at ` KUt ` , filled at the recursive
positions with the values of a family ` C ` , is reached at the constant
values ` U ` , and blanking its recursive positions gives back ` x `
( kzrxtr ), when the non-recursive domains take the same values at ` U `
and at ` KUt ` ( ` SNR ` ), the recursive domains at ` KUt ` lie in ` 1o `
( ` SR1 ` : ` x ` is ` (/) ` there) and ` C ` 's values lie in the recursive
domains at ` U ` .  Helper: ` kfilcons ` (filling commutes with extending a
valuation, as k24f's ` kzrcons ` ).  Writes k93g.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, KI, W, KPS, up
from k13c import rsp_at
from k24a import KSB, DM
from k24b import kxtsh_q
from k24f import RPJ, fJ, BJ, UTt, ZRn, SNR, XTn
del kh.L[:]


FV = "u1"


def FLn(n, g):
    return "( %s e. _om |-> if ( ( %s e. %s /\\ %s e. %s ) , ( C ` %s ) , ( %s ` %s ) ) )" % (FV, FV, n, KSB(n, "suc %s" % FV), RPJ, KSB(n, "suc %s" % FV), g, FV)


YF = "if ( n e. %s , ( C ` n ) , Y )" % RPJ


def gen_kfilcons():
    p = P("kfilcons", "Filling the recursive positions among the first ` n + 1 ` values of an extended valuation with the values of ` C ` is extending the filled valuation by the filled new value.")
    c = Ctx(p, (("g e. %s" % D2, "Y e. LW"), "n e. _om"))
    g = c.get
    gD, yL, nO = g("g e. %s" % D2), g("Y e. LW"), g("n e. _om")
    Zn = FLn("n", "g")
    GY = "( g KCons Y )"
    FILL = lambda v: "( C ` %s )" % KSB("suc n", "suc %s" % v)
    LB_ = lambda v: "if ( ( %s e. suc n /\\ %s e. %s ) , %s , ( %s ` %s ) )" % (v, KSB("suc n", "suc %s" % v), RPJ, FILL(v), GY, v)
    RB_ = lambda v: "if ( %s = (/) , %s , ( %s ` U. %s ) )" % (v, YF, Zn, v)
    RJ = "( j e. _om |-> if ( j = (/) , %s , ( %s ` U. j ) ) )" % (YF, Zn)
    assert FLn("suc n", GY) == "( %s e. _om |-> %s )" % (FV, LB_(FV))
    zV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % Zn)], "%s e. _V" % Zn)
    yV = c.st("ifcld", [c.st("a1i", [p.st("fvex", [], "( C ` n ) e. _V")], "( C ` n ) e. _V"), c.st("elexd", [yL], "Y e. _V")], "%s e. _V" % YF)
    rv = c.st("syl3anc", [zV, yV, c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % RJ)], "%s e. _V" % RJ),
                          p.st("ovmpog", [p.st("!cong", [], "( f = %s -> ( j e. _om |-> if ( j = (/) , y , ( f ` U. j ) ) ) = ( j e. _om |-> if ( j = (/) , y , ( %s ` U. j ) ) ) )" % (Zn, Zn)),
                                          p.st("!cong", [], "( y = %s -> ( j e. _om |-> if ( j = (/) , y , ( %s ` U. j ) ) ) = %s )" % (YF, Zn, RJ)),
                                          p.st("df-kcons", [], "KCons = ( f e. _V , y e. _V |-> ( j e. _om |-> if ( j = (/) , y , ( f ` U. j ) ) ) )")],
                               "( ( %s e. _V /\\ %s e. _V /\\ %s e. _V ) -> ( %s KCons %s ) = %s )" % (Zn, YF, RJ, Zn, YF, RJ))], "( %s KCons %s ) = %s" % (Zn, YF, RJ))
    # pointwise
    c2 = Ctx(p, (c.t, "j e. _om"))
    ch2 = [c.H, c2.H]
    vO = c2.get("j e. _om")
    # the new value ( j = (/) )
    c3 = Ctx(p, (c2.t, "j = (/)"))
    ch3 = ch2 + [c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    ve = c3.get("j = (/)")
    r0 = c3.st("syl", [ve, p.st("iftrue", [], "( j = (/) -> %s = %s )" % (RB_("j"), YF))], "%s = %s" % (RB_("j"), YF))
    l0 = c3.st("syl", [ve, p.st("!cong", [], "( j = (/) -> %s = %s )" % (LB_("j"), LB_("(/)")))], "%s = %s" % (LB_("j"), LB_("(/)")))
    nOn = c3.st("syl", [L3(nO, "n e. _om"), p.st("nnon", [], "( n e. _om -> n e. On )")], "n e. On")
    zs = c3.st("mpbid", [c3.st("a1i", [p.st("0ss", [], "(/) C_ n")], "(/) C_ n"), c3.st("syl2anc", [c3.st("a1i", [p.st("0elon", [], "(/) e. On")], "(/) e. On"), nOn,
                                                                                                  p.st("onsssuc", [], "( ( (/) e. On /\\ n e. On ) -> ( (/) C_ n <-> (/) e. suc n ) )")], "( (/) C_ n <-> (/) e. suc n )")],
                "(/) e. suc n")
    k1 = c3.st("syl", [L3(nO, "n e. _om"), p.st("ksb1", [], "( n e. _om -> %s = n )" % KSB("suc n", "1o"))], "%s = n" % KSB("suc n", "1o"))
    e1o = p.st("fveq2i", [p.st("opeq2i", [p.st("df-1o", [], "1o = suc (/)")], "<. suc n , 1o >. = <. suc n , suc (/) >.")], "%s = %s" % (KSB("suc n", "1o"), KSB("suc n", "suc (/)")))
    k1b = c3.st("eqtr3d", [c3.st("a1i", [e1o], "%s = %s" % (KSB("suc n", "1o"), KSB("suc n", "suc (/)"))), k1], "%s = n" % KSB("suc n", "suc (/)"))
    CL0 = "( (/) e. suc n /\\ %s e. %s )" % (KSB("suc n", "suc (/)"), RPJ)
    b1 = c3.st("syl", [zs, p.st("ibar", [], "( (/) e. suc n -> ( %s e. %s <-> %s ) )" % (KSB("suc n", "suc (/)"), RPJ, CL0))], "( %s e. %s <-> %s )" % (KSB("suc n", "suc (/)"), RPJ, CL0))
    b2 = c3.st("eleq1d", [k1b], "( %s e. %s <-> n e. %s )" % (KSB("suc n", "suc (/)"), RPJ, RPJ))
    b3 = c3.st("bitr3d", [b1, b2], "( %s <-> n e. %s )" % (CL0, RPJ))
    c0 = c3.st("syl2anc", [L3(gD, "g e. %s" % D2), L3(yL, "Y e. LW"), p.st("kconsv0", [], "( ( g e. %s /\\ Y e. LW ) -> ( %s ` (/) ) = Y )" % (D2, GY))], "( %s ` (/) ) = Y" % GY)
    i1 = c3.st("ifbid", [b3], "%s = if ( n e. %s , %s , ( %s ` (/) ) )" % (LB_("(/)"), RPJ, FILL("(/)"), GY))
    i1b = c3.st("ifeq1d", [c3.st("fveq2d", [k1b], "%s = ( C ` n )" % FILL("(/)"))], "if ( n e. %s , %s , ( %s ` (/) ) ) = if ( n e. %s , ( C ` n ) , ( %s ` (/) ) )" % (RPJ, FILL("(/)"), GY, RPJ, GY))
    i2 = c3.st("ifeq2d", [c0], "if ( n e. %s , ( C ` n ) , ( %s ` (/) ) ) = %s" % (RPJ, GY, YF))
    lz = c3.st("eqtrd", [c3.st("eqtrd", [c3.st("eqtrd", [l0, i1], "%s = if ( n e. %s , %s , ( %s ` (/) ) )" % (LB_("j"), RPJ, FILL("(/)"), GY)), i1b],
                                         "%s = if ( n e. %s , ( C ` n ) , ( %s ` (/) ) )" % (LB_("j"), RPJ, GY)), i2], "%s = %s" % (LB_("j"), YF))
    caseA = c3.st("eqtr4d", [lz, r0], "%s = %s" % (LB_("j"), RB_("j")))
    # an earlier value ( j =/= (/) )
    c4 = Ctx(p, (c2.t, "-. j = (/)"))
    ch4 = ch2 + [c4.H]
    L4 = lambda lab, st: up(p, lab, st, ch4)
    vn = c4.st("neqned", [c4.get("-. j = (/)")], "j =/= (/)")
    v4 = up(p, vO, "j e. _om", [c2.H, c4.H])
    wO = c4.st("syl2anc", [v4, vn, p.st("nnunicl", [], "( ( j e. _om /\\ j =/= (/) ) -> U. j e. _om )")], "U. j e. _om")
    sv = c4.st("syl2anc", [v4, vn, p.st("kusucuni", [], "( ( j e. _om /\\ j =/= (/) ) -> suc U. j = j )")], "suc U. j = j")
    r1 = c4.st("syl", [c4.get("-. j = (/)"), p.st("iffalse", [], "( -. j = (/) -> %s = ( %s ` U. j ) )" % (RB_("j"), Zn))], "%s = ( %s ` U. j )" % (RB_("j"), Zn))
    ZB = lambda w: "if ( ( %s e. n /\\ %s e. %s ) , ( C ` %s ) , ( g ` %s ) )" % (w, KSB("n", "suc %s" % w), RPJ, KSB("n", "suc %s" % w), w)
    assert Zn == "( %s e. _om |-> %s )" % (FV, ZB(FV))
    r2 = c4.st("syl", [wO, p.st("fvmpt", [p.st("!cong", [], "( %s = U. j -> %s = %s )" % (FV, ZB(FV), ZB("U. j"))),
                                         p.st("eqid", [], "%s = %s" % (Zn, Zn)), p.st("ifex", [p.st("fvex", [], "( C ` %s ) e. _V" % KSB("n", "suc U. j")), p.st("fvex", [], "( g ` U. j ) e. _V")], "%s e. _V" % ZB("U. j"))],
                                  "( U. j e. _om -> ( %s ` U. j ) = %s )" % (Zn, ZB("U. j")))], "( %s ` U. j ) = %s" % (Zn, ZB("U. j")))
    l1 = c4.st("syl3anc", [L4(gD, "g e. %s" % D2), L4(yL, "Y e. LW"), c4.st("jca", [v4, vn], "( j e. _om /\\ j =/= (/) )"),
                           p.st("kconsvn", [], "( ( g e. %s /\\ Y e. LW /\\ ( j e. _om /\\ j =/= (/) ) ) -> ( %s ` j ) = ( g ` U. j ) )" % (D2, GY))], "( %s ` j ) = ( g ` U. j )" % GY)
    on = c4.st("syl", [L4(nO, "n e. _om"), p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
    e1a = c4.st("syl", [on, p.st("ordsucelsuc", [], "( Ord n -> ( U. j e. n <-> suc U. j e. suc n ) )")], "( U. j e. n <-> suc U. j e. suc n )")
    e1b = c4.st("eleq1d", [sv], "( suc U. j e. suc n <-> j e. suc n )")
    e1 = c4.st("bitr2d", [e1a, e1b], "( j e. suc n <-> U. j e. n )")
    c5 = Ctx(p, (c4.t, "U. j e. n"))
    EQw = lambda w: "%s = %s" % (KSB("suc n", "suc suc %s" % w), KSB("n", "suc %s" % w))
    kgen = p.st("ralrimiva", [p.st("ksbss", [], "( ( n e. _om /\\ w e. n ) -> %s )" % EQw("w"))], "( n e. _om -> A. w e. n %s )" % EQw("w"))
    kall = c5.st("syl", [up(p, L4(nO, "n e. _om"), "n e. _om", [c4.H, c5.H]), kgen], "A. w e. n %s" % EQw("w"))
    ks = c5.st("syl", [c5.get("U. j e. n"), p.st("rspcv", [p.st("!cong", [], "( w = U. j -> ( %s <-> %s ) )" % (EQw("w"), EQw("U. j")))], "( U. j e. n -> ( A. w e. n %s -> %s ) )" % (EQw("w"), EQw("U. j")))],
               "( A. w e. n %s -> %s )" % (EQw("w"), EQw("U. j")))
    ks = c5.st("mpd", [kall, ks], EQw("U. j"))
    ss2 = c5.st("syl", [up(p, sv, "suc U. j = j", [c4.H, c5.H]), p.st("!cong", [], "( suc U. j = j -> %s = %s )" % (KSB("suc n", "suc suc U. j"), KSB("suc n", "suc j")))],
                "%s = %s" % (KSB("suc n", "suc suc U. j"), KSB("suc n", "suc j")))
    ke = c5.st("eqtr3d", [ss2, ks], "%s = %s" % (KSB("suc n", "suc j"), KSB("n", "suc U. j")))
    kb = c5.st("eleq1d", [ke], "( %s e. %s <-> %s e. %s )" % (KSB("suc n", "suc j"), RPJ, KSB("n", "suc U. j"), RPJ))
    kbx = p.st("ex", [kb], "( %s -> ( U. j e. n -> ( %s e. %s <-> %s e. %s ) ) )" % (c4.H, KSB("suc n", "suc j"), RPJ, KSB("n", "suc U. j"), RPJ))
    p1 = p.st("pm5.32d", [kbx], "( %s -> ( ( U. j e. n /\\ %s e. %s ) <-> ( U. j e. n /\\ %s e. %s ) ) )" % (c4.H, KSB("suc n", "suc j"), RPJ, KSB("n", "suc U. j"), RPJ))
    p2 = c4.st("anbi1d", [e1], "( ( j e. suc n /\\ %s e. %s ) <-> ( U. j e. n /\\ %s e. %s ) )" % (KSB("suc n", "suc j"), RPJ, KSB("suc n", "suc j"), RPJ))
    cb = c4.st("bitrd", [p2, p1], "( ( j e. suc n /\\ %s e. %s ) <-> ( U. j e. n /\\ %s e. %s ) )" % (KSB("suc n", "suc j"), RPJ, KSB("n", "suc U. j"), RPJ))
    CB = "( U. j e. n /\\ %s e. %s )" % (KSB("n", "suc U. j"), RPJ)
    j1 = c4.st("ifbid", [cb], "%s = if ( %s , %s , ( %s ` j ) )" % (LB_("j"), CB, FILL("j"), GY))
    # the filled value under the condition
    c6 = Ctx(p, (c4.t, CB))
    uj = c6.st("simpld", [c6.get(CB)], "U. j e. n")
    kex = p.st("ex", [ke], "( %s -> ( U. j e. n -> %s = %s ) )" % (c4.H, KSB("suc n", "suc j"), KSB("n", "suc U. j")))
    ke6 = c6.st("mpd", [uj, up(p, kex, "( U. j e. n -> %s = %s )" % (KSB("suc n", "suc j"), KSB("n", "suc U. j")), [c4.H, c6.H])], "%s = %s" % (KSB("suc n", "suc j"), KSB("n", "suc U. j")))
    fe = c6.st("fveq2d", [ke6], "%s = ( C ` %s )" % (FILL("j"), KSB("n", "suc U. j")))
    j1b = p.st("ifeq1da", [fe], "( %s -> if ( %s , %s , ( %s ` j ) ) = if ( %s , ( C ` %s ) , ( %s ` j ) ) )" % (c4.H, CB, FILL("j"), GY, CB, KSB("n", "suc U. j"), GY))
    j2 = c4.st("ifeq2d", [l1], "if ( %s , ( C ` %s ) , ( %s ` j ) ) = %s" % (CB, KSB("n", "suc U. j"), GY, ZB("U. j")))
    jj = c4.st("eqtrd", [c4.st("eqtrd", [j1, j1b], "%s = if ( %s , ( C ` %s ) , ( %s ` j ) )" % (LB_("j"), CB, KSB("n", "suc U. j"), GY)), j2], "%s = %s" % (LB_("j"), ZB("U. j")))
    caseB = c4.st("eqtr4d", [jj, c4.st("eqtrd", [r1, r2], "%s = %s" % (RB_("j"), ZB("U. j")))], "%s = %s" % (LB_("j"), RB_("j")))
    pw = p.st("pm2.61dan", [caseA, caseB], "( %s -> %s = %s )" % (c2.H, LB_("j"), RB_("j")))
    me = p.st("mpteq2dva", [pw], "( %s -> ( j e. _om |-> %s ) = %s )" % (c.H, LB_("j"), RJ))
    cbl = p.st("cbvmptv", [p.st("!cong", [], "( %s = j -> %s = %s )" % (FV, LB_(FV), LB_("j")))], "%s = ( j e. _om |-> %s )" % (FLn("suc n", GY), LB_("j")))
    c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cbl], "%s = ( j e. _om |-> %s )" % (FLn("suc n", GY), LB_("j"))), me], "%s = %s" % (FLn("suc n", GY), RJ)), rv], "%s = ( %s KCons %s )" % (FLn("suc n", GY), Zn, YF))
    p.done()


SR1 = "A. i e. %s A. g e. %s %s C_ 1o" % (RPJ, XTn("i", UTt), KI(DM("D", "J", "i"), W("S", "g", UTt)))
CR = "A. i e. %s A. g e. %s ( C ` i ) e. ( %s i^i LW )" % (RPJ, XTn("i", "U"), KI(DM("D", "J", "i"), W("S", "g", "U")))
KZRR_H = (("S e. %s" % D1, "U e. %s" % D3), ("D e. _V", "Z e. %s" % D2, "%s e. %s" % (UTt, D3)), (("%s e. KEx" % BJ, "%s e. _om" % fJ, KPS(BJ, fJ)), SNR, (SR1, CR)))
FB_ = lambda m, x: "( %s e. %s /\\ %s = %s )" % (FLn(m, x), XTn(m, "U"), ZRn(m, FLn(m, x)), x)
KZRR_C = "A. x e. %s %s" % (XTn(fJ, UTt), FB_(fJ, "x"))
assert "C" not in set(tstr(KZRR_H[:2]).split()) | set(SNR.split())


def gen_kzrxtr():
    p = P("kzrxtr", "A valuation reached through the fields of a constructor at ` KUt ` , filled at the recursive positions with the values of ` C ` , is reached at the constant values ` U ` , and blanking the recursive positions gives it back, when the non-recursive domains take the same values at ` U ` and at ` KUt ` , the recursive domains at ` KUt ` lie in ` 1o ` and ` C ` 's values lie in the recursive domains at ` U ` .")
    H = tstr(KZRR_H)
    BODY = lambda m: "A. x e. %s %s" % (XTn(m, UTt), FB_(m, "x"))
    PH = lambda m: "( %s -> ( %s C_ %s -> %s ) )" % (H, m, fJ, BODY(m))
    cg = lambda v: p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v)))
    # base
    c0 = Ctx(p, KZRR_H)
    g0 = c0.get
    sS, sU, sZ, uT, sB = g0("S e. %s" % D1), g0("U e. %s" % D3), g0("Z e. %s" % D2), g0("%s e. %s" % (UTt, D3)), g0("%s e. KEx" % BJ)
    k0 = lambda T, Tl: c0.st("syl2anc", [c0.st("3jca", [sS, sZ, Tl], "( S e. %s /\\ Z e. %s /\\ %s e. %s )" % (D1, D2, T, D3)), sB,
                                         p.st("kxt0r", [], "( ( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ %s e. KEx ) -> %s = { Z } )" % (D1, D2, T, D3, BJ, XTn("(/)", T)))], "%s = { Z }" % XTn("(/)", T))
    xu, xt = k0("U", sU), k0(UTt, uT)
    c1 = Ctx(p, (c0.t, "x e. %s" % XTn("(/)", UTt)))
    ch1 = [c0.H, c1.H]
    L1 = lambda lab, st: up(p, lab, st, ch1)
    xz = c1.st("syl", [c1.st("eleqtrd", [c1.get("x e. %s" % XTn("(/)", UTt)), L1(xt, "%s = { Z }" % XTn("(/)", UTt))], "x e. { Z }"), p.st("elsni", [], "( x e. { Z } -> x = Z )")], "x = Z")
    zf = c1.st("syl", [L1(sZ, "Z e. %s" % D2), p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW")
    zfn = c1.st("syl", [zf, p.st("ffn", [], "( Z : _om --> LW -> Z Fn _om )")], "Z Fn _om")

    def at0(bv, fill, M):
        """( c1.H -> M = Z ) for the map M ( (/) , Z ) with binder bv and then-branch fill"""
        CND0 = "( %s e. (/) /\\ %s e. %s )" % (bv, KSB("(/)", "suc %s" % bv), RPJ)
        ni = p.st("intnanr", [p.st("noel", [], "-. %s e. (/)" % bv)], "-. %s" % CND0)
        nf = p.st("ax-mp", [ni, p.st("iffalse", [], "( -. %s -> if ( %s , %s , ( Z ` %s ) ) = ( Z ` %s ) )" % (CND0, CND0, fill, bv, bv))], "if ( %s , %s , ( Z ` %s ) ) = ( Z ` %s )" % (CND0, fill, bv, bv))
        ZV = "( %s e. _om |-> ( Z ` %s ) )" % (bv, bv)
        mz = p.st("mpteq2i", [nf], "%s = %s" % (M, ZV))
        ze = c1.st("sylib", [zfn, p.st("dffn5", [], "( Z Fn _om <-> Z = %s )" % ZV)], "Z = %s" % ZV)
        return c1.st("eqtr4d", [c1.st("a1i", [mz], "%s = %s" % (M, ZV)), ze], "%s = Z" % M)
    f0 = at0(FV, "( C ` %s )" % KSB("(/)", "suc %s" % FV), FLn("(/)", "Z"))
    z0 = at0("v", "(/)", ZRn("(/)", "Z"))
    fx = c1.st("syl", [xz, p.st("!cong", [], "( x = Z -> %s = %s )" % (FLn("(/)", "x"), FLn("(/)", "Z")))], "%s = %s" % (FLn("(/)", "x"), FLn("(/)", "Z")))
    fz = c1.st("eqtrd", [fx, f0], "%s = Z" % FLn("(/)", "x"))
    zsn = c1.st("syl", [c1.st("elexd", [L1(sZ, "Z e. %s" % D2)], "Z e. _V"), p.st("snidg", [], "( Z e. _V -> Z e. { Z } )")], "Z e. { Z }")
    fin = c1.st("eleqtrrd", [c1.st("eqeltrd", [fz, zsn], "%s e. { Z }" % FLn("(/)", "x")), L1(xu, "%s = { Z }" % XTn("(/)", "U"))], "%s e. %s" % (FLn("(/)", "x"), XTn("(/)", "U")))
    zr1 = c1.st("syl", [fz, p.st("!cong", [], "( %s = Z -> %s = %s )" % (FLn("(/)", "x"), ZRn("(/)", FLn("(/)", "x")), ZRn("(/)", "Z")))], "%s = %s" % (ZRn("(/)", FLn("(/)", "x")), ZRn("(/)", "Z")))
    zrx = c1.st("eqtr4d", [c1.st("eqtrd", [zr1, z0], "%s = Z" % ZRn("(/)", FLn("(/)", "x"))), xz], "%s = x" % ZRn("(/)", FLn("(/)", "x")))
    b1 = p.st("ralrimiva", [c1.st("jca", [fin, zrx], FB_("(/)", "x"))], "( %s -> %s )" % (c0.H, BODY("(/)")))
    base = p.st("a1d", [b1], "( %s -> ( (/) C_ %s -> %s ) )" % (c0.H, fJ, BODY("(/)")))
    # step
    cS = Ctx(p, ((("n e. _om", PH("n")), KZRR_H), "suc n C_ %s" % fJ))
    gs = cS.get
    nO, ih, sn = gs("n e. _om"), gs(PH("n")), gs("suc n C_ %s" % fJ)
    sS, sU, sZ, uT, sB, fO, kpf, snr, sr1, cr = (gs("S e. %s" % D1), gs("U e. %s" % D3), gs("Z e. %s" % D2), gs("%s e. %s" % (UTt, D3)), gs("%s e. KEx" % BJ), gs("%s e. _om" % fJ),
                                                 gs(KPS(BJ, fJ)), gs(SNR), gs(SR1), gs(CR))
    hh = kasm.build(p, cS, KZRR_H, {})
    nf_ = cS.st("syl", [sn, p.st("ax-mp", [p.st("vex", [], "n e. _V"), p.st("sucssel", [], "( n e. _V -> ( suc n C_ %s -> n e. %s ) )" % (fJ, fJ))], "( suc n C_ %s -> n e. %s )" % (fJ, fJ))], "n e. %s" % fJ)
    nss = cS.st("syl2anc", [cS.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ), nf_, p.st("ordelss", [], "( ( Ord %s /\\ n e. %s ) -> n C_ %s )" % (fJ, fJ, fJ))], "n C_ %s" % fJ)
    ihn = cS.st("mpd", [nss, cS.st("mpd", [hh, ih], "( n C_ %s -> %s )" % (fJ, BODY("n")))], BODY("n"))
    kps1 = cS.st("mpd", [kpf, cS.st("syl", [sn, p.st("ssralv", [], "( suc n C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "suc n")))], "( %s -> %s )" % (KPS(BJ, fJ), KPS(BJ, "suc n")))], KPS(BJ, "suc n"))
    XSN = lambda T, a, b: "U_ %s e. %s U_ %s e. ( %s i^i LW ) { ( %s KCons %s ) }" % (a, XTn("n", T), b, KI(DM("D", "J", "n"), W("S", a, T)), a, b)
    SNC = lambda T, Tl, a, b: cS.st("syl2anc", [cS.st("3jca", [sS, sZ, Tl], "( S e. %s /\\ Z e. %s /\\ %s e. %s )" % (D1, D2, T, D3)), cS.st("3jca", [sB, nO, kps1], "( %s e. KEx /\\ n e. _om /\\ %s )" % (BJ, KPS(BJ, "suc n"))),
                                               p.st("kxtsnoc", [], "( ( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ n e. _om /\\ %s ) ) -> %s = %s )" % (D1, D2, T, D3, BJ, KPS(BJ, "suc n"), XTn("suc n", T), XSN(T, a, b)))],
                                "%s = %s" % (XTn("suc n", T), XSN(T, a, b)))
    snT, snU = SNC(UTt, uT, "a", "b"), SNC("U", sU, "e", "w")
    kpsn = cS.st("syl", [kps1, p.st("ax-mp", [p.st("sssucid", [], "n C_ suc n"), p.st("ssralv", [], "( n C_ suc n -> ( %s -> %s ) )" % (KPS(BJ, "suc n"), KPS(BJ, "n")))],
                                    "( %s -> %s )" % (KPS(BJ, "suc n"), KPS(BJ, "n")))], KPS(BJ, "n"))
    c3 = Ctx(p, (cS.t, "t e. %s" % XTn("suc n", UTt)))
    ch3 = [cS.H, c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    INB = lambda a, T: "( %s i^i LW )" % KI(DM("D", "J", "n"), W("S", a, T))
    x1 = c3.st("eleqtrd", [c3.get("t e. %s" % XTn("suc n", UTt)), L3(snT, "%s = %s" % (XTn("suc n", UTt), XSN(UTt, "a", "b")))], "t e. %s" % XSN(UTt, "a", "b"))
    x2 = c3.st("sylib", [x1, p.st("eliun", [], "( t e. %s <-> E. a e. %s t e. U_ b e. %s { ( a KCons b ) } )" % (XSN(UTt, "a", "b"), XTn("n", UTt), INB("a", UTt)))],
               "E. a e. %s t e. U_ b e. %s { ( a KCons b ) }" % (XTn("n", UTt), INB("a", UTt)))
    x3 = c3.st("sylib", [x2, p.st("rexbii", [p.st("eliun", [], "( t e. U_ b e. %s { ( a KCons b ) } <-> E. b e. %s t e. { ( a KCons b ) } )" % (INB("a", UTt), INB("a", UTt)))],
                                  "( E. a e. %s t e. U_ b e. %s { ( a KCons b ) } <-> E. a e. %s E. b e. %s t e. { ( a KCons b ) } )" % (XTn("n", UTt), INB("a", UTt), XTn("n", UTt), INB("a", UTt)))],
               "E. a e. %s E. b e. %s t e. { ( a KCons b ) }" % (XTn("n", UTt), INB("a", UTt)))
    GOAL = FB_("suc n", "t")
    c4t0 = (c3.t, ("a e. %s" % XTn("n", UTt), "b e. %s" % INB("a", UTt)))
    c4 = Ctx(p, (c4t0, "t e. { ( a KCons b ) }"))
    ch4 = [cS.H, c3.H, tstr(c4t0), c4.H]
    L4 = lambda lab, st: up(p, lab, st, ch4)
    aX, bI = c4.get("a e. %s" % XTn("n", UTt)), c4.get("b e. %s" % INB("a", UTt))
    xe = c4.st("syl", [c4.get("t e. { ( a KCons b ) }"), p.st("elsni", [], "( t e. { ( a KCons b ) } -> t = ( a KCons b ) )")], "t = ( a KCons b )")
    nO4, sB4, sZ4, kpsn4 = L4(nO, "n e. _om"), L4(sB, "%s e. KEx" % BJ), L4(sZ, "Z e. %s" % D2), L4(kpsn, KPS(BJ, "n"))
    aD = c4.st("simpld", [kxtsh_q(p, c4, BJ, sB4, "Z", sZ4, "n", nO4, kpsn4, UTt, L4(uT, "%s e. %s" % (UTt, D3)), "a", aX)], "a e. %s" % D2)
    bL = c4.st("syl", [bI, p.st("elinel2", [], "( b e. %s -> b e. LW )" % INB("a", UTt))], "b e. LW")
    ihA = rsp_at(p, c4, "x", "a", XTn("n", UTt), lambda x: FB_("n", x), L4(ihn, BODY("n")), aX)
    FA = FLn("n", "a")
    fa = c4.st("simpld", [ihA], "%s e. %s" % (FA, XTn("n", "U")))
    za = c4.st("simprd", [ihA], "%s = a" % ZRn("n", FA))
    fD = c4.st("simpld", [kxtsh_q(p, c4, BJ, sB4, "Z", sZ4, "n", nO4, kpsn4, "U", L4(sU, "U e. %s" % D3), FA, fa)], "%s e. %s" % (FA, D2))
    YFa = "if ( n e. %s , ( C ` n ) , b )" % RPJ
    mF = {"g": "a", "Y": "b"}
    KFC_H = (("g e. %s" % D2, "Y e. LW"), "n e. _om")
    KFC_C = "%s = ( %s KCons %s )" % (FLn("suc n", "( g KCons Y )"), FLn("n", "g"), YF)
    EL = "( %s KCons %s )" % (FA, YFa)
    assert tinst(KFC_C, mF) == "%s = %s" % (FLn("suc n", "( a KCons b )"), EL)
    kfa = kasm.apply(p, c4, "kfilcons", tinst(KFC_H, mF), tinst(KFC_C, mF), {"a e. %s" % D2: aD, "b e. LW": bL, "n e. _om": nO4})
    zc = c4.st("syl", [xe, p.st("!cong", [], "( t = ( a KCons b ) -> %s = %s )" % (FLn("suc n", "t"), FLn("suc n", "( a KCons b )")))], "%s = %s" % (FLn("suc n", "t"), FLn("suc n", "( a KCons b )")))
    fe = c4.st("eqtrd", [zc, kfa], "%s = %s" % (FLn("suc n", "t"), EL))
    # the filled new value lies in the domain at U
    INT = INB(FA, "U")
    TH = "%s e. %s" % (YFa, INT)
    h1 = p.st("eleq1", [], "( ( C ` n ) = %s -> ( ( C ` n ) e. %s <-> %s ) )" % (YFa, INT, TH))
    h2 = p.st("eleq1", [], "( b = %s -> ( b e. %s <-> %s ) )" % (YFa, INT, TH))
    c5 = Ctx(p, (c4.t, "n e. %s" % RPJ))
    L5 = lambda lab, st: up(p, lab, st, [c4.H, c5.H])
    nR = c5.get("n e. %s" % RPJ)
    CRB = lambda gg: "( C ` n ) e. ( %s i^i LW )" % KI(DM("D", "J", "n"), W("S", gg, "U"))
    s1 = rsp_at(p, c5, "i", "n", RPJ, lambda i: "A. g e. %s ( C ` %s ) e. ( %s i^i LW )" % (XTn(i, "U"), i, KI(DM("D", "J", i), W("S", "g", "U"))), up(p, L4(cr, CR), CR, [c4.H, c5.H]), nR)
    h3 = rsp_at(p, c5, "g", FA, XTn("n", "U"), CRB, s1, L5(fa, "%s e. %s" % (FA, XTn("n", "U"))))
    c6 = Ctx(p, (c4.t, "-. n e. %s" % RPJ))
    L6 = lambda lab, st: up(p, lab, st, [c4.H, c6.H])
    SNB = lambda i: "( -. %s e. %s -> A. g e. %s %s = %s )" % (i, RPJ, XTn(i, "U"), KI(DM("D", "J", i), W("S", "g", "U")), KI(DM("D", "J", i), W("S", ZRn(i, "g"), UTt)))
    t1 = rsp_at(p, c6, "i", "n", fJ, SNB, up(p, L4(snr, SNR), SNR, [c4.H, c6.H]), up(p, L4(nf_, "n e. %s" % fJ), "n e. %s" % fJ, [c4.H, c6.H]))
    t2 = c6.st("mpd", [c6.get("-. n e. %s" % RPJ), t1], "A. g e. %s %s = %s" % (XTn("n", "U"), KI(DM("D", "J", "n"), W("S", "g", "U")), KI(DM("D", "J", "n"), W("S", ZRn("n", "g"), UTt))))
    KU = KI(DM("D", "J", "n"), W("S", FA, "U"))
    KT0 = KI(DM("D", "J", "n"), W("S", ZRn("n", FA), UTt))
    KTa = KI(DM("D", "J", "n"), W("S", "a", UTt))
    t3 = rsp_at(p, c6, "g", FA, XTn("n", "U"), lambda gg: "%s = %s" % (KI(DM("D", "J", "n"), W("S", gg, "U")), KI(DM("D", "J", "n"), W("S", ZRn("n", gg), UTt))), t2, L6(fa, "%s e. %s" % (FA, XTn("n", "U"))))
    t4 = c6.st("syl", [L6(za, "%s = a" % ZRn("n", FA)), p.st("!cong", [], "( %s = a -> %s = %s )" % (ZRn("n", FA), KT0, KTa))], "%s = %s" % (KT0, KTa))
    kua = c6.st("eqtrd", [t3, t4], "%s = %s" % (KU, KTa))
    b1_ = c6.st("syl", [L6(bI, "b e. %s" % INB("a", UTt)), p.st("elinel1", [], "( b e. %s -> b e. %s )" % (INB("a", UTt), KTa))], "b e. %s" % KTa)
    h4 = c6.st("elind", [c6.st("eleqtrrd", [b1_, kua], "b e. %s" % KU), L6(bL, "b e. LW")], "b e. %s" % INT)
    yin = p.st("ifbothda", [h1, h2, h3, h4], "( %s -> %s )" % (c4.H, TH))
    # so the filled valuation is reached at U
    m0 = c4.st("mpi", [p.st("ovex", [], "%s e. _V" % EL), c4.st("a1i", [p.st("snidg", [], "( %s e. _V -> %s e. { %s } )" % (EL, EL, EL))], "( %s e. _V -> %s e. { %s } )" % (EL, EL, EL))], "%s e. { %s }" % (EL, EL))
    m1 = c4.st("syl2anc", [yin, m0, p.st("rspcev", [p.st("!cong", [], "( w = %s -> ( %s e. { ( %s KCons w ) } <-> %s e. { %s } ) )" % (YFa, EL, FA, EL, EL))],
                                         "( ( %s e. %s /\\ %s e. { %s } ) -> E. w e. %s %s e. { ( %s KCons w ) } )" % (YFa, INT, EL, EL, INT, EL, FA))],
               "E. w e. %s %s e. { ( %s KCons w ) }" % (INT, EL, FA))
    INE = INB("e", "U")
    m2 = c4.st("syl2anc", [fa, m1, p.st("rspcev", [p.st("!cong", [], "( e = %s -> ( E. w e. %s %s e. { ( e KCons w ) } <-> E. w e. %s %s e. { ( %s KCons w ) } ) )" % (FA, INE, EL, INT, EL, FA))],
                                         "( ( %s e. %s /\\ E. w e. %s %s e. { ( %s KCons w ) } ) -> E. e e. %s E. w e. %s %s e. { ( e KCons w ) } )" % (FA, XTn("n", "U"), INT, EL, FA, XTn("n", "U"), INE, EL))],
               "E. e e. %s E. w e. %s %s e. { ( e KCons w ) }" % (XTn("n", "U"), INE, EL))
    m3 = c4.st("sylibr", [m2, p.st("rexbii", [p.st("eliun", [], "( %s e. U_ w e. %s { ( e KCons w ) } <-> E. w e. %s %s e. { ( e KCons w ) } )" % (EL, INE, INE, EL))],
                                   "( E. e e. %s %s e. U_ w e. %s { ( e KCons w ) } <-> E. e e. %s E. w e. %s %s e. { ( e KCons w ) } )" % (XTn("n", "U"), EL, INE, XTn("n", "U"), INE, EL))],
               "E. e e. %s %s e. U_ w e. %s { ( e KCons w ) }" % (XTn("n", "U"), EL, INE))
    m4 = c4.st("sylibr", [m3, p.st("eliun", [], "( %s e. %s <-> E. e e. %s %s e. U_ w e. %s { ( e KCons w ) } )" % (EL, XSN("U", "e", "w"), XTn("n", "U"), EL, INE))], "%s e. %s" % (EL, XSN("U", "e", "w")))
    m5 = c4.st("eleqtrrd", [m4, L4(snU, "%s = %s" % (XTn("suc n", "U"), XSN("U", "e", "w")))], "%s e. %s" % (EL, XTn("suc n", "U")))
    mem = c4.st("eqeltrd", [fe, m5], "%s e. %s" % (FLn("suc n", "t"), XTn("suc n", "U")))
    # blanking gives t back
    IFZ = "if ( n e. %s , (/) , %s )" % (RPJ, YFa)
    yL = c4.st("elin2d", [yin], "%s e. LW" % YFa)
    # kzrcons has the valuation as a set variable: generalize, then specialize to the filled valuation
    PHg = lambda gg: "%s = ( %s KCons %s )" % (ZRn("suc n", "( %s KCons %s )" % (gg, YFa)), ZRn("n", gg), IFZ)
    kz0 = p.st("kzrcons", [], "( ( ( g e. %s /\\ %s e. LW ) /\\ n e. _om ) -> %s )" % (D2, YFa, PHg("g")))
    kz1 = p.st("exp31", [kz0], "( g e. %s -> ( %s e. LW -> ( n e. _om -> %s ) ) )" % (D2, YFa, PHg("g")))
    kz2 = p.st("com3l", [kz1], "( %s e. LW -> ( n e. _om -> ( g e. %s -> %s ) ) )" % (YFa, D2, PHg("g")))
    kz3 = p.st("imp", [kz2], "( ( %s e. LW /\\ n e. _om ) -> ( g e. %s -> %s ) )" % (YFa, D2, PHg("g")))
    kz4 = p.st("ralrimiv", [kz3], "( ( %s e. LW /\\ n e. _om ) -> A. g e. %s %s )" % (YFa, D2, PHg("g")))
    kal = c4.st("syl", [c4.st("jca", [yL, nO4], "( %s e. LW /\\ n e. _om )" % YFa), kz4], "A. g e. %s %s" % (D2, PHg("g")))
    kz = rsp_at(p, c4, "g", FA, D2, PHg, kal, fD)
    assert PHg(FA) == "%s = ( %s KCons %s )" % (ZRn("suc n", EL), ZRn("n", FA), IFZ)
    z0_ = c4.st("syl", [fe, p.st("!cong", [], "( %s = %s -> %s = %s )" % (FLn("suc n", "t"), EL, ZRn("suc n", FLn("suc n", "t")), ZRn("suc n", EL)))], "%s = %s" % (ZRn("suc n", FLn("suc n", "t")), ZRn("suc n", EL)))
    za2 = c4.st("oveq1d", [za], "( %s KCons %s ) = ( a KCons %s )" % (ZRn("n", FA), IFZ, IFZ))
    # the blanked new value is b
    d5 = Ctx(p, (c4.t, "n e. %s" % RPJ))
    M5 = lambda lab, st: up(p, lab, st, [c4.H, d5.H])
    i5 = d5.st("iftrued", [d5.get("n e. %s" % RPJ)], "%s = (/)" % IFZ)
    SRB = lambda gg: "%s C_ 1o" % KI(DM("D", "J", "n"), W("S", gg, UTt))
    q1 = rsp_at(p, d5, "i", "n", RPJ, lambda i: "A. g e. %s %s C_ 1o" % (XTn(i, UTt), KI(DM("D", "J", i), W("S", "g", UTt))), up(p, L4(sr1, SR1), SR1, [c4.H, d5.H]), d5.get("n e. %s" % RPJ))
    q2 = rsp_at(p, d5, "g", "a", XTn("n", UTt), SRB, q1, M5(aX, "a e. %s" % XTn("n", UTt)))
    b5 = d5.st("sseldd", [q2, d5.st("syl", [M5(bI, "b e. %s" % INB("a", UTt)), p.st("elinel1", [], "( b e. %s -> b e. %s )" % (INB("a", UTt), KTa))], "b e. %s" % KTa)], "b e. 1o")
    b0 = d5.st("sylib", [b5, p.st("el1o", [], "( b e. 1o <-> b = (/) )")], "b = (/)")
    ib5 = d5.st("eqtr4d", [i5, b0], "%s = b" % IFZ)
    d6 = Ctx(p, (c4.t, "-. n e. %s" % RPJ))
    nr6 = d6.get("-. n e. %s" % RPJ)
    ib6 = d6.st("eqtrd", [d6.st("iffalsed", [nr6], "%s = %s" % (IFZ, YFa)), d6.st("iffalsed", [nr6], "%s = b" % YFa)], "%s = b" % IFZ)
    ib = p.st("pm2.61dan", [ib5, ib6], "( %s -> %s = b )" % (c4.H, IFZ))
    zab = c4.st("oveq2d", [ib], "( a KCons %s ) = ( a KCons b )" % IFZ)
    zz = c4.st("eqtr4d", [c4.st("eqtrd", [c4.st("eqtrd", [c4.st("eqtrd", [z0_, kz], "%s = ( %s KCons %s )" % (ZRn("suc n", FLn("suc n", "t")), ZRn("n", FA), IFZ)), za2],
                                                         "%s = ( a KCons %s )" % (ZRn("suc n", FLn("suc n", "t")), IFZ)), zab], "%s = ( a KCons b )" % ZRn("suc n", FLn("suc n", "t"))), xe],
               "%s = t" % ZRn("suc n", FLn("suc n", "t")))
    gl = c4.st("jca", [mem, zz], GOAL)
    rl = p.st("rexlimdvva", [p.st("ex", [gl], "( %s -> ( t e. { ( a KCons b ) } -> %s ) )" % (tstr(c4t0), GOAL))], "( %s -> ( E. a e. %s E. b e. %s t e. { ( a KCons b ) } -> %s ) )" % (c3.H, XTn("n", UTt), INB("a", UTt), GOAL))
    g3_ = c3.st("mpd", [x3, rl], GOAL)
    BT = "A. t e. %s %s" % (XTn("suc n", UTt), GOAL)
    at = p.st("ralrimiva", [g3_], "( %s -> %s )" % (cS.H, BT))
    ax = cS.st("sylib", [at, p.st("cbvralvw", [p.st("!cong", [], "( t = x -> ( %s <-> %s ) )" % (GOAL, FB_("suc n", "x")))], "( %s <-> %s )" % (BT, BODY("suc n")))], BODY("suc n"))
    e1 = p.st("ex", [ax], "( %s -> ( suc n C_ %s -> %s ) )" % (tstr((("n e. _om", PH("n")), KZRR_H)), fJ, BODY("suc n")))
    e2 = p.st("ex", [e1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    e3 = p.st("ex", [e2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    ind = p.st("finds", [cg("(/)"), cg("n"), cg("suc n"), cg(fJ), base, e3], "( %s e. _om -> %s )" % (fJ, PH(fJ)))
    cF = Ctx(p, KZRR_H)
    pf = cF.st("mpd", [cF.get("%s e. _om" % fJ), cF.st("a1i", [ind], "( %s e. _om -> %s )" % (fJ, PH(fJ)))], PH(fJ))
    pf2 = cF.st("mpd", [kasm.build(p, cF, KZRR_H, {}), pf], "( %s C_ %s -> %s )" % (fJ, fJ, BODY(fJ)))
    cF.st("mpi", [p.st("ssid", [], "%s C_ %s" % (fJ, fJ)), pf2], BODY(fJ))
    p.done()


if __name__ == "__main__":
    gen_kfilcons()
    gen_kzrxtr()
    open("k93g.msrc", "w").write("\n".join(kh.L) + "\n")
