#!/usr/bin/env python3
"""Step 4c, M3 (k40, fifth part), ported from k24e-k24g: the coherent trees
of a mutual block are trees and are closed under the constructor of the
W-type when each child has the root its branch asks ( kmcoss , kmcocl );
blanking the recursive positions ( kmzrcons , kmzrxt ); the valuation of a
label ( kmvqeq ).  Writes k40e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from k13b import D1, D2, D3, KI, W, KPS, up
from k13c import ral_intro, rsp_at
from k24a import KXT, KSB
from k24b import kxtsh_q
from k40a import (mpr, Bo, DM, MUT as UT, MRP as RP, MLB as LB, MBR as BR, MRX as RX, MCX as CX, MWT as WT, MCO as CO, MCObody as CObody,
                  MCLO as CLO, MVQ as VQ)
from k24a import ROOT
from k40c import KVQXT_H, G3, LBX, ut_d3, g3_at

Dq = mpr("D")
Mm, fo = Dq["M"], Dq["f"]


HC = ("S e. %s" % D1, "T e. %s" % D3, "D e. _V")


LBt, BRt, WTt, COt = LB("D", "S", "T", "Z"), BR("D", "S", "T", "Z"), WT("D", "S", "T", "Z"), CO("D", "S", "T", "Z")


cob = CObody("D", "S", "T", "Z")


BX = "( %s \" { X } )" % BRt


MK = "( X LWm LamL y e. %s ( F ` y ) )" % BX


COH = "A. b e. %s %s = %s" % (BX, RX("D", "S", "T", "Z", ROOT("( F ` b )")), CX("D", "S", "T", "Z", "<. X , b >."))


def co_val(p, c):
    g = c.get
    return c.st("syl22anc", [g("D e. _V"), c.st("elexd", [g("S e. %s" % D1)], "S e. _V"), c.st("elexd", [g("T e. %s" % D3)], "T e. _V"), c.st("elexd", [g("Z e. %s" % D2)], "Z e. _V"),
                             p.st("kmcoval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V ) ) -> %s = %s )" % (COt, cob))], "%s = %s" % (COt, cob))


def gen_kmcoss():
    p = P("kmcoss", "The coherent trees are trees.")
    c = Ctx(p, (HC, "Z e. %s" % D2))
    cv = co_val(p, c)
    c.st("eqsstrd", [cv, c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (cob, WTt))], "%s C_ %s" % (cob, WTt))], "%s C_ %s" % (COt, WTt))
    p.done()


def gen_kmcocl():
    p = P("kmcocl", "The coherent trees are closed under the constructor of the W-type when each child's root index values are those its branch asks.")
    c = Ctx(p, (HC, ("Z e. %s" % D2, "X e. %s" % LBt), ("F e. ( %s ^m %s )" % (COt, BX), COH)))
    g = c.get
    cv = co_val(p, c)
    css = c.st("eqsstrd", [cv, c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (cob, WTt))], "%s C_ %s" % (cob, WTt))], "%s C_ %s" % (COt, WTt))
    fw = c.st("sseldd", [c.st("syl2anc", [c.st("a1i", [p.st("ovex", [], "%s e. _V" % WTt)], "%s e. _V" % WTt), css,
                                          p.st("mapss", [], "( ( %s e. _V /\\ %s C_ %s ) -> ( %s ^m %s ) C_ ( %s ^m %s ) )" % (WTt, COt, WTt, COt, BX, WTt, BX))],
                                  "( %s ^m %s ) C_ ( %s ^m %s )" % (COt, BX, WTt, BX)), g("F e. ( %s ^m %s )" % (COt, BX))], "F e. ( %s ^m %s )" % (WTt, BX))
    MKb = lambda b, t: "( %s LWm LamL y e. ( %s \" { %s } ) ( %s ` y ) )" % (b, BRt, b, t)
    l0 = p.st("lwtcl", [p.st("fvex", [], "%s e. _V" % LBt), p.st("fvex", [], "%s e. _V" % BRt)],
              "( ( b e. %s /\\ t e. ( %s ^m ( %s \" { b } ) ) ) -> %s e. %s )" % (LBt, WTt, BRt, MKb("b", "t"), WTt))
    l1 = p.st("rgen2", [l0], "A. b e. %s A. t e. ( %s ^m ( %s \" { b } ) ) %s e. %s" % (LBt, WTt, BRt, MKb("b", "t"), WTt))
    l2 = c.st("syl", [g("X e. %s" % LBt), p.st("rspcv", [p.st("!cong", [], "( b = X -> ( A. t e. ( %s ^m ( %s \" { b } ) ) %s e. %s <-> A. t e. ( %s ^m %s ) %s e. %s ) )" % (WTt, BRt, MKb("b", "t"), WTt, WTt, BX, MKb("X", "t"), WTt))],
                                                      "( X e. %s -> ( A. b e. %s A. t e. ( %s ^m ( %s \" { b } ) ) %s e. %s -> A. t e. ( %s ^m %s ) %s e. %s ) )" % (LBt, LBt, WTt, BRt, MKb("b", "t"), WTt, WTt, BX, MKb("X", "t"), WTt))],
              "( A. b e. %s A. t e. ( %s ^m ( %s \" { b } ) ) %s e. %s -> A. t e. ( %s ^m %s ) %s e. %s )" % (LBt, WTt, BRt, MKb("b", "t"), WTt, WTt, BX, MKb("X", "t"), WTt))
    l3 = c.st("mpi", [l1, l2], "A. t e. ( %s ^m %s ) %s e. %s" % (WTt, BX, MKb("X", "t"), WTt))
    mw = c.st("syl", [fw, p.st("rspcv", [p.st("!cong", [], "( t = F -> ( %s e. %s <-> %s e. %s ) )" % (MKb("X", "t"), WTt, MK, WTt))],
                                 "( F e. ( %s ^m %s ) -> ( A. t e. ( %s ^m %s ) %s e. %s -> %s e. %s ) )" % (WTt, BX, WTt, BX, MKb("X", "t"), WTt, MK, WTt))],
              "( A. t e. ( %s ^m %s ) %s e. %s -> %s e. %s )" % (WTt, BX, MKb("X", "t"), WTt, MK, WTt))
    mw = c.st("mpd", [l3, mw], "%s e. %s" % (MK, WTt))
    # every closed subset contains it
    c2 = Ctx(p, ((c.t, "u e. ~P %s" % WTt), CLO("D", "S", "T", "Z", "u")))
    ch2 = [c.H, tstr((c.t, "u e. ~P %s" % WTt)), c2.H]
    L = lambda lab, st: up(p, lab, st, ch2)
    # KCo C_ u
    c3 = Ctx(p, (c2.t, "w e. %s" % COt))
    ch3 = ch2 + [c3.H]
    wr = c3.st("eleqtrd", [c3.get("w e. %s" % COt), up(p, cv, "%s = %s" % (COt, cob), ch3)], "w e. %s" % cob)
    ALLu = lambda t: "A. u e. ~P %s ( %s -> %s e. u )" % (WTt, CLO("D", "S", "T", "Z", "u"), t)
    wa = c3.st("simprd", [c3.st("sylib", [wr, p.st("elrab", [p.st("!cong", [], "( t = w -> ( %s <-> %s ) )" % (ALLu("t"), ALLu("w")))],
                                                    "( w e. %s <-> ( w e. %s /\\ %s ) )" % (cob, WTt, ALLu("w")))], "( w e. %s /\\ %s )" % (WTt, ALLu("w")))], ALLu("w"))
    wu = c3.st("mpd", [c3.get(CLO("D", "S", "T", "Z", "u")), c3.st("mpd", [c3.get("u e. ~P %s" % WTt), c3.st("syl", [wa, p.st("rsp", [], "( %s -> ( u e. ~P %s -> ( %s -> w e. u ) ) )" % (ALLu("w"), WTt, CLO("D", "S", "T", "Z", "u")))],
                                                                                                     "( u e. ~P %s -> ( %s -> w e. u ) )" % (WTt, CLO("D", "S", "T", "Z", "u")))], "( %s -> w e. u )" % CLO("D", "S", "T", "Z", "u"))], "w e. u")
    cu = p.st("ex", [wu], "( %s -> ( w e. %s -> w e. u ) )" % (c2.H, COt))
    cus = p.st("ssrdv", [cu], "( %s -> %s C_ u )" % (c2.H, COt))
    fu = c2.st("sseldd", [c2.st("syl2anc", [c2.st("a1i", [p.st("vex", [], "u e. _V")], "u e. _V"), cus,
                                            p.st("mapss", [], "( ( u e. _V /\\ %s C_ u ) -> ( %s ^m %s ) C_ ( u ^m %s ) )" % (COt, COt, BX, BX))],
                                    "( %s ^m %s ) C_ ( u ^m %s )" % (COt, BX, BX)), L(g("F e. ( %s ^m %s )" % (COt, BX)), "F e. ( %s ^m %s )" % (COt, BX))], "F e. ( u ^m %s )" % BX)
    BA = lambda a: "( %s \" { %s } )" % (BRt, a)
    COHg = lambda a, gg: "A. b e. %s %s = %s" % (BA(a), RX("D", "S", "T", "Z", ROOT("( %s ` b )" % gg)), CX("D", "S", "T", "Z", "<. %s , b >." % a))
    MKg = lambda a, gg: "( %s LWm LamL y e. %s ( %s ` y ) )" % (a, BA(a), gg)
    BODY = lambda a, gg: "( %s -> %s e. u )" % (COHg(a, gg), MKg(a, gg))
    assert CLO("D", "S", "T", "Z", "u") == "A. a e. %s A. g e. ( u ^m %s ) %s" % (LBt, BA("a"), BODY("a", "g"))
    r1 = c2.st("syl", [L(g("X e. %s" % LBt), "X e. %s" % LBt), p.st("rspcv", [p.st("!cong", [], "( a = X -> ( A. g e. ( u ^m %s ) %s <-> A. g e. ( u ^m %s ) %s ) )" % (BA("a"), BODY("a", "g"), BX, BODY("X", "g")))],
                                                                        "( X e. %s -> ( %s -> A. g e. ( u ^m %s ) %s ) )" % (LBt, CLO("D", "S", "T", "Z", "u"), BX, BODY("X", "g")))],
                       "( %s -> A. g e. ( u ^m %s ) %s )" % (CLO("D", "S", "T", "Z", "u"), BX, BODY("X", "g")))
    r2 = c2.st("mpd", [c2.get(CLO("D", "S", "T", "Z", "u")), r1], "A. g e. ( u ^m %s ) %s" % (BX, BODY("X", "g")))
    r3 = c2.st("syl", [fu, p.st("rspcv", [p.st("!cong", [], "( g = F -> ( %s <-> %s ) )" % (BODY("X", "g"), BODY("X", "F")))],
                                 "( F e. ( u ^m %s ) -> ( A. g e. ( u ^m %s ) %s -> %s ) )" % (BX, BX, BODY("X", "g"), BODY("X", "F")))], "( A. g e. ( u ^m %s ) %s -> %s )" % (BX, BODY("X", "g"), BODY("X", "F")))
    r4 = c2.st("mpd", [r2, r3], BODY("X", "F"))
    assert COHg("X", "F") == COH and MKg("X", "F") == MK
    mu = c2.st("mpd", [L(g(COH), COH), r4], "%s e. u" % MK)
    al = p.st("ralrimiva", [p.st("ex", [mu], "( ( %s /\\ u e. ~P %s ) -> ( %s -> %s e. u ) )" % (c.H, WTt, CLO("D", "S", "T", "Z", "u"), MK))], "( %s -> %s )" % (c.H, ALLu(MK)))
    er = c.st("mpbird", [c.st("jca", [mw, al], "( %s e. %s /\\ %s )" % (MK, WTt, ALLu(MK))),
                         c.st("a1i", [p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (MK, ALLu("t"), ALLu(MK)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (MK, cob, MK, WTt, ALLu(MK)))],
                              "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (MK, cob, MK, WTt, ALLu(MK)))], "%s e. %s" % (MK, cob))
    c.st("eleqtrrd", [er, cv], "%s e. %s" % (MK, COt))
    p.done()


RPJ = RP("D", "J")


fJ = fo("J")


BJ = Bo("D", "J")


UTt = UT("D", "T")


def ZRn(n, g):
    return "( v e. _om |-> if ( ( v e. %s /\\ %s e. %s ) , (/) , ( %s ` v ) ) )" % (n, KSB(n, "suc v"), RPJ, g)


YP = "if ( n e. %s , (/) , Y )" % RPJ


def gen_kmzrcons():
    p = P("kmzrcons", "Blanking the recursive positions among the first ` n + 1 ` values of an extended valuation is extending the blanked valuation by the blanked new value.")
    c = Ctx(p, (("g e. %s" % D2, "Y e. LW"), "n e. _om"))
    g = c.get
    gD, yL, nO = g("g e. %s" % D2), g("Y e. LW"), g("n e. _om")
    Zn = ZRn("n", "g")
    GY = "( g KCons Y )"
    LB_ = lambda v: "if ( ( %s e. suc n /\\ %s e. %s ) , (/) , ( %s ` %s ) )" % (v, KSB("suc n", "suc %s" % v), RPJ, GY, v)
    RB_ = lambda v: "if ( %s = (/) , %s , ( %s ` U. %s ) )" % (v, YP, Zn, v)
    RJ = "( j e. _om |-> if ( j = (/) , %s , ( %s ` U. j ) ) )" % (YP, Zn)
    RV = "( v e. _om |-> %s )" % RB_("v")
    # RHS as a map
    zV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % Zn)], "%s e. _V" % Zn)
    yV = c.st("ifcld", [c.st("a1i", [p.st("0ex", [], "(/) e. _V")], "(/) e. _V"), c.st("elexd", [yL], "Y e. _V")], "%s e. _V" % YP)
    kv = c.st("syl3anc", [zV, yV, c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % RJ)], "%s e. _V" % RJ),
                          p.st("ovmpog", [p.st("!cong", [], "( f = %s -> ( j e. _om |-> if ( j = (/) , y , ( f ` U. j ) ) ) = ( j e. _om |-> if ( j = (/) , y , ( %s ` U. j ) ) ) )" % (Zn, Zn)),
                                          p.st("!cong", [], "( y = %s -> ( j e. _om |-> if ( j = (/) , y , ( %s ` U. j ) ) ) = %s )" % (YP, Zn, RJ)),
                                          p.st("df-kcons", [], "KCons = ( f e. _V , y e. _V |-> ( j e. _om |-> if ( j = (/) , y , ( f ` U. j ) ) ) )")],
                               "( ( %s e. _V /\\ %s e. _V /\\ %s e. _V ) -> ( %s KCons %s ) = %s )" % (Zn, YP, RJ, Zn, YP, RJ))], "( %s KCons %s ) = %s" % (Zn, YP, RJ))
    rv = kv
    # pointwise
    c2 = Ctx(p, (c.t, "j e. _om"))
    ch2 = [c.H, c2.H]
    L = lambda lab, st: up(p, lab, st, ch2)
    vO = c2.get("j e. _om")
    # case v = (/)
    c3 = Ctx(p, (c2.t, "j = (/)"))
    ch3 = ch2 + [c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    ve = c3.get("j = (/)")
    r0 = c3.st("syl", [ve, p.st("iftrue", [], "( j = (/) -> %s = %s )" % (RB_("j"), YP))], "%s = %s" % (RB_("j"), YP))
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
    i1 = c3.st("ifbid", [b3], "%s = if ( n e. %s , (/) , ( %s ` (/) ) )" % (LB_("(/)"), RPJ, GY))
    i2 = c3.st("ifeq2d", [c0], "if ( n e. %s , (/) , ( %s ` (/) ) ) = %s" % (RPJ, GY, YP))
    lz = c3.st("eqtrd", [c3.st("eqtrd", [l0, i1], "%s = if ( n e. %s , (/) , ( %s ` (/) ) )" % (LB_("j"), RPJ, GY)), i2], "%s = %s" % (LB_("j"), YP))
    caseA = c3.st("eqtr4d", [lz, r0], "%s = %s" % (LB_("j"), RB_("j")))
    # case v =/= (/)
    c4 = Ctx(p, (c2.t, "-. j = (/)"))
    ch4 = ch2 + [c4.H]
    L4 = lambda lab, st: up(p, lab, st, ch4)
    vn = c4.st("neqned", [c4.get("-. j = (/)")], "j =/= (/)")
    v4 = up(p, vO, "j e. _om", [c2.H, c4.H])
    wO = c4.st("syl2anc", [v4, vn, p.st("nnunicl", [], "( ( j e. _om /\\ j =/= (/) ) -> U. j e. _om )")], "U. j e. _om")
    sv = c4.st("syl2anc", [v4, vn, p.st("kusucuni", [], "( ( j e. _om /\\ j =/= (/) ) -> suc U. j = j )")], "suc U. j = j")
    r1 = c4.st("syl", [c4.get("-. j = (/)"), p.st("iffalse", [], "( -. j = (/) -> %s = ( %s ` U. j ) )" % (RB_("j"), Zn))], "%s = ( %s ` U. j )" % (RB_("j"), Zn))
    ZB = lambda w: "if ( ( %s e. n /\\ %s e. %s ) , (/) , ( g ` %s ) )" % (w, KSB("n", "suc %s" % w), RPJ, w)
    r2 = c4.st("syl", [wO, p.st("fvmpt", [p.st("!cong", [], "( v = U. j -> if ( ( v e. n /\\ %s e. %s ) , (/) , ( g ` v ) ) = %s )" % (KSB("n", "suc v"), RPJ, ZB("U. j"))),
                                         p.st("eqid", [], "%s = %s" % (Zn, Zn)), p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("fvex", [], "( g ` U. j ) e. _V")], "%s e. _V" % ZB("U. j"))],
                                  "( U. j e. _om -> ( %s ` U. j ) = %s )" % (Zn, ZB("U. j")))], "( %s ` U. j ) = %s" % (Zn, ZB("U. j")))
    l1 = c4.st("syl3anc", [L4(gD, "g e. %s" % D2), L4(yL, "Y e. LW"), c4.st("jca", [v4, vn], "( j e. _om /\\ j =/= (/) )"),
                           p.st("kconsvn", [], "( ( g e. %s /\\ Y e. LW /\\ ( j e. _om /\\ j =/= (/) ) ) -> ( %s ` j ) = ( g ` U. j ) )" % (D2, GY))], "( %s ` j ) = ( g ` U. j )" % GY)
    on = c4.st("syl", [L4(nO, "n e. _om"), p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
    e1a = c4.st("syl", [on, p.st("ordsucelsuc", [], "( Ord n -> ( U. j e. n <-> suc U. j e. suc n ) )")], "( U. j e. n <-> suc U. j e. suc n )")
    e1b = c4.st("eleq1d", [sv], "( suc U. j e. suc n <-> j e. suc n )")
    e1 = c4.st("bitr2d", [e1a, e1b], "( j e. suc n <-> U. j e. n )")
    c5 = Ctx(p, (c4.t, "U. j e. n"))
    ch5 = ch4 + [c5.H]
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
    j1 = c4.st("ifbid", [cb], "%s = if ( ( U. j e. n /\\ %s e. %s ) , (/) , ( %s ` j ) )" % (LB_("j"), KSB("n", "suc U. j"), RPJ, GY))
    j2 = c4.st("ifeq2d", [l1], "if ( ( U. j e. n /\\ %s e. %s ) , (/) , ( %s ` j ) ) = %s" % (KSB("n", "suc U. j"), RPJ, GY, ZB("U. j")))
    caseB = c4.st("eqtr4d", [c4.st("eqtrd", [j1, j2], "%s = %s" % (LB_("j"), ZB("U. j"))), c4.st("eqtrd", [r1, r2], "%s = %s" % (RB_("j"), ZB("U. j")))], "%s = %s" % (LB_("j"), RB_("j")))
    pw = p.st("pm2.61dan", [caseA, caseB], "( %s -> %s = %s )" % (c2.H, LB_("j"), RB_("j")))
    me = p.st("mpteq2dva", [pw], "( %s -> ( j e. _om |-> %s ) = %s )" % (c.H, LB_("j"), RJ))
    cbl = p.st("cbvmptv", [p.st("!cong", [], "( v = j -> %s = %s )" % (LB_("v"), LB_("j")))], "%s = ( j e. _om |-> %s )" % (ZRn("suc n", GY), LB_("j")))
    c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cbl], "%s = ( j e. _om |-> %s )" % (ZRn("suc n", GY), LB_("j"))), me], "%s = %s" % (ZRn("suc n", GY), RJ)), rv], "%s = ( %s KCons %s )" % (ZRn("suc n", GY), Zn, YP))
    p.done()


SNR = "A. i e. %s ( -. i e. %s -> A. g e. %s %s = %s )" % (fJ, RPJ, KXT(BJ, "i", "S", "Z", "U"), KI(DM("D", "J", "i"), W("S", "g", "U")), KI(DM("D", "J", "i"), W("S", ZRn("i", "g"), UTt)))


SRC = "A. i e. %s A. g e. %s (/) e. %s" % (RPJ, KXT(BJ, "i", "S", "Z", "U"), KI(DM("D", "J", "i"), W("S", ZRn("i", "g"), UTt)))


KZR_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3), ("D e. _V", "Z e. %s" % D2, "%s e. %s" % (UTt, D3)), (("%s e. KEx" % BJ, "%s e. _om" % fJ, KPS(BJ, fJ)), SNR, SRC))


def XTn(n, T):
    return KXT(BJ, n, "S", "Z", T)


def gen_kmzrxt():
    p = P("kmzrxt", "A valuation reached through the fields of a constructor at constant values ` U ` , with ` (/) ` at the recursive positions, is reached at ` KUt ` , when the non-recursive domains take the same values there and the recursive domains contain ` (/) ` .")
    H = tstr(KZR_H)
    BODY = lambda m: "A. x e. %s %s e. %s" % (XTn(m, "U"), ZRn(m, "x"), XTn(m, UTt))
    PH = lambda m: "( %s -> ( %s C_ %s -> %s ) )" % (H, m, fJ, BODY(m))
    cg = lambda v: p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v)))
    # base
    c0 = Ctx(p, KZR_H)
    g0 = c0.get
    sS, sU, sZ, uT, sB = g0("S e. %s" % D1), g0("U e. %s" % D3), g0("Z e. %s" % D2), g0("%s e. %s" % (UTt, D3)), g0("%s e. KEx" % BJ)
    k0 = lambda T, Tl: c0.st("syl2anc", [c0.st("3jca", [sS, sZ, Tl], "( S e. %s /\\ Z e. %s /\\ %s e. %s )" % (D1, D2, T, D3)), sB,
                                         p.st("kxt0r", [], "( ( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ %s e. KEx ) -> %s = { Z } )" % (D1, D2, T, D3, BJ, XTn("(/)", T)))], "%s = { Z }" % XTn("(/)", T))
    xu, xt = k0("U", sU), k0(UTt, uT)
    c1 = Ctx(p, (c0.t, "x e. %s" % XTn("(/)", "U")))
    ch1 = [c0.H, c1.H]
    L1 = lambda lab, st: up(p, lab, st, ch1)
    xz = c1.st("syl", [c1.st("eleqtrd", [c1.get("x e. %s" % XTn("(/)", "U")), L1(xu, "%s = { Z }" % XTn("(/)", "U"))], "x e. { Z }"), p.st("elsni", [], "( x e. { Z } -> x = Z )")], "x = Z")
    # ZRn ( (/) , Z ) = Z
    c2 = Ctx(p, (c1.t, "v e. _om"))
    CND0 = "( v e. (/) /\\ %s e. %s )" % (KSB("(/)", "suc v"), RPJ)
    ni = p.st("intnanr", [p.st("noel", [], "-. v e. (/)")], "-. %s" % CND0)
    nf = p.st("ax-mp", [ni, p.st("iffalse", [], "( -. %s -> if ( %s , (/) , ( Z ` v ) ) = ( Z ` v ) )" % (CND0, CND0))], "if ( %s , (/) , ( Z ` v ) ) = ( Z ` v )" % CND0)
    mz = p.st("mpteq2i", [nf], "%s = ( v e. _om |-> ( Z ` v ) )" % ZRn("(/)", "Z"))
    zf = c1.st("syl", [L1(sZ, "Z e. %s" % D2), p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW")
    zfn = c1.st("syl", [zf, p.st("ffn", [], "( Z : _om --> LW -> Z Fn _om )")], "Z Fn _om")
    ze = c1.st("sylib", [zfn, p.st("dffn5", [], "( Z Fn _om <-> Z = ( v e. _om |-> ( Z ` v ) ) )")], "Z = ( v e. _om |-> ( Z ` v ) )")
    z0 = c1.st("eqtr4d", [c1.st("a1i", [mz], "%s = ( v e. _om |-> ( Z ` v ) )" % ZRn("(/)", "Z")), ze], "%s = Z" % ZRn("(/)", "Z"))
    zx = c1.st("syl", [xz, p.st("!cong", [], "( x = Z -> %s = %s )" % (ZRn("(/)", "x"), ZRn("(/)", "Z")))], "%s = %s" % (ZRn("(/)", "x"), ZRn("(/)", "Z")))
    zs = c1.st("eqtrd", [zx, z0], "%s = Z" % ZRn("(/)", "x"))
    zsn = c1.st("syl", [c1.st("elexd", [L1(sZ, "Z e. %s" % D2)], "Z e. _V"), p.st("snidg", [], "( Z e. _V -> Z e. { Z } )")], "Z e. { Z }")
    zin = c1.st("eqeltrd", [zs, zsn], "%s e. { Z }" % ZRn("(/)", "x"))
    zb = c1.st("eleqtrrd", [zin, L1(xt, "%s = { Z }" % XTn("(/)", UTt))], "%s e. %s" % (ZRn("(/)", "x"), XTn("(/)", UTt)))
    b1 = p.st("ralrimiva", [zb], "( %s -> %s )" % (c0.H, BODY("(/)")))
    base = p.st("a1d", [b1], "( %s -> ( (/) C_ %s -> %s ) )" % (c0.H, fJ, BODY("(/)")))
    # step
    cS = Ctx(p, ((("n e. _om", PH("n")), KZR_H), "suc n C_ %s" % fJ))
    gs = cS.get
    nO, ih, sn = gs("n e. _om"), gs(PH("n")), gs("suc n C_ %s" % fJ)
    sS, sU, sZ, uT, sB, fO, kpf, snr, src = (gs("S e. %s" % D1), gs("U e. %s" % D3), gs("Z e. %s" % D2), gs("%s e. %s" % (UTt, D3)), gs("%s e. KEx" % BJ), gs("%s e. _om" % fJ),
                                             gs(KPS(BJ, fJ)), gs(SNR), gs(SRC))
    hh = kasm.build(p, cS, KZR_H, {})
    nf_ = cS.st("syl", [sn, p.st("ax-mp", [p.st("vex", [], "n e. _V"), p.st("sucssel", [], "( n e. _V -> ( suc n C_ %s -> n e. %s ) )" % (fJ, fJ))], "( suc n C_ %s -> n e. %s )" % (fJ, fJ))], "n e. %s" % fJ)
    nss = cS.st("syl2anc", [cS.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ), nf_, p.st("ordelss", [], "( ( Ord %s /\\ n e. %s ) -> n C_ %s )" % (fJ, fJ, fJ))], "n C_ %s" % fJ)
    ihn = cS.st("mpd", [nss, cS.st("mpd", [hh, ih], "( n C_ %s -> %s )" % (fJ, BODY("n")))], BODY("n"))
    kps1 = cS.st("mpd", [kpf, cS.st("syl", [sn, p.st("ssralv", [], "( suc n C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "suc n")))], "( %s -> %s )" % (KPS(BJ, fJ), KPS(BJ, "suc n")))], KPS(BJ, "suc n"))
    XSN = lambda T, a, b: "U_ %s e. %s U_ %s e. ( %s i^i LW ) { ( %s KCons %s ) }" % (a, XTn("n", T), b, KI(DM("D", "J", "n"), W("S", a, T)), a, b)
    SNC = lambda T, Tl, a, b: cS.st("syl2anc", [cS.st("3jca", [sS, sZ, Tl], "( S e. %s /\\ Z e. %s /\\ %s e. %s )" % (D1, D2, T, D3)), cS.st("3jca", [sB, nO, kps1], "( %s e. KEx /\\ n e. _om /\\ %s )" % (BJ, KPS(BJ, "suc n"))),
                                               p.st("kxtsnoc", [], "( ( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ n e. _om /\\ %s ) ) -> %s = %s )" % (D1, D2, T, D3, BJ, KPS(BJ, "suc n"), XTn("suc n", T), XSN(T, a, b)))],
                                "%s = %s" % (XTn("suc n", T), XSN(T, a, b)))
    snU, snT = SNC("U", sU, "a", "b"), SNC(UTt, uT, "e", "w")
    kpsn = cS.st("syl", [kps1, p.st("ax-mp", [p.st("sssucid", [], "n C_ suc n"), p.st("ssralv", [], "( n C_ suc n -> ( %s -> %s ) )" % (KPS(BJ, "suc n"), KPS(BJ, "n")))],
                                    "( %s -> %s )" % (KPS(BJ, "suc n"), KPS(BJ, "n")))], KPS(BJ, "n"))
    c3 = Ctx(p, (cS.t, "t e. %s" % XTn("suc n", "U")))
    ch3 = [cS.H, c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    x1 = c3.st("eleqtrd", [c3.get("t e. %s" % XTn("suc n", "U")), L3(snU, "%s = %s" % (XTn("suc n", "U"), XSN("U", "a", "b")))], "t e. %s" % XSN("U", "a", "b"))
    INB = lambda a, T="U": "( %s i^i LW )" % KI(DM("D", "J", "n"), W("S", a, T))
    x2 = c3.st("sylib", [x1, p.st("eliun", [], "( t e. %s <-> E. a e. %s t e. U_ b e. %s { ( a KCons b ) } )" % (XSN("U", "a", "b"), XTn("n", "U"), INB("a")))],
               "E. a e. %s t e. U_ b e. %s { ( a KCons b ) }" % (XTn("n", "U"), INB("a")))
    x3 = c3.st("sylib", [x2, p.st("rexbii", [p.st("eliun", [], "( t e. U_ b e. %s { ( a KCons b ) } <-> E. b e. %s t e. { ( a KCons b ) } )" % (INB("a"), INB("a")))],
                                  "( E. a e. %s t e. U_ b e. %s { ( a KCons b ) } <-> E. a e. %s E. b e. %s t e. { ( a KCons b ) } )" % (XTn("n", "U"), INB("a"), XTn("n", "U"), INB("a")))],
               "E. a e. %s E. b e. %s t e. { ( a KCons b ) }" % (XTn("n", "U"), INB("a")))
    GOAL = "%s e. %s" % (ZRn("suc n", "t"), XTn("suc n", UTt))
    c4t0 = (c3.t, ("a e. %s" % XTn("n", "U"), "b e. %s" % INB("a")))
    c4 = Ctx(p, (c4t0, "t e. { ( a KCons b ) }"))
    L4 = lambda lab, st: up(p, lab, st, [cS.H, c3.H, tstr(c4t0), c4.H])
    aX, bI = c4.get("a e. %s" % XTn("n", "U")), c4.get("b e. %s" % INB("a"))
    xe = c4.st("syl", [c4.get("t e. { ( a KCons b ) }"), p.st("elsni", [], "( t e. { ( a KCons b ) } -> t = ( a KCons b ) )")], "t = ( a KCons b )")
    aD = c4.st("simpld", [kxtsh_q(p, c4, BJ, L4(sB, "%s e. KEx" % BJ), "Z", L4(sZ, "Z e. %s" % D2), "n", L4(nO, "n e. _om"), L4(kpsn, KPS(BJ, "n")),
                                  "U", L4(sU, "U e. %s" % D3), "a", aX)], "a e. %s" % D2)
    bL = c4.st("syl", [bI, p.st("elinel2", [], "( b e. %s -> b e. LW )" % INB("a"))], "b e. LW")
    YPb = "if ( n e. %s , (/) , b )" % RPJ
    zc = c4.st("syl", [xe, p.st("!cong", [], "( t = ( a KCons b ) -> %s = %s )" % (ZRn("suc n", "t"), ZRn("suc n", "( a KCons b )")))], "%s = %s" % (ZRn("suc n", "t"), ZRn("suc n", "( a KCons b )")))
    kzc = c4.st("syl", [c4.st("jca", [c4.st("jca", [aD, bL], "( a e. %s /\\ b e. LW )" % D2), L4(nO, "n e. _om")], "( ( a e. %s /\\ b e. LW ) /\\ n e. _om )" % D2),
                        p.st("kmzrcons", [], "( ( ( a e. %s /\\ b e. LW ) /\\ n e. _om ) -> %s = ( %s KCons %s ) )" % (D2, ZRn("suc n", "( a KCons b )"), ZRn("n", "a"), YPb))],
                "%s = ( %s KCons %s )" % (ZRn("suc n", "( a KCons b )"), ZRn("n", "a"), YPb))
    ihA = rsp_at(p, c4, "x", "a", XTn("n", "U"), lambda x: "%s e. %s" % (ZRn("n", x), XTn("n", UTt)), L4(ihn, BODY("n")), aX)
    INT = INB(ZRn("n", "a"), UTt)
    TH = "%s e. %s" % (YPb, INT)
    h1 = p.st("eleq1", [], "( (/) = %s -> ( (/) e. %s <-> %s ) )" % (YPb, INT, TH))
    h2 = p.st("eleq1", [], "( b = %s -> ( b e. %s <-> %s ) )" % (YPb, INT, TH))
    c5 = Ctx(p, (c4.t, "n e. %s" % RPJ))
    L5 = lambda lab, st: up(p, lab, st, [c4.H, c5.H])
    s1 = rsp_at(p, c5, "i", "n", RPJ, lambda i: "A. g e. %s (/) e. %s" % (KXT(BJ, i, "S", "Z", "U"), KI(DM("D", "J", i), W("S", ZRn(i, "g"), UTt))),
                up(p, L4(src, SRC), SRC, [c4.H, c5.H]), c5.get("n e. %s" % RPJ))
    s2 = rsp_at(p, c5, "g", "a", XTn("n", "U"), lambda gg: "(/) e. %s" % KI(DM("D", "J", "n"), W("S", ZRn("n", gg), UTt)), s1, L5(aX, "a e. %s" % XTn("n", "U")))
    h3 = c5.st("elind", [s2, c5.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "(/) e. %s" % INT)
    c6 = Ctx(p, (c4.t, "-. n e. %s" % RPJ))
    L6 = lambda lab, st: up(p, lab, st, [c4.H, c6.H])
    t1 = rsp_at(p, c6, "i", "n", fJ, lambda i: "( -. %s e. %s -> A. g e. %s %s = %s )" % (i, RPJ, KXT(BJ, i, "S", "Z", "U"), KI(DM("D", "J", i), W("S", "g", "U")), KI(DM("D", "J", i), W("S", ZRn(i, "g"), UTt))),
                up(p, L4(snr, SNR), SNR, [c4.H, c6.H]), up(p, L4(nf_, "n e. %s" % fJ), "n e. %s" % fJ, [c4.H, c6.H]))
    t2 = c6.st("mpd", [c6.get("-. n e. %s" % RPJ), t1], "A. g e. %s %s = %s" % (XTn("n", "U"), KI(DM("D", "J", "n"), W("S", "g", "U")), KI(DM("D", "J", "n"), W("S", ZRn("n", "g"), UTt))))
    t3 = rsp_at(p, c6, "g", "a", XTn("n", "U"), lambda gg: "%s = %s" % (KI(DM("D", "J", "n"), W("S", gg, "U")), KI(DM("D", "J", "n"), W("S", ZRn("n", gg), UTt))), t2, L6(aX, "a e. %s" % XTn("n", "U")))
    b1_ = c6.st("syl", [L6(bI, "b e. %s" % INB("a")), p.st("elinel1", [], "( b e. %s -> b e. %s )" % (INB("a"), KI(DM("D", "J", "n"), W("S", "a", "U"))))], "b e. %s" % KI(DM("D", "J", "n"), W("S", "a", "U")))
    b2_ = c6.st("eleqtrd", [b1_, t3], "b e. %s" % KI(DM("D", "J", "n"), W("S", ZRn("n", "a"), UTt)))
    h4 = c6.st("elind", [b2_, L6(bL, "b e. LW")], "b e. %s" % INT)
    yin = p.st("ifbothda", [h1, h2, h3, h4], "( %s -> %s )" % (c4.H, TH))
    EL = "( %s KCons %s )" % (ZRn("n", "a"), YPb)
    m0 = c4.st("a1i", [p.st("snidg", [], "( %s e. _V -> %s e. { %s } )" % (EL, EL, EL))], "( %s e. _V -> %s e. { %s } )" % (EL, EL, EL))
    m0 = c4.st("mpi", [p.st("ovex", [], "%s e. _V" % EL), m0], "%s e. { %s }" % (EL, EL))
    m1 = c4.st("syl2anc", [yin, m0, p.st("rspcev", [p.st("!cong", [], "( w = %s -> ( %s e. { ( %s KCons w ) } <-> %s e. { %s } ) )" % (YPb, EL, ZRn("n", "a"), EL, EL))],
                                         "( ( %s e. %s /\\ %s e. { %s } ) -> E. w e. %s %s e. { ( %s KCons w ) } )" % (YPb, INT, EL, EL, INT, EL, ZRn("n", "a")))],
               "E. w e. %s %s e. { ( %s KCons w ) }" % (INT, EL, ZRn("n", "a")))
    INE = INB("e", UTt)
    m2 = c4.st("syl2anc", [ihA, m1, p.st("rspcev", [p.st("!cong", [], "( e = %s -> ( E. w e. %s %s e. { ( e KCons w ) } <-> E. w e. %s %s e. { ( %s KCons w ) } ) )" % (ZRn("n", "a"), INE, EL, INT, EL, ZRn("n", "a")))],
                                         "( ( %s e. %s /\\ E. w e. %s %s e. { ( %s KCons w ) } ) -> E. e e. %s E. w e. %s %s e. { ( e KCons w ) } )" % (ZRn("n", "a"), XTn("n", UTt), INT, EL, ZRn("n", "a"), XTn("n", UTt), INE, EL))],
               "E. e e. %s E. w e. %s %s e. { ( e KCons w ) }" % (XTn("n", UTt), INE, EL))
    m3 = c4.st("sylibr", [m2, p.st("rexbii", [p.st("eliun", [], "( %s e. U_ w e. %s { ( e KCons w ) } <-> E. w e. %s %s e. { ( e KCons w ) } )" % (EL, INE, INE, EL))],
                                   "( E. e e. %s %s e. U_ w e. %s { ( e KCons w ) } <-> E. e e. %s E. w e. %s %s e. { ( e KCons w ) } )" % (XTn("n", UTt), EL, INE, XTn("n", UTt), INE, EL))],
               "E. e e. %s %s e. U_ w e. %s { ( e KCons w ) }" % (XTn("n", UTt), EL, INE))
    m4 = c4.st("sylibr", [m3, p.st("eliun", [], "( %s e. %s <-> E. e e. %s %s e. U_ w e. %s { ( e KCons w ) } )" % (EL, XSN(UTt, "e", "w"), XTn("n", UTt), EL, INE))], "%s e. %s" % (EL, XSN(UTt, "e", "w")))
    m5 = c4.st("eleqtrrd", [m4, L4(snT, "%s = %s" % (XTn("suc n", UTt), XSN(UTt, "e", "w")))], "%s e. %s" % (EL, XTn("suc n", UTt)))
    gl = c4.st("eqeltrd", [c4.st("eqtrd", [zc, kzc], "%s = %s" % (ZRn("suc n", "t"), EL)), m5], GOAL)
    rl = p.st("rexlimdvva", [p.st("ex", [gl], "( %s -> ( t e. { ( a KCons b ) } -> %s ) )" % (tstr(c4t0), GOAL))], "( %s -> ( E. a e. %s E. b e. %s t e. { ( a KCons b ) } -> %s ) )" % (c3.H, XTn("n", "U"), INB("a"), GOAL))
    g3_ = c3.st("mpd", [x3, rl], GOAL)
    BT = "A. t e. %s %s e. %s" % (XTn("suc n", "U"), ZRn("suc n", "t"), XTn("suc n", UTt))
    at = p.st("ralrimiva", [g3_], "( %s -> %s )" % (cS.H, BT))
    ax = cS.st("sylib", [at, p.st("cbvralvw", [p.st("!cong", [], "( t = x -> ( %s e. %s <-> %s e. %s ) )" % (ZRn("suc n", "t"), XTn("suc n", UTt), ZRn("suc n", "x"), XTn("suc n", UTt)))],
                                                "( %s <-> %s )" % (BT, BODY("suc n")))], BODY("suc n"))
    e1 = p.st("ex", [ax], "( %s -> ( suc n C_ %s -> %s ) )" % (tstr((("n e. _om", PH("n")), KZR_H)), fJ, BODY("suc n")))
    e2 = p.st("ex", [e1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    e3 = p.st("ex", [e2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    ind = p.st("finds", [cg("(/)"), cg("n"), cg("suc n"), cg(fJ), base, e3], "( %s e. _om -> %s )" % (fJ, PH(fJ)))
    cF = Ctx(p, KZR_H)
    pf = cF.st("mpd", [cF.get("%s e. _om" % fJ), cF.st("a1i", [ind], "( %s e. _om -> %s )" % (fJ, PH(fJ)))], PH(fJ))
    pf2 = cF.st("mpd", [kasm.build(p, cF, KZR_H, {}), pf], "( %s C_ %s -> %s )" % (fJ, fJ, BODY(fJ)))
    cF.st("mpi", [p.st("ssid", [], "%s C_ %s" % (fJ, fJ)), pf2], BODY(fJ))
    p.done()


o1 = "( 1st ` X )"


n_ = fo(o1)


E1 = Bo("D", o1)


UTt = UT("D", "T")


XTq = KXT(E1, n_, "S", "Z", UTt)


VQX = VQ("D", "S", "T", "Z", "X")


KVQEQ_H = (KVQXT_H, "Q e. %s" % XTq, "( 2nd ` X ) = ( Q KTu %s )" % n_)


def gen_kmvqeq():
    p = P("kmvqeq", "The valuation of a label is the valuation reached through its constructor's fields whose tuple is the label's tuple.")
    c = Ctx(p, KVQEQ_H)
    g = c.get
    sS, sT, sD, sZ, xL, g3 = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("Z e. %s" % D2), g("X e. %s" % LB("D", "S", "T", "Z")), g(G3)
    qX, qt = g("Q e. %s" % XTq), g("( 2nd ` X ) = ( Q KTu %s )" % n_)
    vq = kasm.apply(p, c, "kmvqxt", KVQXT_H, "( %s e. %s /\\ ( 2nd ` X ) = ( %s KTu %s ) )" % (VQX, XTq, VQX, n_), {})
    vx, vt = c.st("simpld", [vq], "%s e. %s" % (VQX, XTq)), c.st("simprd", [vq], "( 2nd ` X ) = ( %s KTu %s )" % (VQX, n_))
    ut = ut_d3(p, c)
    kl = c.st("syl3anc", [c.st("3jca", [sS, sT, sD], "( S e. %s /\\ T e. %s /\\ D e. _V )" % (D1, D3)), sZ, xL,
                          p.st("kmlbel", [], "( ( ( S e. %s /\\ T e. %s /\\ D e. _V ) /\\ Z e. %s /\\ X e. %s ) -> ( %s e. %s /\\ ( 2nd ` X ) e. %s ) )" % (D1, D3, D2, LB("D", "S", "T", "Z"), o1, Mm, LBX(o1)))],
              "( %s e. %s /\\ ( 2nd ` X ) e. %s )" % (o1, Mm, LBX(o1)))
    nO, eK, kp = g3_at(p, c, o1, c.st("simpld", [kl], "%s e. %s" % (o1, Mm)), g3)
    tq = c.st("eqtr3d", [vt, qt], "( %s KTu %s ) = ( Q KTu %s )" % (VQX, n_, n_))
    tj = c.st("syl", [c.st("jca", [c.st("jca", [c.st("elexd", [vx], "%s e. _V" % VQX), c.st("elexd", [qX], "Q e. _V")], "( %s e. _V /\\ Q e. _V )" % VQX), nO],
                                   "( ( %s e. _V /\\ Q e. _V ) /\\ %s e. _om )" % (VQX, n_)),
                      p.st("ktuinj", [], "( ( ( %s e. _V /\\ Q e. _V ) /\\ %s e. _om ) -> ( ( %s KTu %s ) = ( Q KTu %s ) -> A. k e. %s ( %s ` k ) = ( Q ` k ) ) )" % (VQX, n_, VQX, n_, n_, n_, VQX))],
              "( ( %s KTu %s ) = ( Q KTu %s ) -> A. k e. %s ( %s ` k ) = ( Q ` k ) )" % (VQX, n_, n_, n_, VQX))
    ag = c.st("mpd", [tq, tj], "A. k e. %s ( %s ` k ) = ( Q ` k )" % (n_, VQX))
    ag2 = c.st("sylib", [ag, p.st("cbvralvw", [p.st("!cong", [], "( k = j -> ( ( %s ` k ) = ( Q ` k ) <-> ( %s ` j ) = ( Q ` j ) ) )" % (VQX, VQX))],
                                  "( A. k e. %s ( %s ` k ) = ( Q ` k ) <-> A. j e. %s ( %s ` j ) = ( Q ` j ) )" % (n_, VQX, n_, VQX))], "A. j e. %s ( %s ` j ) = ( Q ` j )" % (n_, VQX))
    KX = "( ( ( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s ) ) /\\ ( %s e. %s /\\ Q e. %s /\\ A. j e. %s ( %s ` j ) = ( Q ` j ) ) ) -> %s = Q )" % (
        D1, D2, UTt, D3, E1, E1, n_, KPS(E1, n_), KPS(E1, n_), VQX, XTq, XTq, n_, VQX, VQX)
    h = c.st("jca", [c.st("3jca", [c.st("3jca", [sS, sZ, ut], "( S e. %s /\\ Z e. %s /\\ %s e. %s )" % (D1, D2, UTt, D3)),
                                   c.st("3jca", [eK, eK, nO], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (E1, E1, n_)),
                                   c.st("jca", [kp, kp], "( %s /\\ %s )" % (KPS(E1, n_), KPS(E1, n_)))],
                             "( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s ) )" % (D1, D2, UTt, D3, E1, E1, n_, KPS(E1, n_), KPS(E1, n_))),
                     c.st("3jca", [vx, qX, ag2], "( %s e. %s /\\ Q e. %s /\\ A. j e. %s ( %s ` j ) = ( Q ` j ) )" % (VQX, XTq, XTq, n_, VQX))],
             KX[2:KX.index(" ) -> ")] + " )")
    c.st("syl", [h, p.st("kxteq", [], KX)], "%s = Q" % VQX)
    p.done()


if __name__ == "__main__":
    gen_kmcoss()
    gen_kmcocl()
    gen_kmzrcons()
    gen_kmzrxt()
    gen_kmvqeq()
    open("k40e.msrc", "w").write("\n".join(kh.L) + "\n")
