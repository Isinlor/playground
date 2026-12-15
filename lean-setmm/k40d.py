#!/usr/bin/env python3
"""Step 4c, M3 (k40, fourth part), ported from k24c and k24d: the W-type of
the trees of a mutual block lies in ` LW ` and in universes containing the
domains ( kmwtlw , kmwtu ), the coherent trees with a given root are trees
( kmcyss ), and the value of former ` E ` lies in the value of its type
( kmvibtyp ).  Writes k40d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, FD, W, KI, KPS, up
from k13c import XT, ral_intro, rsp_at, kxtsh_inst
from k15b import R0
from k15c import BD, WS, PARt, lw1o
from k40a import (mpr, MLB as LB, MBR as BR, MWT as WT, MCO as CO, MCObody as CObody, MVI, MVIbody, MFI, MCY, MPAR)
from k40b import UTD3
from k40c import G3, G3R, DOMSL, DOMSB, LBH, LBHU, KBR_H, KBRU_H

Dq = mpr("D")
Pp, Mm, fo, NF = Dq["P"], Dq["M"], Dq["f"], Dq["NF"]
Aa, Qq, uu = Dq["A"]("E"), Dq["Q"]("E"), Dq["u"]("E")
NN = "( %s +o %s )" % (Pp, Qq)
EVu = "( ( KEv ` %s ) ` S )" % uu
EVu0 = "( ( KEv ` %s ) ` S )" % Dq["u"]("(/)")
EQU = "%s = %s" % (EVu0, EVu)
LUK = "( LU ` U. %s )" % EVu


def CY(D, S, T, z):
    return MCY(D, S, T, z, "E")


def PAR(D, z):
    return MPAR(D, z, "E")


def FIb(D, S, T):
    return MFI(D, S, T, "E")


def VIB(D, T):
    return MVI(D, T, "E")


def VIBbody(D, T):
    return MVIbody(D, T, "E")


HD = (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), UTD3)


WTH = (HD[0], HD[1], ((G3, G3R), "Z e. %s" % D2, "%s e. _om" % Mm))


UB = ("U e. Univ", "_om e. U", ("%s e. U" % Mm, "1o e. U", (DOMSL("U"), DOMSB("U"))))


WTHU = (HD[0], HD[1], ((G3, G3R), "Z e. %s" % D2, UB))


WTT = WT("D", "S", "T", "Z")


LBt, BRt = LB("D", "S", "T", "Z"), BR("D", "S", "T", "Z")


def lw_facts(p):
    om = p.st("lwom", [], "_om e. LW")
    return p.st("lwuniv", [], "LW e. Univ"), om


def gen_kmwtlw():
    p = P("kmwtlw", "The trees of a mutual block form a set in ` LW ` .")
    c = Ctx(p, WTH)
    lu, om = lw_facts(p)
    lbl = kasm.apply(p, c, "kmlblw", LBH, "%s e. LW" % LBt, {})

    def pb(c2):
        H = tinst(KBR_H, {"X": "x"})
        return kasm.apply(p, c2, "kmbrlw", H, "( %s \" { x } ) e. LW" % BRt, {})
    al = ral_intro(p, c, "b", "x", LBt, lambda b: "( %s \" { %s } ) e. LW" % (BRt, b), pb)
    h = c.st("3jca", [c.st("a1i", [lu], "LW e. Univ"), c.st("a1i", [om], "_om e. LW"), c.st("jca", [lbl, al], "( %s e. LW /\\ A. b e. %s ( %s \" { b } ) e. LW )" % (LBt, LBt, BRt))],
             "( LW e. Univ /\\ _om e. LW /\\ ( %s e. LW /\\ A. b e. %s ( %s \" { b } ) e. LW ) )" % (LBt, LBt, BRt))
    c.st("syl", [h, p.st("lwtu", [p.st("fvex", [], "%s e. _V" % LBt), p.st("fvex", [], "%s e. _V" % BRt)], "( ( LW e. Univ /\\ _om e. LW /\\ ( %s e. LW /\\ A. b e. %s ( %s \" { b } ) e. LW ) ) -> %s e. LW )" % (LBt, LBt, BRt, WTT))], "%s e. LW" % WTT)
    p.done()


def gen_kmwtu():
    p = P("kmwtu", "The trees of a mutual block form a set in a Grothendieck universe containing _om and the domains of the fields and of the binders of the recursive fields' domains.")
    c = Ctx(p, WTHU)
    lbl = kasm.apply(p, c, "kmlbu", LBHU, "%s e. U" % LBt, {})

    def pb(c2):
        H = tinst(KBRU_H, {"X": "x"})
        return kasm.apply(p, c2, "kmbru", H, "( %s \" { x } ) e. U" % BRt, {})
    al = ral_intro(p, c, "b", "x", LBt, lambda b: "( %s \" { %s } ) e. U" % (BRt, b), pb)
    h = c.st("3jca", [c.get("U e. Univ"), c.get("_om e. U"), c.st("jca", [lbl, al], "( %s e. U /\\ A. b e. %s ( %s \" { b } ) e. U )" % (LBt, LBt, BRt))],
             "( U e. Univ /\\ _om e. U /\\ ( %s e. U /\\ A. b e. %s ( %s \" { b } ) e. U ) )" % (LBt, LBt, BRt))
    c.st("syl", [h, p.st("lwtu", [p.st("fvex", [], "%s e. _V" % LBt), p.st("fvex", [], "%s e. _V" % BRt)], "( ( U e. Univ /\\ _om e. U /\\ ( %s e. U /\\ A. b e. %s ( %s \" { b } ) e. U ) ) -> %s e. U )" % (LBt, LBt, BRt, WTT))], "%s e. U" % WTT)
    p.done()


def gen_kmcyss():
    p = P("kmcyss", "The coherent trees with given root index values are trees.")
    c = Ctx(p, (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), "z e. %s" % D2))
    g = c.get
    sS, sT, sD, sz = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("z e. %s" % D2)
    Zp = PAR("D", "z")
    Wp = WT("D", "S", "T", Zp)
    cy = CY("D", "S", "T", "z")
    cob = CObody("D", "S", "T", Zp)
    zV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % Zp)], "%s e. _V" % Zp)
    cv = c.st("syl22anc", [sD, c.st("elexd", [sS], "S e. _V"), c.st("elexd", [sT], "T e. _V"), zV,
                           p.st("kmcoval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (Zp, CO("D", "S", "T", Zp), cob))],
              "%s = %s" % (CO("D", "S", "T", Zp), cob))
    s1 = p.st("ssrab2", [], "%s C_ %s" % (cy, CO("D", "S", "T", Zp)))
    s2 = c.st("eqsstrd", [cv, c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (cob, Wp))], "%s C_ %s" % (cob, Wp))], "%s C_ %s" % (CO("D", "S", "T", Zp), Wp))
    c.st("sstrd", [c.st("a1i", [s1], "%s C_ %s" % (cy, CO("D", "S", "T", Zp))), s2], "%s C_ %s" % (cy, Wp))
    p.done()


G1t = ("S e. %s" % D1, "T e. %s" % D3)


G2a = ("D e. _V", ("%s e. KEx" % Aa, "%s e. _om" % Pp, "%s e. _om" % Qq))


G2b = ("%s e. _om" % Mm, KPS(Aa, NN), ("%s = <. 1o , %s >." % (BD(Aa, NN), uu), "%s e. ( KLv ` _om )" % uu))


G4b = "( %s =/= (/) -> A. m e. %s ( %s /\\ %s ) )" % (EVu, XT(Aa, Pp, R0), DOMSL(LUK, "m"), DOMSB(LUK, "m"))


KVIB_H = (G1t, (G2a, (G2b, "E e. %s" % NF, EQU)), ((G3, G3R), (UTD3, G4b)))


def gen_kmvibtyp():
    p = P("kmvibtyp", "The value of the type former of a mutual block with recursive fields lies in the value of its type.")
    c = Ctx(p, KVIB_H)
    g = c.get
    sS, sT, sD, sA, sP, sQ = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("%s e. KEx" % Aa), g("%s e. _om" % Pp), g("%s e. _om" % Qq)
    sM, kp, bdu, uL, g4 = g("%s e. _om" % Mm), g(KPS(Aa, NN)), g("%s = <. 1o , %s >." % (BD(Aa, NN), uu)), g("%s e. ( KLv ` _om )" % uu), g(G4b)
    tV = c.st("elexd", [sT], "T e. _V")
    vi = c.st("syl3anc", [sD, tV, c.st("elexd", [g("E e. %s" % NF)], "E e. _V"), p.st("kmvival", [], "( ( D e. _V /\\ T e. _V /\\ E e. _V ) -> %s = %s )" % (VIB("D", "T"), VIBbody("D", "T")))], "%s = %s" % (VIB("D", "T"), VIBbody("D", "T")))
    FI = FIb("D", "S", "T")
    CUS = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (Aa, NN, FI, R0)
    body_s = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , T >. >. >. >. )" % (Aa, NN, FIb("D", "s", "T"), R0)
    f1 = c.st("fveq1d", [vi], "( %s ` S ) = ( %s ` S )" % (VIB("D", "T"), VIBbody("D", "T")))
    f2 = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (body_s, CUS)), p.st("eqid", [], "%s = %s" % (VIBbody("D", "T"), VIBbody("D", "T"))), p.st("fvex", [], "%s e. _V" % CUS)],
                                  "( S e. %s -> ( %s ` S ) = %s )" % (D1, VIBbody("D", "T"), CUS))], "( %s ` S ) = %s" % (VIBbody("D", "T"), CUS))
    vS = c.st("eqtrd", [f1, f2], "( %s ` S ) = %s" % (VIB("D", "T"), CUS))
    CYz = lambda z: CY("D", "S", "T", z)
    FV = lambda z: "if ( %s = (/) , if ( %s = (/) , (/) , 1o ) , %s )" % (EVu, CYz(z), CYz(z))
    FV0 = lambda z: "if ( %s = (/) , if ( %s = (/) , (/) , 1o ) , %s )" % (EVu0, CYz(z), CYz(z))

    def cy_sub(cc, z, zl, U, wl, ul):
        """( H -> CY(z) e. U ) from CY C_ W(PAR z) and W(PAR z) e. U"""
        ss = kasm.apply(p, cc, "kmcyss", (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), "%s e. %s" % (z, D2)), "%s C_ %s" % (CYz(z), WT("D", "S", "T", PAR("D", z))), {"%s e. %s" % (z, D2): zl})
        return cc.st("syl3anc", [ul, wl, ss, p.st("gruss", [], "( ( %s e. Univ /\\ %s e. %s /\\ %s C_ %s ) -> %s e. %s )" % (U, WT("D", "S", "T", PAR("D", z)), U, CYz(z), WT("D", "S", "T", PAR("D", z)), CYz(z), U))],
                     "%s e. %s" % (CYz(z), U))
    # FI e. FD
    c2 = Ctx(p, (c.t, "z e. %s" % D2))
    zD = c2.get("z e. %s" % D2)
    pz = c2.st("syl2anc", [zD, c2.get("%s e. _om" % Qq), p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, Qq, PAR("D", "z"), D2))], "%s e. %s" % (PAR("D", "z"), D2))
    wlw = kasm.apply(p, c2, "kmwtlw", tinst(WTH, {"Z": PAR("D", "z")}), "%s e. LW" % WT("D", "S", "T", PAR("D", "z")), {"%s e. %s" % (PAR("D", "z"), D2): pz})
    fl = cy_sub(c2, "z", zD, "LW", wlw, c2.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ"))
    i1 = c2.st("a1i", [p.st("ifcli", [p.st("lw0", [], "(/) e. LW"), lw1o(p)], "if ( %s = (/) , (/) , 1o ) e. LW" % CYz("z"))], "if ( %s = (/) , (/) , 1o ) e. LW" % CYz("z"))
    fvl = c2.st("ifcld", [i1, fl], "%s e. LW" % FV0("z"))
    ff = p.st("fmptd", [fvl, p.st("eqid", [], "%s = %s" % (FI, FI))], "( %s -> %s : %s --> LW )" % (c.H, FI, D2))
    m = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FI, FD, FI, D2))], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FI, FD, FI, D2))
    m2 = c.st("mp2ani", [m, p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2)], "( %s e. %s <-> %s : %s --> LW )" % (FI, FD, FI, D2))
    fiD = c.st("mpbird", [ff, m2], "%s e. %s" % (FI, FD))
    nN = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    eu = c.st("syl2anc", [sS, uL, p.st("kevom", [], "( ( S e. %s /\\ %s e. ( KLv ` _om ) ) -> %s e. _om )" % (D1, uu, EVu))], "%s e. _om" % EVu)

    def px(c3):
        ch3 = [c.H, c3.H]
        L = lambda lab, st: up(p, lab, st, ch3)
        xX = c3.get("x e. %s" % XT(Aa, NN, R0))
        sh = kxtsh_inst(p, c3, Aa, L(sA, "%s e. KEx" % Aa), R0, L(r0, "%s e. %s" % (R0, D2)), NN, L(nN, "%s e. _om" % NN), L(kp, KPS(Aa, NN)), "x", xX)
        xD = c3.st("simpld", [sh], "x e. %s" % D2)
        f = c3.st("syl", [xD, p.st("fvmpt", [p.st("!cong", [], "( z = x -> %s = %s )" % (FV0("z"), FV0("x"))), p.st("eqid", [], "%s = %s" % (FI, FI)),
                                             p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % CYz("x")),
                                                           p.st("rabex", [p.st("fvex", [], "%s e. _V" % CYz("x")[len("{ t e. "):CYz("x").index(" | ")])], "%s e. _V" % CYz("x"))], "%s e. _V" % FV0("x"))],
                                      "( x e. %s -> ( %s ` x ) = %s )" % (D2, FI, FV0("x")))], "( %s ` x ) = %s" % (FI, FV0("x")))
        f = c3.st("eqtrd", [f, c3.st("syl", [up(p, g(EQU), EQU, [c.H, c3.H]), p.st("!cong", [], "( %s = %s -> %s = %s )" % (EVu0, EVu, FV0("x"), FV("x")))], "%s = %s" % (FV0("x"), FV("x")))], "( %s ` x ) = %s" % (FI, FV("x")))
        k1 = c3.st("fveq1d", [c3.st("fveq2d", [L(bdu, "%s = <. 1o , %s >." % (BD(Aa, NN), uu))], "( KI ` %s ) = ( KI ` <. 1o , %s >. )" % (BD(Aa, NN), uu))],
                   "%s = %s" % (KI(BD(Aa, NN), WS("x")), KI("<. 1o , %s >." % uu, WS("x"))))
        k2 = c3.st("syl", [c3.st("3jca", [c3.get("S e. %s" % D1), xD, c3.get("T e. %s" % D3)], "( S e. %s /\\ x e. %s /\\ T e. %s )" % (D1, D2, D3)),
                           p.st("kist", [p.st("fvex", [], "%s e. _V" % uu)], "( ( S e. %s /\\ x e. %s /\\ T e. %s ) -> %s = ( LSort ` %s ) )" % (D1, D2, D3, KI("<. 1o , %s >." % uu, WS("x")), EVu))],
                   "%s = ( LSort ` %s )" % (KI("<. 1o , %s >." % uu, WS("x")), EVu))
        ks = c3.st("eqtrd", [k1, k2], "%s = ( LSort ` %s )" % (KI(BD(Aa, NN), WS("x")), EVu))
        # case EVu = (/)
        c4 = Ctx(p, (c3.t, "%s = (/)" % EVu))
        ls0 = c4.st("eqtrd", [c4.st("fveq2d", [c4.get("%s = (/)" % EVu)], "( LSort ` %s ) = ( LSort ` (/) )" % EVu), c4.st("a1i", [p.st("lsort0", [], "( LSort ` (/) ) = 2o")], "( LSort ` (/) ) = 2o")],
                      "( LSort ` %s ) = 2o" % EVu)
        o2 = p.st("eleqtrri", [p.st("sucid", [p.st("1oex", [], "1o e. _V")], "1o e. suc 1o"), p.st("df-2o", [], "2o = suc 1o")], "1o e. 2o")
        i2 = c4.st("a1i", [p.st("ifcli", [p.st("0el2o", [], "(/) e. 2o"), o2], "if ( %s = (/) , (/) , 1o ) e. 2o" % CYz("x"))], "if ( %s = (/) , (/) , 1o ) e. 2o" % CYz("x"))
        cA = c4.st("eleqtrrd", [i2, ls0], "if ( %s = (/) , (/) , 1o ) e. ( LSort ` %s )" % (CYz("x"), EVu))
        # case EVu =/= (/)
        c5 = Ctx(p, (c3.t, "-. %s = (/)" % EVu))
        ch5 = ch3 + [c5.H]
        ne = c5.st("neqned", [c5.get("-. %s = (/)" % EVu)], "%s =/= (/)" % EVu)
        eu5 = up(p, eu, "%s e. _om" % EVu, ch5)
        un = c5.st("syl2anc", [eu5, ne, p.st("nnunicl", [], "( ( %s e. _om /\\ %s =/= (/) ) -> U. %s e. _om )" % (EVu, EVu, EVu))], "U. %s e. _om" % EVu)
        lsn = c5.st("syl2anc", [eu5, ne, p.st("lsortn0", [], "( ( %s e. _om /\\ %s =/= (/) ) -> ( LSort ` %s ) = %s )" % (EVu, EVu, EVu, LUK))], "( LSort ` %s ) = %s" % (EVu, LUK))
        uU = c5.st("syl", [un, p.st("luuniv", [], "( U. %s e. _om -> %s e. Univ )" % (EVu, LUK))], "%s e. Univ" % LUK)
        mono = c5.st("syl3anc", [c5.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), un, c5.st("a1i", [p.st("0ss", [], "(/) C_ U. %s" % EVu)], "(/) C_ U. %s" % EVu),
                                 p.st("lumono", [], "( ( (/) e. _om /\\ U. %s e. _om /\\ (/) C_ U. %s ) -> ( LU ` (/) ) C_ %s )" % (EVu, EVu, LUK))], "( LU ` (/) ) C_ %s" % LUK)
        omU = c5.st("sseldd", [mono, c5.st("a1i", [p.st("omlu0", [], "_om e. ( LU ` (/) )")], "_om e. ( LU ` (/) )")], "_om e. %s" % LUK)
        tU = c5.st("sseldd", [mono, c5.st("a1i", [p.st("2olu0", [], "2o e. ( LU ` (/) )")], "2o e. ( LU ` (/) )")], "2o e. %s" % LUK)
        mU = c5.st("syl3anc", [uU, omU, up(p, sM, "%s e. _om" % Mm, ch5), p.st("gruel", [], "( ( %s e. Univ /\\ _om e. %s /\\ %s e. _om ) -> %s e. %s )" % (LUK, LUK, Mm, Mm, LUK))], "%s e. %s" % (Mm, LUK))
        oU = c5.st("syl3anc", [uU, tU, c5.st("a1i", [o2], "1o e. 2o"), p.st("gruel", [], "( ( %s e. Univ /\\ 2o e. %s /\\ 1o e. 2o ) -> 1o e. %s )" % (LUK, LUK, LUK))], "1o e. %s" % LUK)
        HK = "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ x e. %s )" % (D1, R0, D2, D3, Aa, KPS(Aa, NN), Pp, Qq, XT(Aa, NN, R0))
        hk = kasm.build(p, c5, (((("S e. %s" % D1, "%s e. %s" % (R0, D2), "T e. %s" % D3)), (("%s e. KEx" % Aa, KPS(Aa, NN)), ("%s e. _om" % Pp, "%s e. _om" % Qq))), "x e. %s" % XT(Aa, NN, R0)),
                        {"%s e. %s" % (R0, D2): up(p, r0, "%s e. %s" % (R0, D2), ch5), "x e. %s" % XT(Aa, NN, R0): up(p, xX, "x e. %s" % XT(Aa, NN, R0), [c3.H, c5.H])})
        pin = c5.st("syl", [hk, p.st("kparxt", [], "( %s -> %s e. %s )" % (HK, PARt("x", Qq), XT(Aa, Pp, R0)))], "%s e. %s" % (PARt("x", Qq), XT(Aa, Pp, R0)))
        assert PARt("x", Qq) == PAR("D", "x")
        g4m = c5.st("mpd", [ne, c5.get(G4b)], "A. m e. %s ( %s /\\ %s )" % (XT(Aa, Pp, R0), DOMSL(LUK, "m"), DOMSB(LUK, "m")))
        dsy = rsp_at(p, c5, "m", PAR("D", "x"), XT(Aa, Pp, R0), lambda gg: "( %s /\\ %s )" % (DOMSL(LUK, gg), DOMSB(LUK, gg)), g4m, pin)
        dl = c5.st("simpld", [dsy], DOMSL(LUK, PAR("D", "x")))
        db = c5.st("simprd", [dsy], DOMSB(LUK, PAR("D", "x")))
        xD5 = up(p, xD, "x e. %s" % D2, [c3.H, c5.H])
        px5 = c5.st("syl2anc", [xD5, up(p, sQ, "%s e. _om" % Qq, ch5), p.st("kshncl", [], "( ( x e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, Qq, PAR("D", "x"), D2))], "%s e. %s" % (PAR("D", "x"), D2))
        WU = tinst(WTHU, {"Z": PAR("D", "x"), "U": LUK})
        wu = kasm.apply(p, c5, "kmwtu", WU, "%s e. %s" % (WT("D", "S", "T", PAR("D", "x")), LUK),
                        {"%s e. %s" % (PAR("D", "x"), D2): px5, "%s e. Univ" % LUK: uU, "_om e. %s" % LUK: omU, "%s e. %s" % (Mm, LUK): mU, "1o e. %s" % LUK: oU,
                         DOMSL(LUK, PAR("D", "x")): dl, DOMSB(LUK, PAR("D", "x")): db})
        fu = cy_sub(c5, "x", xD5, LUK, wu, uU)
        cB = c5.st("eleqtrrd", [fu, lsn], "%s e. ( LSort ` %s )" % (CYz("x"), EVu))
        ic = p.st("ifclda", [cA, cB], "( %s -> %s e. ( LSort ` %s ) )" % (c3.H, FV("x"), EVu))
        g1 = c3.st("eqeltrd", [f, ic], "( %s ` x ) e. ( LSort ` %s )" % (FI, EVu))
        return c3.st("eleqtrrd", [g1, ks], "( %s ` x ) e. %s" % (FI, KI(BD(Aa, NN), WS("x"))))
    hyp = ral_intro(p, c, "q", "x", XT(Aa, NN, R0), lambda q: "( %s ` %s ) e. %s" % (FI, q, KI(BD(Aa, NN), WS(q))), px)
    HYP = lambda e, r: "A. q e. %s ( %s ` q ) e. %s" % (XT(e, NN, r), FI, KI(BD(e, NN), WS("q")))
    CON = lambda e, r: "( ( KCu ` %s ) ` <. %s , <. %s , %s >. >. ) e. %s" % (e, NN, FI, WS(r), KI(e, WS(r)))
    body = lambda e, r: "( ( %s /\\ %s ) -> %s )" % (KPS(e, NN), HYP(e, r), CON(e, r))
    k = p.st("kcutyp", [], "( %s e. _om -> ( ( ( S e. %s /\\ T e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NN, D1, D3, FI, FD, D2, body("e", "r")))
    allr = c.st("sylc", [nN, c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), fiD], "( ( S e. %s /\\ T e. %s ) /\\ %s e. %s )" % (D1, D3, FI, FD)), k], "A. e e. KEx A. r e. %s %s" % (D2, body("e", "r")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (Aa, body("e", "r"), body(Aa, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, body(Aa, "r"), body(Aa, R0)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (Aa, R0, D2, D2, body("e", "r"), body(Aa, R0)))
    b = c.st("sylc", [c.st("jca", [sA, r0], "( %s e. KEx /\\ %s e. %s )" % (Aa, R0, D2)), allr, r2s], body(Aa, R0))
    cn = c.st("mpd", [c.st("jca", [kp, hyp], "( %s /\\ %s )" % (KPS(Aa, NN), HYP(Aa, R0))), b], CON(Aa, R0))
    c.st("eqeltrd", [vS, cn], "( %s ` S ) e. %s" % (VIB("D", "T"), KI(Aa, WS(R0))))
    p.done()


if __name__ == "__main__":
    gen_kmwtlw()
    gen_kmwtu()
    gen_kmcyss()
    gen_kmvibtyp()
    open("k40d.msrc", "w").write("\n".join(kh.L) + "\n")
