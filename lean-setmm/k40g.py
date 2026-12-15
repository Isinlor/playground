#!/usr/bin/env python3
"""Step 4c, M3 (k40, seventh part), ported from k24m, k24o, k24p: a child
value at a branch is in ` LW ` ( kmchlw ), the body of a constructor's
value is a function to ` LW ` ( kmfcbfd ), a tree built from a label with
coherent children is a coherent tree with the label's root ( kmcymk ),
blanked valuations ( kmzrd2 ), and ` KMut ` agrees with ` T ` away from the
formers' names ( kmutagr ).  Writes k40g.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k15c import lw1o
from k24a import ONE, KCU, KXT, SH, KSB, NY, ROOT
from k24b import kxtsh_q, labs
from k40a import (mpr, Bo, DM, MUT as UT, MUTbody as UTbody, MTF, KTG, MLB as LB, MLBbody as LBbody, MRP as RP, MVQ as VQ, MBR as BR,
                  MBRbody as BRbody, MVY as VY, MRX as RX, MCX as CX, MCO as CO, MZR as ZR, MLAB as LAB, MCHV as CHV, MFC as FCb, MCY, MPAR)
from k40c import G3, G3R, KBR_H, g3_at, br_common, br_at, INNER
from k40d import HD
from k40f import KVYXT_H, KVYXT_C

Dq = mpr("D")
Pp, Mm, fo, Co, NMS = Dq["P"], Dq["M"], Dq["f"], Dq["C"], Dq["NMS"]
Qq = Dq["Q"]("E")
EVu = "( ( KEv ` %s ) ` S )" % Dq["u"]("(/)")


def CY(D, S, T, z):
    return MCY(D, S, T, z, "E")


def PAR(D, z):
    return MPAR(D, z, "E")


X1, K1 = "( 1st ` X )", "( 1st ` Y )"


DMy = DM("D", X1, K1)


VYc = VY("D", "S", "T", "Z", "<. X , Y >.")


KCHLW_H = (KVYXT_H, "V e. LW")


KCHLW_C = "( KAw ` <. V , <. %s , %s >. >. ) e. LW" % (NY(DMy), VYc)


def gen_kmchlw():
    p = P("kmchlw", "The recursive field value at a branch applied to the branch's values is in ` LW ` .")
    c = Ctx(p, KCHLW_H)
    g = c.get
    vy = kasm.apply(p, c, "kmvyxt", KVYXT_H, KVYXT_C, {})
    VQX = VQ("D", "S", "T", "Z", "X")
    XTy = KXT(DMy, NY(DMy), "S", SH(VQX, KSB(fo(X1), K1)), UT("D", "T"))
    kR = c.st("simplrd", [vy], "%s e. %s" % (K1, RP("D", X1)))
    vX = c.st("simprld", [vy], "%s e. %s" % (VYc, XTy))
    com = br_common(p, c)
    L = labs(com)
    b = br_at(p, c, L, K1, kR, sbk="ksbkg")
    sh = kxtsh_q(p, c, DMy, b["dK"], SH(VQX, KSB(fo(X1), K1)), b["shd"], NY(DMy), b["nY"], b["kpd"], UT("D", "T"), L["ut"], VYc, vX, kv="j")
    vD = c.st("simpld", [sh], "%s e. %s" % (VYc, D2))
    c.st("syl3anc", [b["nY"], vD, g("V e. LW"), p.st("kawlw", [], "( ( %s e. _om /\\ %s e. %s /\\ V e. LW ) -> %s )" % (NY(DMy), VYc, D2, KCHLW_C))], KCHLW_C)
    p.done()


fJ = fo("J")


CJ = Co("J")


FC = FCb("D", "J", "S", "T")


KFCB_H = (HD[0], HD[1], ((G3, G3R), "%s e. _om" % Mm, "J e. %s" % Mm))


SHv = SH("z", fJ)


SHw = "( w e. _om |-> ( z ` ( %s +o w ) ) )" % fJ


ZRz = ZR("D", "J", "z")


LABz = LAB("D", "J", "z")


ZRu = ZRz.replace("( v e. _om |-> ", "( u e. _om |-> ").replace("( v e. ", "( u e. ").replace("suc v >.", "suc u >.").replace("( z ` v )", "( z ` u )")


LABu = "<. J , ( %s KTu %s ) >." % (ZRu, fJ)


def gen_kmfcbfd():
    p = P("kmfcbfd", "The body of a constructor's value is a function from valuations to ` LW ` .")
    c = Ctx(p, KFCB_H)
    g = c.get
    sS, sT, sD, sM, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("%s e. _om" % Mm), g("J e. %s" % Mm)
    c2 = Ctx(p, (c.t, "z e. %s" % D2))
    ch2 = [c.H, c2.H]
    L2 = lambda lab, st: up(p, lab, st, ch2)
    zD = c2.get("z e. %s" % D2)
    fO, bK, kpb = g3_at(p, c2, "J", L2(jM, "J e. %s" % Mm), L2(g(G3), G3))
    # the label
    c3 = Ctx(p, (c2.t, "v e. _om"))
    zf = c3.st("syl", [up(p, zD, "z e. %s" % D2, [c2.H, c3.H]), p.st("elmapi", [], "( z e. %s -> z : _om --> LW )" % D2)], "z : _om --> LW")
    zv = c3.st("ffvelcdmd", [zf, c3.get("v e. _om")], "( z ` v ) e. LW")
    IFv = ZRz[len("( v e. _om |-> "):-2]
    ifl = c3.st("ifcld", [c3.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), zv], "%s e. LW" % IFv)
    zrf = p.st("fmptd", [ifl, p.st("eqid", [], "%s = %s" % (ZRz, ZRz))], "( %s -> %s : _om --> LW )" % (c2.H, ZRz))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (ZRz, D2, ZRz))],
              "( %s e. %s <-> %s : _om --> LW )" % (ZRz, D2, ZRz))
    zrD = c2.st("sylibr", [zrf, em], "%s e. %s" % (ZRz, D2))
    TUz = "( %s KTu %s )" % (ZRz, fJ)
    tl = c2.st("syl2anc", [zrD, fO, p.st("ktulw", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. LW )" % (ZRz, D2, fJ, TUz))], "%s e. LW" % TUz)
    jo = c2.st("syl2anc", [L2(jM, "J e. %s" % Mm), L2(sM, "%s e. _om" % Mm), p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    jl = c2.st("syl", [jo, p.st("kuomlw", [], "( J e. _om -> J e. LW )")], "J e. LW")
    uL = c2.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ")
    labl = c2.st("syl3anc", [uL, jl, tl, p.st("gruop", [], "( ( LW e. Univ /\\ J e. LW /\\ %s e. LW ) -> %s e. LW )" % (TUz, LABz))], "%s e. LW" % LABz)
    # the shift and the alpha-renamed label
    shwD = c2.st("syl2anc", [zD, fO, p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, SHw, D2))], "%s e. %s" % (SHw, D2))
    cbvw = p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( z ` ( %s +o w ) ) = ( z ` ( %s +o v ) ) )" % (fJ, fJ))], "%s = %s" % (SHw, SHv))
    cbe = c2.st("a1i", [cbvw], "%s = %s" % (SHw, SHv))
    zru = p.st("cbvmptv", [p.st("!cong", [], "( v = u -> %s = %s )" % (IFv, ZRu[len("( u e. _om |-> "):-2]))], "%s = %s" % (ZRz, ZRu))
    lzu = c2.st("a1i", [p.st("ax-mp", [zru, p.st("!cong", [], "( %s = %s -> %s = %s )" % (ZRz, ZRu, LABz, LABu))], "%s = %s" % (LABz, LABu))], "%s = %s" % (LABz, LABu))
    BX = "( %s \" { %s } )" % (BR("D", "S", "T", SHv), LABz)
    BXm = "( %s \" { %s } )" % (BR("D", "S", "T", SHw), LABz)
    BXw = "( %s \" { %s } )" % (BR("D", "S", "T", SHw), LABu)
    b1 = c2.st("syl", [cbe, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SHw, SHv, BXm, BX))], "%s = %s" % (BXm, BX))
    b2 = c2.st("syl", [lzu, p.st("!cong", [], "( %s = %s -> %s = %s )" % (LABz, LABu, BXm, BXw))], "%s = %s" % (BXm, BXw))
    bxe = c2.st("eqtr3d", [b1, b2], "%s = %s" % (BX, BXw))
    LBw = LB("D", "S", "T", SHw)
    luV = c2.st("eqeltrrd", [lzu, c2.st("elexd", [labl], "%s e. _V" % LABz)], "%s e. _V" % LABu)
    # the image is empty outside the labels
    brb = BRbody("D", "S", "T", SHw)
    bv = c2.st("syl22anc", [L2(sD, "D e. _V"), c2.st("elexd", [L2(sS, "S e. %s" % D1)], "S e. _V"), c2.st("elexd", [L2(sT, "T e. %s" % D3)], "T e. _V"), c2.st("elexd", [shwD], "%s e. _V" % SHw),
                             p.st("kmbrval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (SHw, BR("D", "S", "T", SHw), brb))], "%s = %s" % (BR("D", "S", "T", SHw), brb))
    im = c2.st("imaeq1d", [bv], "%s = ( %s \" { %s } )" % (BXw, brb, LABu))
    assert brb.startswith("LamL a e. %s " % LBw)
    l0 = p.st("lamlima0", [], "( ( %s e. _V /\\ -. %s e. %s ) -> ( %s \" { %s } ) = (/) )" % (LABu, LABu, LBw, brb, LABu))
    c4 = Ctx(p, (c2.t, "-. %s e. %s" % (LABu, LBw)))
    ch4 = ch2 + [c4.H]
    i0 = c4.st("syl2anc", [up(p, luV, "%s e. _V" % LABu, [c2.H, c4.H]), c4.get("-. %s e. %s" % (LABu, LBw)), l0], "( %s \" { %s } ) = (/)" % (brb, LABu))
    bx0 = c4.st("eqtrd", [c4.st("eqtrd", [up(p, bxe, "%s = %s" % (BX, BXw), [c2.H, c4.H]), up(p, im, "%s = ( %s \" { %s } )" % (BXw, brb, LABu), [c2.H, c4.H])], "%s = ( %s \" { %s } )" % (BX, brb, LABu)), i0],
                  "%s = (/)" % BX)
    nl = p.st("ex", [bx0], "( %s -> ( -. %s e. %s -> %s = (/) ) )" % (c2.H, LABu, LBw, BX))
    # BX e. LW
    KBRw = tinst(KBR_H, {"Z": SHw, "X": LABu})
    c5 = Ctx(p, (c2.t, "%s e. %s" % (LABu, LBw)))
    ch5 = ch2 + [c5.H]
    L5 = lambda lab, st: up(p, lab, st, [c2.H, c5.H])
    kb = kasm.apply(p, c5, "kmbrlw", KBRw, "%s e. LW" % BXw, {"%s e. %s" % (SHw, D2): L5(shwD, "%s e. %s" % (SHw, D2)), "%s e. %s" % (LABu, LBw): c5.get("%s e. %s" % (LABu, LBw))})
    bxl1 = c5.st("eqeltrd", [L5(bxe, "%s = %s" % (BX, BXw)), kb], "%s e. LW" % BX)
    bxl0 = c4.st("eqeltrd", [bx0, c4.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "%s e. LW" % BX)
    bxl = p.st("pm2.61dan", [bxl1, bxl0], "( %s -> %s e. LW )" % (c2.H, BX))
    # the children are in LW
    CH = lambda y: CHV("D", "J", "S", "T", "z", y)

    def pch(c6):
        ch6 = [c.H, c2.H, c6.H]
        L6 = lambda lab, st: up(p, lab, st, [c2.H, c6.H])
        yB = c6.get("y e. %s" % BX)
        yBw = c6.st("eleqtrd", [yB, L6(bxe, "%s = %s" % (BX, BXw))], "y e. %s" % BXw)
        n0 = c6.st("syl", [yB, p.st("n0i", [], "( y e. %s -> -. %s = (/) )" % (BX, BX))], "-. %s = (/)" % BX)
        lin = c6.st("mt3d", [n0, L6(nl, "( -. %s e. %s -> %s = (/) )" % (LABu, LBw, BX))], "%s e. %s" % (LABu, LBw))
        FV = "( z ` %s )" % KSB(fJ, "suc ( 1st ` y )")
        fvl = c6.st("syl", [L6(zD, "z e. %s" % D2), p.st("kfvlw", [], "( z e. %s -> %s e. LW )" % (D2, FV))], "%s e. LW" % FV)
        m = {"Z": SHw, "X": LABu, "Y": "y", "V": FV}
        kl = kasm.apply(p, c6, "kmchlw", tinst(KCHLW_H, m), tsub(KCHLW_C, m),
                        {"%s e. %s" % (SHw, D2): L6(shwD, "%s e. %s" % (SHw, D2)), "%s e. %s" % (LABu, LBw): lin, "y e. %s" % BXw: yBw, "%s e. LW" % FV: fvl})
        X1u = "( 1st ` %s )" % LABu
        TUu = "( %s KTu %s )" % (ZRu, fJ)
        o1 = c6.st("syl2anc", [c6.st("elexd", [L6(jo, "J e. _om")], "J e. _V"), c6.st("a1i", [p.st("ovex", [], "%s e. _V" % TUu)], "%s e. _V" % TUu),
                               p.st("op1stg", [], "( ( J e. _V /\\ %s e. _V ) -> %s = J )" % (TUu, X1u))], "%s = J" % X1u)
        S0 = tsub(KCHLW_C, m)
        S1 = S0.replace(X1u, "J")
        a1 = c6.st("mpbid", [kl, c6.st("syl", [o1, p.st("!cong", [], "( %s = J -> ( %s <-> %s ) )" % (X1u, S0, S1))], "( %s <-> %s )" % (S0, S1))], S1)
        S2 = S1.replace(LABu, LABz)
        a2 = c6.st("mpbird", [a1, c6.st("syl", [L6(lzu, "%s = %s" % (LABz, LABu)), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (LABz, LABu, S2, S1))], "( %s <-> %s )" % (S2, S1))], S2)
        S3 = S2.replace(SHw, SHv)
        assert S3 == "%s e. LW" % CH("y"), (S3, CH("y"))
        return c6.st("mpbid", [a2, c6.st("syl", [L6(cbe, "%s = %s" % (SHw, SHv)), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (SHw, SHv, S2, S3))], "( %s <-> %s )" % (S2, S3))], S3)
    chl = ral_intro(p, c2, "y", "y", BX, lambda y: "%s e. LW" % CH(y), pch)
    HB = "LamL y e. %s %s" % (BX, CH("y"))
    hl = c2.st("syl2anc", [bxl, chl, p.st("kulaml", [], "( ( %s e. LW /\\ A. y e. %s %s e. LW ) -> %s e. LW )" % (BX, BX, CH("y"), HB))], "%s e. LW" % HB)
    TR = "( %s LWm %s )" % (LABz, HB)
    trl = c2.st("syl2anc", [labl, hl, p.st("lwmlw", [], "( ( %s e. LW /\\ %s e. LW ) -> %s e. LW )" % (LABz, HB, TR))], "%s e. LW" % TR)
    IFz = "if ( %s = (/) , (/) , %s )" % (EVu, TR)
    assert FC == "( z e. %s |-> %s )" % (D2, IFz), FC[:300]
    vl = c2.st("ifcld", [c2.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), trl], "%s e. LW" % IFz)
    ff = p.st("fmptd", [vl, p.st("eqid", [], "%s = %s" % (FC, FC))], "( %s -> %s : %s --> LW )" % (c.H, FC, D2))
    m2 = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2), p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FC, FD, FC, D2))],
              "( %s e. %s <-> %s : %s --> LW )" % (FC, FD, FC, D2))
    c.st("sylibr", [ff, m2], "%s e. %s" % (FC, FD))
    p.done()


BXg = "( %s \" { X } )" % BR("D", "S", "T", "Z")


COHg = "A. b e. %s %s = %s" % (BXg, RX("D", "S", "T", "Z", ROOT("( F ` b )")), CX("D", "S", "T", "Z", "<. X , b >."))


KCYMK_H = ((("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), ("Z e. %s" % D2, "X e. %s" % LB("D", "S", "T", "Z")), ("F e. ( %s ^m %s )" % (CO("D", "S", "T", "Z"), BXg), COHg)),
           ("%s = Z" % PAR("D", "W"), "%s = <. E , ( i e. %s |-> ( W ` i ) ) >." % (RX("D", "S", "T", "Z", "X"), Qq)))


TRg = "( X LWm LamL y e. %s ( F ` y ) )" % BXg


KCYMK_C = "%s e. %s" % (TRg, CY("D", "S", "T", "W"))


def gen_kmcymk():
    p = P("kmcymk", "A tree built by the constructor from a label with the given root index values and coherent children asked for by their branches is a coherent tree with those root index values.")
    c = Ctx(p, KCYMK_H)
    co = kasm.apply(p, c, "kmcocl", KCYMK_H[0], "%s e. %s" % (TRg, CO("D", "S", "T", "Z")), {})
    pe = c.get("%s = Z" % PAR("D", "W"))
    rxe = c.get("%s = <. E , ( i e. %s |-> ( W ` i ) ) >." % (RX("D", "S", "T", "Z", "X"), Qq))
    PW = PAR("D", "W")
    coW = c.st("eleqtrrd", [co, c.st("syl", [pe, p.st("!cong", [], "( %s = Z -> %s = %s )" % (PW, CO("D", "S", "T", PW), CO("D", "S", "T", "Z")))], "%s = %s" % (CO("D", "S", "T", PW), CO("D", "S", "T", "Z")))],
               "%s e. %s" % (TRg, CO("D", "S", "T", PW)))
    HBg = "LamL y e. %s ( F ` y )" % BXg
    xV = c.st("elexd", [c.get("X e. %s" % LB("D", "S", "T", "Z"))], "X e. _V")
    bxV = c.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % BR("D", "S", "T", "Z")), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BR("D", "S", "T", "Z"), BXg))], "%s e. _V" % BXg)], "%s e. _V" % BXg)
    hV = c.st("syl2anc", [bxV, c.st("a1i", [p.st("rgenw", [p.st("fvex", [], "( F ` y ) e. _V")], "A. y e. %s ( F ` y ) e. _V" % BXg)], "A. y e. %s ( F ` y ) e. _V" % BXg),
                          p.st("lamlex", [], "( ( %s e. _V /\\ A. y e. %s ( F ` y ) e. _V ) -> %s e. _V )" % (BXg, BXg, HBg))], "%s e. _V" % HBg)
    rt = c.st("syl2anc", [xV, hV, p.st("lwmroot2g", [], "( ( X e. _V /\\ %s e. _V ) -> %s = X )" % (HBg, ROOT(TRg)))], "%s = X" % ROOT(TRg))
    r1 = c.st("syl", [pe, p.st("!cong", [], "( %s = Z -> %s = %s )" % (PW, RX("D", "S", "T", PW, ROOT(TRg)), RX("D", "S", "T", "Z", ROOT(TRg))))], "%s = %s" % (RX("D", "S", "T", PW, ROOT(TRg)), RX("D", "S", "T", "Z", ROOT(TRg))))
    r2 = c.st("syl", [rt, p.st("!cong", [], "( %s = X -> %s = %s )" % (ROOT(TRg), RX("D", "S", "T", "Z", ROOT(TRg)), RX("D", "S", "T", "Z", "X")))], "%s = %s" % (RX("D", "S", "T", "Z", ROOT(TRg)), RX("D", "S", "T", "Z", "X")))
    rx = c.st("eqtrd", [c.st("eqtrd", [r1, r2], "%s = %s" % (RX("D", "S", "T", PW, ROOT(TRg)), RX("D", "S", "T", "Z", "X"))), rxe], "%s = <. E , ( i e. %s |-> ( W ` i ) ) >." % (RX("D", "S", "T", PW, ROOT(TRg)), Qq))
    CYW = CY("D", "S", "T", "W")
    assert CYW == "{ t e. %s | %s = <. E , ( i e. %s |-> ( W ` i ) ) >. }" % (CO("D", "S", "T", PW), RX("D", "S", "T", PW, ROOT("t")), Qq), CYW
    el = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s = <. E , ( i e. %s |-> ( W ` i ) ) >. <-> %s = <. E , ( i e. %s |-> ( W ` i ) ) >. ) )" % (TRg, RX("D", "S", "T", PW, ROOT("t")), Qq, RX("D", "S", "T", PW, ROOT(TRg)), Qq))],
              "( %s e. %s <-> ( %s e. %s /\\ %s = <. E , ( i e. %s |-> ( W ` i ) ) >. ) )" % (TRg, CYW, TRg, CO("D", "S", "T", PW), RX("D", "S", "T", PW, ROOT(TRg)), Qq))
    c.st("sylibr", [c.st("jca", [coW, rx], "( %s e. %s /\\ %s = <. E , ( i e. %s |-> ( W ` i ) ) >. )" % (TRg, CO("D", "S", "T", PW), RX("D", "S", "T", PW, ROOT(TRg)), Qq)), el], KCYMK_C)
    p.done()


CJ, fJ = Co("J"), fo("J")


ZRz = ZR("D", "J", "z")


def gen_kmzrd2():
    p = P("kmzrd2", "A valuation with ` (/) ` at the recursive positions is a valuation.")
    c = Ctx(p, "z e. %s" % D2)
    zD = c.get("z e. %s" % D2)
    c3 = Ctx(p, (c.t, "v e. _om"))
    zf = c3.st("syl", [up(p, zD, "z e. %s" % D2, [c.H, c3.H]), p.st("elmapi", [], "( z e. %s -> z : _om --> LW )" % D2)], "z : _om --> LW")
    zv = c3.st("ffvelcdmd", [zf, c3.get("v e. _om")], "( z ` v ) e. LW")
    IFv = ZRz[len("( v e. _om |-> "):-2]
    ifl = c3.st("ifcld", [c3.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), zv], "%s e. LW" % IFv)
    zrf = p.st("fmptd", [ifl, p.st("eqid", [], "%s = %s" % (ZRz, ZRz))], "( %s -> %s : _om --> LW )" % (c.H, ZRz))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (ZRz, D2, ZRz))],
              "( %s e. %s <-> %s : _om --> LW )" % (ZRz, D2, ZRz))
    c.st("sylibr", [zrf, em], "%s e. %s" % (ZRz, D2))
    p.done()



def gen_kmutagr():
    p = P("kmutagr", "The constant values ` T ` and ` KMut ` agree on a set of names without the names of the formers.")
    UTt = UT("D", "T")
    c = Ctx(p, (("D e. _V", "T e. _V"), ("Y e. ~P _om", "( Y i^i %s ) = (/)" % NMS)))
    sD, tV, sY, nI = c.get("D e. _V"), c.get("T e. _V"), c.get("Y e. ~P _om"), c.get("( Y i^i %s ) = (/)" % NMS)
    uv = c.st("syl2anc", [sD, tV, p.st("kmutval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (UTt, UTbody("D", "T")))], "%s = %s" % (UTt, UTbody("D", "T")))
    c2 = Ctx(p, (c.t, "w e. Y"))
    ch = [c.H, c2.H]
    oY = c2.get("w e. Y")
    oo = c2.st("sseldd", [c2.st("syl", [up(p, sY, "Y e. ~P _om", ch), p.st("elpwi", [], "( Y e. ~P _om -> Y C_ _om )")], "Y C_ _om"), oY], "w e. _om")
    ne = c2.st("syl2anc", [up(p, nI, "( Y i^i %s ) = (/)" % NMS, ch), oY, p.st("disjel", [], "( ( ( Y i^i %s ) = (/) /\\ w e. Y ) -> -. w e. %s )" % (NMS, NMS))], "-. w e. %s" % NMS)
    IT = lambda n: "if ( %s e. %s , %s , ( T ` %s ) )" % (n, NMS, MTF("D", "T", KTG("D", n)), n)
    f1 = c2.st("fveq1d", [up(p, uv, "%s = %s" % (UTt, UTbody("D", "T")), ch)], "( %s ` w ) = ( %s ` w )" % (UTt, UTbody("D", "T")))
    f2 = c2.st("syl", [oo, p.st("fvmpt", [p.st("!cong", [], "( n = w -> %s = %s )" % (IT("n"), IT("w"))), p.st("eqid", [], "%s = %s" % (UTbody("D", "T"), UTbody("D", "T"))),
                                          p.st("ifex", [p.st("fvex", [], "%s e. _V" % MTF("D", "T", KTG("D", "w"))), p.st("fvex", [], "( T ` w ) e. _V")], "%s e. _V" % IT("w"))],
                                   "( w e. _om -> ( %s ` w ) = %s )" % (UTbody("D", "T"), IT("w")))], "( %s ` w ) = %s" % (UTbody("D", "T"), IT("w")))
    f3 = c2.st("iffalsed", [ne], "%s = ( T ` w )" % IT("w"))
    e = c2.st("eqtr2d", [c2.st("eqtrd", [f1, f2], "( %s ` w ) = %s" % (UTt, IT("w"))), f3], "( T ` w ) = ( %s ` w )" % UTt)
    p.st("ralrimiva", [e], "( %s -> A. w e. Y ( T ` w ) = ( %s ` w ) )" % (c.H, UTt))
    p.done()



if __name__ == "__main__":
    gen_kmchlw()
    gen_kmfcbfd()
    gen_kmcymk()
    gen_kmzrd2()
    gen_kmutagr()
    open("k40g.msrc", "w").write("\n".join(kh.L) + "\n")
