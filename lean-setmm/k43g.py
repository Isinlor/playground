#!/usr/bin/env python3
"""Step 4c, M4 (k43, seventh part), ported from k28p: the typing of the
constructors' values of a mutual block ( kmvcbtyp ).  The tree built by
constructor ` J ` is a coherent tree of its owner ` O ( J ) ` (hypothesis
` OWN ` ), each child a coherent tree of its branch's target former
( ` kmchcb ` ), so the body of the owner's value at the constructor's
result valuation contains it ( ` kmcymk ` ); with small elimination the
children only witness nonemptiness (choice, ` ac6sg ` ).  The owner's facts
come from the block-level hypotheses ( ` owner_facts ` ).
Writes k43g.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k15d import KIg, LL
from k24a import KXT, SH, KSB, NY, KCU, BDy, ROOT
from k24h import KSP_H, CONC as KSP_C
from k24m import KPVPOS_H, KPVPOS_C
from k24n import xtsh2
from k40a import (mpr, DM, MUT as UT, MLB as LB, MRP as RP, MVQ as VQ, MBR as BR, MVY as VY, MCX as CX, MCHV as CHV, MZR as ZR, MFI, MPAR, MCY, MCO as CO,
                  MRX as RX, MRXbody as RXbody, MVC as VCB, MVCbody as VCBbody, MFC as FCb, MVI)
from k40b import UTD3, FORM
from k40c import G3, G3R, g3_at
from k40f import KLAB_H, KLAB_C, SHv, SHw, PF, HSEM, KFIBFD_H, KSPF_H, KSPF_C, Z0 as Z0J, EVu
from k40g import KFCB_H, KCYMK_H, KCYMK_C
from k41h import NF, Os
from k42h import SPK, AGR, NMP, LABz, ZRz, CLA, UIV, NI, TGF, TGk, Qk, Ak, NNk
from k42l import HBRp
from k42d import HB1p, HCODp, TYKp
from k42m import OJ, Qq, NN, IC, SPJ, SRXa, SRXb, OWN, Bj, XTC
from k43f import KCHCB_H, KCHCB_C, Wn as Wy_, SHn

Dq = mpr("D")
Pp, Mm, Co, fo, NMS = Dq["P"], Dq["M"], Dq["C"], Dq["f"], Dq["NMS"]
CJ, fJ = Co("J"), fo("J")
Aa, I_ = Dq["A"](OJ), Dq["I"](OJ)
BJ = "( ( KBd ` %s ) ` %s )" % (CJ, Pp)
Gj = "( c' e. _om |-> ( %s KAg ( KSb ` <. %s , suc c' >. ) ) )" % (Bj, NN)
TYj = lambda kk: "( 1st ` ( 2nd ` ( <. %s , %s >. KTy %s ) ) )" % (Aa, Gj, kk)
TYJb = lambda x, kk="k'": "A. %s e. %s %s e. %s" % (kk, NN, KIg("( %s ` %s )" % (Gj, kk), x, "T"), KIg(TYj(kk), x, "T"))
TYJa = "A. x e. %s %s" % (XTC, TYJb("x"))
UTt = UT("D", "T")
CLAo = "( ( KCl ` %s ) ` (/) ) = 1o" % Aa
UIVo = "( U ` %s ) = %s" % (I_, MVI("D", "T", OJ))


def CY(D, S, T, z):
    return MCY(D, S, T, z, OJ)


def PAR(D, z):
    return MPAR(D, z, OJ)


FC = FCb("D", "J", "S", "T")
FCx = tsub(FC, {"z": "h"})
FIt = lambda e: MFI("D", "S", "T", e)
FIth = lambda e: tsub(FIt(e), {"z": "h"})
FIBth = lambda e: FIth(e)[len("( h e. %s |-> " % D2):-2]
IFZt = lambda e, W: tsub(FIBth(e), {"h": W})
FI, FIh = FIt(OJ), FIth(OJ)
IFz = FC[len("( z e. %s |-> " % D2):-2]
IFh = FCx[len("( h e. %s |-> " % D2):-2]
FIB, FIBh = FI[len("( z e. %s |-> " % D2):-2], FIBth(OJ)
XCP = KXT(CJ, Pp, "S", R0, "U")
for _L in (HBRp, HB1p, HCODp, TYKp):
    assert "m" not in _L.split()
HBRm, HB1m, HCODm, TYKm = ["A. m e. %s %s" % (XCP, tinst(_L, {"Z": "m"})) for _L in (HBRp, HB1p, HCODp, TYKp)]
HBRn, HB1n, HCODn, TYKn = [tinst(_L, {"Z": SHn}) for _L in (HBRp, HB1p, HCODp, TYKp)]
KVCB_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3),
          (("D e. _V", "J e. %s" % Mm, UTD3), ("%s e. _om" % Pp, OWN, FORM), (G3, "%s e. KEx" % CJ, KPS(CJ, PF))),
          ((HSEM, (G3R, "%s e. _om" % Mm, CLA), (UIV, ("Y e. ~P _om", AGR, NI), (NMP, TGF))), ((SPJ, SRXa, TYJa), ((HBRm, HB1m), SPK, (HCODm, TYKm)))))
KVCB_C = "( %s ` S ) e. %s" % (VCB("D", "J", "T", "U"), KIg(CJ, R0, "U"))
TGy = lambda b: TGk("( 1st ` %s )" % b)


def owner_facts(p, c):
    """the owner's facts of constructor J from the block-level hypotheses OWN , FORM , CLA , UIV"""
    g = c.get
    oN = rsp_at(p, c, "o", "J", Mm, lambda o: "%s e. %s" % (Os(o), NF), g(OWN), g("J e. %s" % Mm))
    A, Q, I = Dq["A"], Dq["Q"], Dq["I"]
    bd = lambda v: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (A(v), Q(v), KPS(A(v), "( %s +o %s )" % (Pp, Q(v))))
    x = rsp_at(p, c, "e", OJ, NF, bd, g(FORM), oN)
    out = {"%s e. KEx" % Aa: c.st("simp1d", [x], "%s e. KEx" % Aa), "%s e. _om" % Qq: c.st("simp2d", [x], "%s e. _om" % Qq), KPS(Aa, NN): c.st("simp3d", [x], KPS(Aa, NN))}
    out[CLAo] = rsp_at(p, c, "e", OJ, NF, lambda v: "( ( KCl ` %s ) ` (/) ) = 1o" % A(v), g(CLA), oN)
    out[UIVo] = rsp_at(p, c, "e", OJ, NF, lambda v: "( U ` %s ) = %s" % (I(v), MVI("D", "T", v)), g(UIV), oN)
    return out


for _v in ["z", "y", "a", "b", "t", "f", "d"]:
    assert _v not in set(tstr(KVCB_H).split()), _v


def gen_kmvcbtyp():
    p = P("kmvcbtyp", "The value of a constructor of a mutual block with recursive fields lies in the value of its type.")
    c = Ctx(p, KVCB_H)
    g = c.get
    sS, sT, sU = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3)
    sD, jM, ut = g("D e. _V"), g("J e. %s" % Mm), g(UTD3)
    of = owner_facts(p, c)
    sA, sP, sQ, kpa = of["%s e. KEx" % Aa], g("%s e. _om" % Pp), of["%s e. _om" % Qq], of[KPS(Aa, NN)]
    g3, cK, kpc = g(G3), g("%s e. KEx" % CJ), g(KPS(CJ, PF))
    uI, sY, agr, nI, nmp = of[UIVo], g("Y e. ~P _om"), g(AGR), g(NI), g(NMP)
    spj, srxa, tyja = g(SPJ), g(SRXa), g(TYJa)
    hbrm, hb1m, hcodm, tykm = g(HBRm), g(HB1m), g(HCODm), g(TYKm)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    nNN = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    nPF = c.st("syl2anc", [sP, fO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, fJ, PF))], "%s e. _om" % PF)
    jV, tV, uV = c.st("elexd", [jM], "J e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sU], "U e. _V")
    # the constructor's value at S
    vcb = c.st("syl2anc", [c.st("jca", [sD, jV], "( D e. _V /\\ J e. _V )"), c.st("jca", [tV, uV], "( T e. _V /\\ U e. _V )"),
                           p.st("kmvcval", [], "( ( ( D e. _V /\\ J e. _V ) /\\ ( T e. _V /\\ U e. _V ) ) -> %s = %s )" % (VCB("D", "J", "T", "U"), VCBbody("D", "J", "T", "U")))],
               "%s = %s" % (VCB("D", "J", "T", "U"), VCBbody("D", "J", "T", "U")))
    CUU = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (CJ, PF, FC, R0)
    CUx = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (CJ, PF, FCx, R0)
    body_s = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , U >. >. >. >. )" % (CJ, PF, FCb("D", "J", "s", "T"), R0)
    assert VCBbody("D", "J", "T", "U") == "( s e. %s |-> %s )" % (D1, body_s)
    v1 = c.st("fveq1d", [vcb], "( %s ` S ) = ( %s ` S )" % (VCB("D", "J", "T", "U"), VCBbody("D", "J", "T", "U")))
    v2 = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (body_s, CUU)), p.st("eqid", [], "%s = %s" % (VCBbody("D", "J", "T", "U"), VCBbody("D", "J", "T", "U"))),
                                         p.st("fvex", [], "%s e. _V" % CUU)], "( S e. %s -> ( %s ` S ) = %s )" % (D1, VCBbody("D", "J", "T", "U"), CUU))], "( %s ` S ) = %s" % (VCBbody("D", "J", "T", "U"), CUU))
    fcx = p.st("cbvmptv", [p.st("!cong", [], "( z = h -> %s = %s )" % (IFz, IFh))], "%s = %s" % (FC, FCx))
    v3 = c.st("a1i", [p.st("ax-mp", [fcx, p.st("!cong", [], "( %s = %s -> %s = %s )" % (FC, FCx, CUU, CUx))], "%s = %s" % (CUU, CUx))], "%s = %s" % (CUU, CUx))
    vS = c.st("eqtrd", [c.st("eqtrd", [v1, v2], "( %s ` S ) = %s" % (VCB("D", "J", "T", "U"), CUU)), v3], "( %s ` S ) = %s" % (VCB("D", "J", "T", "U"), CUx))
    fcD0 = kasm.apply(p, c, "kmfcbfd", KFCB_H, "%s e. %s" % (FC, FD), {})
    fcD = c.st("eqeltrrd", [c.st("a1i", [fcx], "%s = %s" % (FC, FCx)), fcD0], "%s e. %s" % (FCx, FD))
    fih = p.st("cbvmptv", [p.st("!cong", [], "( z = h -> %s = %s )" % (FIB, FIBh))], "%s = %s" % (FI, FIh))
    fiD = kasm.apply(p, c, "kmfibfd", tinst(KFIBFD_H, {"E": OJ}), "%s e. %s" % (FI, FD), {"%s e. _om" % Qq: sQ})
    CUS = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (Aa, NN, FI, R0)
    VIB = lambda D_, T_: MVI(D_, T_, OJ)
    ojV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % OJ)], "%s e. _V" % OJ)
    vs = c.st("syl3anc", [sS, sD, c.st("jca", [tV, ojV], "( T e. _V /\\ %s e. _V )" % OJ), p.st("kmvibs", [], "( ( S e. %s /\\ D e. _V /\\ ( T e. _V /\\ %s e. _V ) ) -> ( %s ` S ) = %s )" % (D1, OJ, VIB("D", "T"), CUS))], "( %s ` S ) = %s" % (VIB("D", "T"), CUS))
    uis = c.st("eqtrd", [c.st("fveq1d", [uI], "( ( U ` %s ) ` S ) = ( %s ` S )" % (I_, VIB("D", "T"))), vs], "( ( U ` %s ) ` S ) = %s" % (I_, CUS))
    bjK = c.st("syl3anc", [cK, nPF, kpc, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CJ, PF, KPS(CJ, PF), Bj))], "%s e. KEx" % Bj)
    SPH = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, Bj)
    sph = c.st("simplld", [spj], SPH)
    spn = c.st("simplrd", [spj], "( %s KSp %s ) = %s" % (Bj, NN, IC))
    SPP = "A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( %s +o w ) >." % (Pp, Bj, Qq, fJ)
    spp = c.st("simprld", [spj], SPP)
    NMB = "A. o e. %s ( ( KNm ` ( %s KAg o ) ) ` Y ) = 1o" % (NN, Bj)
    nmb = c.st("simprrd", [spj], NMB)
    SHG = "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( %s ` k ) )" % (NN, NN, NN, Bj, Gj)
    shg = c.st("syl", [nNN, p.st("kgsh", [], "( %s e. _om -> %s )" % (NN, SHG))], SHG)
    GKX = "A. k e. %s ( %s ` k ) e. KEx" % (NN, Gj)
    gkx = c.st("syl3anc", [bjK, nNN, sph, p.st("kgkx", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (Bj, NN, SPH, GKX))], GKX)
    NMG = "A. k e. %s ( ( KNm ` ( %s ` k ) ) ` Y ) = 1o" % (NN, Gj)

    def pnm(c2):
        ch = [c.H, c2.H]
        kN = c2.get("d e. %s" % NN)
        nN2 = up(p, nNN, "%s e. _om" % NN, ch)
        ko = c2.st("syl2anc", [kN, nN2, p.st("elnn", [], "( ( d e. %s /\\ %s e. _om ) -> d e. _om )" % (NN, NN))], "d e. _om")
        SBN = "( KSb ` <. %s , suc d >. )" % NN
        IT = lambda x: "( %s KAg ( KSb ` <. %s , suc %s >. ) )" % (Bj, NN, x)
        gk = c2.st("syl", [ko, p.st("fvmpt", [p.st("!cong", [], "( c' = d -> %s = %s )" % (IT("c'"), IT("d"))), p.st("eqid", [], "%s = %s" % (Gj, Gj)), p.st("ovex", [], "%s e. _V" % IT("d"))],
                                        "( d e. _om -> ( %s ` d ) = %s )" % (Gj, IT("d")))], "( %s ` d ) = %s" % (Gj, IT("d")))
        sre = c2.st("syl2anc", [nN2, kN, p.st("ksbreg", [], "( ( %s e. _om /\\ d e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = d ) )" % (NN, NN, SBN, NN, NN, SBN))],
                    "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = d )" % (SBN, NN, NN, SBN))
        sN = c2.st("simpld", [sre], "%s e. %s" % (SBN, NN))
        nm = rsp_at(p, c2, "o", SBN, NN, lambda o: "( ( KNm ` ( %s KAg %s ) ) ` Y ) = 1o" % (Bj, o), up(p, nmb, NMB, ch), sN)
        return c2.st("eqtrd", [c2.st("fveq1d", [c2.st("fveq2d", [gk], "( KNm ` ( %s ` d ) ) = ( KNm ` %s )" % (Gj, IT("d")))], "( ( KNm ` ( %s ` d ) ) ` Y ) = ( ( KNm ` %s ) ` Y )" % (Gj, IT("d"))), nm],
                       "( ( KNm ` ( %s ` d ) ) ` Y ) = 1o" % Gj)
    nmg = ral_intro(p, c, "k", "d", NN, lambda k: "( ( KNm ` ( %s ` %s ) ) ` Y ) = 1o" % (Gj, k), pnm)
    agK = c.st("simprd", [c.st("syl3anc", [bjK, nNN, sph, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (Bj, NN, SPH, Bj, NN, NN, Bj))],
                                    "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (Bj, NN, NN, Bj))], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, Bj))
    agu = c.st("syl2anc", [c.st("jca", [sD, tV], "( D e. _V /\\ T e. _V )"), c.st("jca", [sY, nI], "( Y e. ~P _om /\\ %s )" % NI),
                           p.st("kmutagr", [], "( ( ( D e. _V /\\ T e. _V ) /\\ ( Y e. ~P _om /\\ %s ) ) -> A. w e. Y ( T ` w ) = ( %s ` w ) )" % (NI, UTt))],
               "A. w e. Y ( T ` w ) = ( %s ` w )" % UTt)
    agu = c.st("sylib", [agu, p.st("cbvralvw", [p.st("!cong", [], "( w = o -> ( ( T ` w ) = ( %s ` w ) <-> ( T ` o ) = ( %s ` o ) ) )" % (UTt, UTt))],
                                   "( A. w e. Y ( T ` w ) = ( %s ` w ) <-> A. o e. Y ( T ` o ) = ( %s ` o ) )" % (UTt, UTt))],
               "A. o e. Y ( T ` o ) = ( %s ` o )" % UTt)
    qsN = c.st("syl2anc", [sQ, sP, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))
    kpcP = c.st("mpd", [kpc, c.st("syl", [c.st("syl2anc", [sP, fO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, PF))], "%s C_ %s" % (Pp, PF)),
                                         p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, PF, KPS(CJ, PF), KPS(CJ, Pp)))], "( %s -> %s )" % (KPS(CJ, PF), KPS(CJ, Pp)))], KPS(CJ, Pp))
    kpaP = c.st("mpd", [kpa, c.st("syl", [c.st("syl2anc", [sP, sQ, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN)),
                                         p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NN, KPS(Aa, NN), KPS(Aa, Pp)))], "( %s -> %s )" % (KPS(Aa, NN), KPS(Aa, Pp)))], KPS(Aa, Pp))
    XN = "( ( ( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) ) -> %s = %s )" % (
        D1, R0, D2, D3, D3, CJ, Pp, KPS(CJ, Pp), AGR, NMP, KXT(CJ, Pp, "S", R0, "T"), KXT(CJ, Pp, "S", R0, "U"))
    xn = c.st("syl2anc", [c.st("jca", [c.st("jca", [sS, r0], "( S e. %s /\\ %s e. %s )" % (D1, R0, D2)), c.st("jca", [sT, sU], "( T e. %s /\\ U e. %s )" % (D3, D3))],
                                     "( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (D1, R0, D2, D3, D3)),
                          c.st("jca", [c.st("3jca", [cK, sP, kpcP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, Pp, KPS(CJ, Pp))), c.st("3jca", [sY, agr, nmp], "( Y e. ~P _om /\\ %s /\\ %s )" % (AGR, NMP))],
                                "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) )" % (CJ, Pp, KPS(CJ, Pp), AGR, NMP)), p.st("kxtnm", [], XN)],
              "%s = %s" % (KXT(CJ, Pp, "S", R0, "T"), KXT(CJ, Pp, "S", R0, "U")))
    bdc = c.st("syl2anc", [c.st("jca", [cK, kpcP], "( %s e. KEx /\\ %s )" % (CJ, KPS(CJ, Pp))), c.st("jca", [sP, fO], "( %s e. _om /\\ %s e. _om )" % (Pp, fJ)),
                           p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> ( ( KBd ` %s ) ` %s ) = %s )" % (CJ, KPS(CJ, Pp), Pp, fJ, BJ, fJ, Bj))],
               "( ( KBd ` %s ) ` %s ) = %s" % (BJ, fJ, Bj))
    BX = "( %s \" { %s } )" % (BR("D", "S", "T", SHv), LABz)
    COv = CO("D", "S", "T", SHv)
    CH = lambda y: CHV("D", "J", "S", "T", "z", y)
    TR = "( %s LWm LamL y e. %s %s )" % (LABz, BX, CH("y"))
    IFZ = lambda W: tsub(FIBh, {"h": W})

    def pz(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        zX = c2.get("z e. %s" % XTC)
        zD = c2.st("simpld", [xtsh2(p, c2, CJ, L2(cK, "%s e. KEx" % CJ), R0, L2(r0, "%s e. %s" % (R0, D2)), PF, L2(nPF, "%s e. _om" % PF), L2(kpc, KPS(CJ, PF)), "U", L2(sU, "U e. %s" % D3), "z", zX)],
                   "z e. %s" % D2)
        # the parameters' valuation of z , and the semantic hypotheses there
        MKS = {"R": R0, "T": "U", "E": CJ, "N": Pp, "K": fJ, "X": "z"}
        ks0 = kasm.apply(p, c2, "kxtsplit", tinst(KSP_H, MKS), tsub(KSP_C, MKS),
                         {"%s e. %s" % (R0, D2): L2(r0, "%s e. %s" % (R0, D2)), "%s e. KEx" % BJ: L2(bK, "%s e. KEx" % BJ), "%s e. _om" % fJ: L2(fO, "%s e. _om" % fJ)})
        shw0 = c2.st("simpld", [ks0], "%s e. %s" % (SHw, XCP))
        swn = p.st("cbvmptv", [p.st("!cong", [], "( w = n -> ( z ` ( %s +o w ) ) = ( z ` ( %s +o n ) ) )" % (fJ, fJ))], "%s = %s" % (SHw, SHn))
        shn0 = c2.st("eqeltrrd", [c2.st("a1i", [swn], "%s = %s" % (SHw, SHn)), shw0], "%s e. %s" % (SHn, XCP))
        semn = {}
        for lab_, L_, Ln_ in ((hbrm, HBRm, HBRn), (hb1m, HB1m, HB1n), (hcodm, HCODm, HCODn), (tykm, TYKm, TYKn)):
            semn[Ln_] = rsp_at(p, c2, "m", SHn, XCP, lambda m, L_=L_: tinst(L_[len("A. m e. %s " % XCP):], {"m": m}), L2(lab_, L_), shn0)
        srx = rsp_at(p, c2, "x", "z", XTC, SRXb, L2(srxa, SRXa), zX)
        tyj = rsp_at(p, c2, "x", "z", XTC, TYJb, L2(tyja, TYJa), zX)
        # the children at every branch
        def py(c3):
            return kasm.apply(p, c3, "kmchcb", KCHCB_H, KCHCB_C, dict((k_, up(p, v_, k_, [c2.H, c3.H])) for k_, v_ in semn.items()))
        KC = lambda y: tsub(KCHCB_C, {"y": y})
        kch = ral_intro(p, c2, "y", "y", BX, KC, py)
        lab = kasm.apply(p, c2, "kmlabcb", KLAB_H, KLAB_C, {})
        lL = c2.st("simpld", [lab], "%s e. %s" % (LABz, LB("D", "S", "T", SHv)))
        vq = c2.st("simprd", [lab], "%s = %s" % (VQ("D", "S", "T", SHv, LABz), ZRz))
        # FC at z
        fc1 = c2.st("syl", [zD, p.st("fvmpt", [p.st("!cong", [], "( h = z -> %s = %s )" % (IFh, IFz)), p.st("eqid", [], "%s = %s" % (FCx, FCx)),
                                                p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("ovex", [], "%s e. _V" % TR)], "%s e. _V" % IFz)],
                                         "( z e. %s -> ( %s ` z ) = %s )" % (D2, FCx, IFz))], "( %s ` z ) = %s" % (FCx, IFz))
        # the result type's value at z (kspfi)
        M5 = {"A": Aa, "N": NN, "F": FI, "R": "z", "G": Gj, "B": Bj, "E": OJ}
        Z0j = tsub(Z0J, M5)
        gV = c2.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % Gj)], "%s e. _V" % Gj)
        ty3 = c2.st("sylib", [tyj, p.st("cbvralvw", [p.st("!cong", [], "( k' = k -> ( %s <-> %s ) )" % (TYJb("z")[len("A. k' e. %s " % NN):], TYJb("z", "k")[len("A. k e. %s " % NN):]))],
                                       "( %s <-> %s )" % (TYJb("z"), TYJb("z", "k")))], TYJb("z", "k"))
        Hs = tinst(KSPF_H, M5)
        facts = {"z e. %s" % D2: zD, "%s e. _V" % Gj: gV, "%s e. %s" % (FI, FD): L2(fiD, "%s e. %s" % (FI, FD)), "( ( U ` %s ) ` S ) = %s" % (I_, CUS): L2(uis, "( ( U ` %s ) ` S ) = %s" % (I_, CUS)),
                 "%s e. _om" % NN: L2(nNN, "%s e. _om" % NN), "%s e. KEx" % Bj: L2(bjK, "%s e. KEx" % Bj), SPH: L2(sph, SPH), "( %s KSp %s ) = %s" % (Bj, NN, IC): L2(spn, "( %s KSp %s ) = %s" % (Bj, NN, IC)),
                 SHG: L2(shg, SHG), GKX: L2(gkx, GKX), NMG: L2(nmg, NMG), TYJb("z", "k"): ty3, CLAo: L2(of[CLAo], CLAo), "%s e. KEx" % Aa: L2(sA, "%s e. KEx" % Aa), KPS(Aa, NN): L2(kpa, KPS(Aa, NN))}
        miss = kasm.missing(c2, Hs, facts)
        assert not miss, miss
        KSPC = tsub(KSPF_C, M5)
        assert KSPC == "( %s e. %s /\\ %s = ( %s ` %s ) )" % (Z0j, KXT(Aa, NN, "S", R0, "T"), KIg(Bj, "z", "U"), FI, Z0j), KSPC
        sf = kasm.apply(p, c2, "kmspfi", Hs, KSPC, facts)
        z0X = c2.st("simpld", [sf], "%s e. %s" % (Z0j, KXT(Aa, NN, "S", R0, "T")))
        kib = c2.st("simprd", [sf], "%s = ( %s ` %s )" % (KIg(Bj, "z", "U"), FI, Z0j))
        z0D = c2.st("simpld", [xtsh2(p, c2, Aa, L2(sA, "%s e. KEx" % Aa), R0, L2(r0, "%s e. %s" % (R0, D2)), NN, L2(nNN, "%s e. _om" % NN), L2(kpa, KPS(Aa, NN)), "T", L2(sT, "T e. %s" % D3), Z0j, z0X)],
                    "%s e. %s" % (Z0j, D2))
        fihe = c2.st("a1i", [fih], "%s = %s" % (FI, FIh))

        def fi_at(cc, chc, W, Wl, e_=OJ):
            """( H -> ( FIt ( e_ ) ` W ) = body at W )"""
            fe = p.st("cbvmptv", [p.st("!cong", [], "( z = h -> %s = %s )" % (FIt(e_)[len("( z e. %s |-> " % D2):-2], FIBth(e_)))], "%s = %s" % (FIt(e_), FIth(e_)))
            e1 = cc.st("fveq1d", [cc.st("a1i", [fe], "%s = %s" % (FIt(e_), FIth(e_)))], "( %s ` %s ) = ( %s ` %s )" % (FIt(e_), W, FIth(e_), W))
            CYW = MCY("D", "S", "T", W, e_)
            e2 = cc.st("syl", [Wl, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> %s = %s )" % (W, FIBth(e_), IFZt(e_, W))), p.st("eqid", [], "%s = %s" % (FIth(e_), FIth(e_))),
                                                  p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % CYW),
                                                                p.st("rabex", [p.st("fvex", [], "%s e. _V" % CO("D", "S", "T", MPAR("D", W, e_)))], "%s e. _V" % CYW)], "%s e. _V" % IFZt(e_, W))],
                                           "( %s e. %s -> ( %s ` %s ) = %s )" % (W, D2, FIth(e_), W, IFZt(e_, W)))], "( %s ` %s ) = %s" % (FIth(e_), W, IFZt(e_, W)))
            return cc.st("eqtrd", [e1, e2], "( %s ` %s ) = %s" % (FIt(e_), W, IFZt(e_, W)))
        fiz = fi_at(c2, ch2, Z0j, z0D)
        # the parameters of Z0
        POSH = lambda cc, ch, C, Cl: kasm.apply(p, cc, "kpvpos", tinst(KPVPOS_H, {"R": "z", "N": NN, "G": Gj, "B": Bj, "C": C}), tsub(KPVPOS_C, {"R": "z", "N": NN, "G": Gj, "B": Bj, "C": C}),
                                             {"z e. %s" % D2: up(p, zD, "z e. %s" % D2, ch[1:]), "%s e. _om" % NN: up(p, nNN, "%s e. _om" % NN, ch), "%s e. _V" % Gj: up(p, gV, "%s e. _V" % Gj, ch[1:]),
                                              SHG: up(p, shg, SHG, [c.H] + ch[1:]), GKX: up(p, gkx, GKX, [c.H] + ch[1:]), "%s e. %s" % (C, NN): Cl})
        HP = "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ %s e. %s )" % (D1, R0, D2, D3, Aa, KPS(Aa, NN), Pp, Qq, Z0j, KXT(Aa, NN, "S", R0, "T"))
        hp = kasm.build(p, c2, (((("S e. %s" % D1, "%s e. %s" % (R0, D2), "T e. %s" % D3)), (("%s e. KEx" % Aa, KPS(Aa, NN)), ("%s e. _om" % Pp, "%s e. _om" % Qq))), "%s e. %s" % (Z0j, KXT(Aa, NN, "S", R0, "T"))),
                        {"%s e. %s" % (R0, D2): L2(r0, "%s e. %s" % (R0, D2)), "%s e. %s" % (Z0j, KXT(Aa, NN, "S", R0, "T")): z0X,
                         "%s e. KEx" % Aa: L2(sA, "%s e. KEx" % Aa), KPS(Aa, NN): L2(kpa, KPS(Aa, NN)), "%s e. _om" % Qq: L2(sQ, "%s e. _om" % Qq)})
        PW = PAR("D", Z0j)
        pwX = c2.st("syl", [hp, p.st("kparxt", [], "( %s -> %s e. %s )" % (HP, PW, KXT(Aa, Pp, "S", R0, "T")))], "%s e. %s" % (PW, KXT(Aa, Pp, "S", R0, "T")))
        ks = kasm.apply(p, c2, "kxtsplit", tinst(KSP_H, {"R": R0, "T": "U", "E": CJ, "N": Pp, "K": fJ, "X": "z"}), tsub(KSP_C, {"R": R0, "T": "U", "E": CJ, "N": Pp, "K": fJ, "X": "z"}),
                        {"%s e. %s" % (R0, D2): L2(r0, "%s e. %s" % (R0, D2)), "%s e. KEx" % BJ: L2(bK, "%s e. KEx" % BJ), "%s e. _om" % fJ: L2(fO, "%s e. _om" % fJ)})
        shwP = c2.st("simpld", [ks], "%s e. %s" % (SHw, KXT(CJ, Pp, "S", R0, "U")))
        shwT = c2.st("eleqtrrd", [shwP, L2(xn, "%s = %s" % (KXT(CJ, Pp, "S", R0, "T"), KXT(CJ, Pp, "S", R0, "U")))], "%s e. %s" % (SHw, KXT(CJ, Pp, "S", R0, "T")))

        def ppar(c6):
            ch = [c.H, c2.H, c6.H]
            L = lambda lab, st: up(p, lab, st, ch)
            dP = c6.get("d e. %s" % Pp)
            sP2, sQ2 = L(sP, "%s e. _om" % Pp), L(sQ, "%s e. _om" % Qq)
            do = c6.st("syl2anc", [dP, sP2, p.st("elnn", [], "( ( d e. %s /\\ %s e. _om ) -> d e. _om )" % (Pp, Pp))], "d e. _om")
            l = c6.st("syl", [do, p.st("fvmpt", [p.st("!cong", [], "( w = d -> ( z ` ( %s +o w ) ) = ( z ` ( %s +o d ) ) )" % (fJ, fJ)), p.st("eqid", [], "%s = %s" % (SHw, SHw)), p.st("fvex", [], "( z ` ( %s +o d ) ) e. _V" % fJ)],
                                             "( d e. _om -> ( %s ` d ) = ( z ` ( %s +o d ) ) )" % (SHw, fJ))], "( %s ` d ) = ( z ` ( %s +o d ) )" % (SHw, fJ))
            r = c6.st("syl", [do, p.st("fvmpt", [p.st("!cong", [], "( w = d -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o d ) ) )" % (Z0j, Qq, Z0j, Qq)), p.st("eqid", [], "%s = %s" % (PW, PW)), p.st("fvex", [], "( %s ` ( %s +o d ) ) e. _V" % (Z0j, Qq))],
                                             "( d e. _om -> ( %s ` d ) = ( %s ` ( %s +o d ) ) )" % (PW, Z0j, Qq))], "( %s ` d ) = ( %s ` ( %s +o d ) )" % (PW, Z0j, Qq))
            qd1 = c6.st("mpd", [dP, c6.st("syl2anc", [sP2, sQ2, p.st("nnaordi", [], "( ( %s e. _om /\\ %s e. _om ) -> ( d e. %s -> ( %s +o d ) e. ( %s +o %s ) ) )" % (Pp, Qq, Pp, Qq, Qq, Pp))],
                                             "( d e. %s -> ( %s +o d ) e. ( %s +o %s ) )" % (Pp, Qq, Qq, Pp))], "( %s +o d ) e. ( %s +o %s )" % (Qq, Qq, Pp))
            qd = c6.st("eleqtrd", [qd1, c6.st("syl2anc", [sQ2, sP2, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = %s )" % (Qq, Pp, Qq, Pp, NN))], "( %s +o %s ) = %s" % (Qq, Pp, NN))], "( %s +o d ) e. %s" % (Qq, NN))
            QD = "( %s +o d )" % Qq
            ps = POSH(c6, ch, QD, qd)
            sh = rsp_at(p, c6, "w", "d", Pp, lambda w: "( %s KAg ( %s +o %s ) ) = <. (/) , ( %s +o %s ) >." % (Bj, Qq, w, fJ, w), L(spp, SPP), dP)
            FD_ = "( %s +o d )" % fJ
            kb1 = c6.st("fveq1d", [c6.st("fveq2d", [sh], "( KI ` ( %s KAg %s ) ) = ( KI ` <. (/) , %s >. )" % (Bj, QD, FD_))], "%s = %s" % (KIg("( %s KAg %s )" % (Bj, QD), "z", "T"), KIg("<. (/) , %s >." % FD_, "z", "T")))
            kb2 = c6.st("syl", [c6.st("3jca", [L(sS, "S e. %s" % D1), up(p, zD, "z e. %s" % D2, [c2.H, c6.H]), L(sT, "T e. %s" % D3)], "( S e. %s /\\ z e. %s /\\ T e. %s )" % (D1, D2, D3)),
                                p.st("kibt", [p.st("ovex", [], "%s e. _V" % FD_)], "( ( S e. %s /\\ z e. %s /\\ T e. %s ) -> %s = ( z ` %s ) )" % (D1, D2, D3, KIg("<. (/) , %s >." % FD_, "z", "T"), FD_))],
                        "%s = ( z ` %s )" % (KIg("<. (/) , %s >." % FD_, "z", "T"), FD_))
            chain = r
            for lab_, rhs in [(ps, KIg("( %s KAg %s )" % (Bj, QD), "z", "T")), (kb1, KIg("<. (/) , %s >." % FD_, "z", "T")), (kb2, "( z ` %s )" % FD_)]:
                chain = c6.st("eqtrd", [chain, lab_], "( %s ` d ) = %s" % (PW, rhs))
            return c6.st("eqtr4d", [l, chain], "( %s ` d ) = ( %s ` d )" % (SHw, PW))
        pa = ral_intro(p, c2, "a", "d", Pp, lambda a: "( %s ` %s ) = ( %s ` %s )" % (SHw, a, PW, a), ppar)
        XH = ((("S e. %s" % D1, "%s e. %s" % (R0, D2), "T e. %s" % D3), ("%s e. KEx" % CJ, "%s e. KEx" % Aa, "%s e. _om" % Pp), (KPS(CJ, Pp), KPS(Aa, Pp))),
              ("%s e. %s" % (SHw, KXT(CJ, Pp, "S", R0, "T")), "%s e. %s" % (PW, KXT(Aa, Pp, "S", R0, "T")), "A. a e. %s ( %s ` a ) = ( %s ` a )" % (Pp, SHw, PW)))
        xe = kasm.apply(p, c2, "kxteq", XH, "%s = %s" % (SHw, PW), {"%s e. %s" % (R0, D2): L2(r0, "%s e. %s" % (R0, D2)), KPS(CJ, Pp): L2(kpcP, KPS(CJ, Pp)), KPS(Aa, Pp): L2(kpaP, KPS(Aa, Pp)),
                                                                  "%s e. %s" % (SHw, KXT(CJ, Pp, "S", R0, "T")): shwT, "%s e. %s" % (PW, KXT(Aa, Pp, "S", R0, "T")): pwX, "A. a e. %s ( %s ` a ) = ( %s ` a )" % (Pp, SHw, PW): pa,
                                                                  "%s e. KEx" % Aa: L2(sA, "%s e. KEx" % Aa)})
        cbvw = p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( z ` ( %s +o w ) ) = ( z ` ( %s +o v ) ) )" % (fJ, fJ))], "%s = %s" % (SHw, SHv))
        pe0 = c2.st("eqtr3d", [xe, c2.st("a1i", [cbvw], "%s = %s" % (SHw, SHv))], "%s = %s" % (PW, SHv))
        shvD = c2.st("eqeltrrid", [cbvw, c2.st("syl2anc", [zD, L2(fO, "%s e. _om" % fJ), p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, SHw, D2))], "%s e. %s" % (SHw, D2))],
                       "%s e. %s" % (SHv, D2))
        # the root index values of the label
        RXb = RXbody("D", "S", "T", SHv, LABz)
        rxv = c2.st("syl", [c2.st("jca", [c2.st("jca", [L2(sD, "D e. _V"), c2.st("elexd", [L2(sS, "S e. %s" % D1)], "S e. _V")], "( D e. _V /\\ S e. _V )"),
                                          c2.st("3jca", [L2(tV, "T e. _V"), c2.st("elexd", [shvD], "%s e. _V" % SHv), c2.st("elexd", [lL], "%s e. _V" % LABz)], "( T e. _V /\\ %s e. _V /\\ %s e. _V )" % (SHv, LABz))],
                               "( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V /\\ %s e. _V ) )" % (SHv, LABz)),
                            p.st("kmrxval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V /\\ %s e. _V ) ) -> %s = %s )" % (SHv, LABz, RX("D", "S", "T", SHv, LABz), RXb))],
                    "%s = %s" % (RX("D", "S", "T", SHv, LABz), RXb))
        X1z = "( 1st ` %s )" % LABz
        TUz = "( %s KTu %s )" % (ZRz, fJ)
        o1z = c2.st("syl2anc", [L2(jV, "J e. _V"), c2.st("a1i", [p.st("ovex", [], "%s e. _V" % TUz)], "%s e. _V" % TUz), p.st("op1stg", [], "( ( J e. _V /\\ %s e. _V ) -> %s = J )" % (TUz, X1z))], "%s = J" % X1z)
        RXb1 = RXb.replace(X1z, "J")
        RXb2 = RXb1.replace(VQ("D", "S", "T", SHv, LABz), ZRz)
        RXb3 = RXb2.replace("( ( KBd ` %s ) ` %s )" % (BJ, fJ), Bj)
        KIZ = lambda i, t: KIg("( %s KAg %s )" % (Bj, i), ZRz, t)
        RXb3i = "( i e. %s |-> %s )" % (Qq, KIZ("i", UTt))
        assert RXb3 == "<. %s , %s >." % (OJ, RXb3i), (RXb3, KIZ("i", UTt))
        x1 = c2.st("syl", [o1z, p.st("!cong", [], "( %s = J -> %s = %s )" % (X1z, RXb, RXb1))], "%s = %s" % (RXb, RXb1))
        x2 = c2.st("syl", [vq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (VQ("D", "S", "T", SHv, LABz), ZRz, RXb1, RXb2))], "%s = %s" % (RXb1, RXb2))
        x3 = c2.st("syl", [L2(bdc, "( ( KBd ` %s ) ` %s ) = %s" % (BJ, fJ, Bj)), p.st("!cong", [], "( ( ( KBd ` %s ) ` %s ) = %s -> %s = %s )" % (BJ, fJ, Bj, RXb2, RXb3))], "%s = %s" % (RXb2, RXb3))
        rxe = c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [rxv, x1], "%s = %s" % (RX("D", "S", "T", SHv, LABz), RXb1)), x2], "%s = %s" % (RX("D", "S", "T", SHv, LABz), RXb2)), x3],
                    "%s = %s" % (RX("D", "S", "T", SHv, LABz), RXb3))
        zrD = c2.st("syl", [zD, p.st("kmzrd2", [], "( z e. %s -> %s e. %s )" % (D2, ZRz, D2))], "%s e. %s" % (ZRz, D2))

        def pidx(c6):
            ch = [c.H, c2.H, c6.H]
            L = lambda lab, st: up(p, lab, st, ch)
            dQ = c6.get("d e. %s" % Qq)
            dN = c6.st("sseldd", [L(qsN, "%s C_ %s" % (Qq, NN)), dQ], "d e. %s" % NN)
            aK = rsp_at(p, c6, "o", "d", NN, lambda o: "( %s KAg %s ) e. KEx" % (Bj, o), L(agK, "A. o e. %s ( %s KAg o ) e. KEx" % (NN, Bj)), dN)
            an = rsp_at(p, c6, "o", "d", NN, lambda o: "( ( KNm ` ( %s KAg %s ) ) ` Y ) = 1o" % (Bj, o), L(nmb, NMB), dN)
            km = c6.st("syl3anc", [c6.st("3jca", [aK, L(sY, "Y e. ~P _om"), an], "( ( %s KAg d ) e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` ( %s KAg d ) ) ` Y ) = 1o )" % (Bj, Bj)),
                                   c6.st("jca", [L(sS, "S e. %s" % D1), up(p, zrD, "%s e. %s" % (ZRz, D2), [c2.H, c6.H])], "( S e. %s /\\ %s e. %s )" % (D1, ZRz, D2)),
                                   c6.st("jca", [c6.st("jca", [L(sT, "T e. %s" % D3), L(ut, UTD3)], "( T e. %s /\\ %s e. %s )" % (D3, UTt, D3)), L(agu, "A. o e. Y ( T ` o ) = ( %s ` o )" % UTt)],
                                         "( ( T e. %s /\\ %s e. %s ) /\\ A. o e. Y ( T ` o ) = ( %s ` o ) )" % (D3, UTt, D3, UTt)),
                                   p.st("kinmo", [], "( ( ( ( %s KAg d ) e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` ( %s KAg d ) ) ` Y ) = 1o ) /\\ ( S e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ %s e. %s ) /\\ A. o e. Y ( T ` o ) = ( %s ` o ) ) ) -> %s = %s )" % (
                                       Bj, Bj, D1, ZRz, D2, D3, UTt, D3, UTt, KIZ("d", "T"), KIZ("d", UTt)))], "%s = %s" % (KIZ("d", "T"), KIZ("d", UTt)))
            sr = rsp_at(p, c6, "i", "d", Qq, lambda i: "%s = %s" % (KIg("( %s KAg %s )" % (Bj, i), "z", "T"), KIZ(i, "T")), up(p, srx, SRXb("z"), [c2.H, c6.H]), dQ)
            ps = POSH(c6, ch, "d", dN)
            e = c6.st("eqtrd", [c6.st("eqtrd", [ps, sr], "( %s ` d ) = %s" % (Z0j, KIZ("d", "T"))), km], "( %s ` d ) = %s" % (Z0j, KIZ("d", UTt)))
            return c6.st("eqcomd", [e], "%s = ( %s ` d )" % (KIZ("d", UTt), Z0j))
        c6i = Ctx(p, (c2.t, "d e. %s" % Qq))
        pi = pidx(c6i)
        mix = p.st("mpteq2dva", [pi], "( %s -> ( d e. %s |-> %s ) = ( d e. %s |-> ( %s ` d ) ) )" % (c2.H, Qq, KIZ("d", UTt), Qq, Z0j))
        cv1 = p.st("cbvmptv", [p.st("!cong", [], "( i = d -> %s = %s )" % (KIZ("i", UTt), KIZ("d", UTt)))], "( i e. %s |-> %s ) = ( d e. %s |-> %s )" % (Qq, KIZ("i", UTt), Qq, KIZ("d", UTt)))
        cv2 = p.st("cbvmptv", [p.st("!cong", [], "( i = d -> ( %s ` i ) = ( %s ` d ) )" % (Z0j, Z0j))], "( i e. %s |-> ( %s ` i ) ) = ( d e. %s |-> ( %s ` d ) )" % (Qq, Z0j, Qq, Z0j))
        ri0 = c2.st("eqtr4d", [c2.st("eqtrd", [c2.st("a1i", [cv1], "( i e. %s |-> %s ) = ( d e. %s |-> %s )" % (Qq, KIZ("i", UTt), Qq, KIZ("d", UTt))), mix],
                                             "( i e. %s |-> %s ) = ( d e. %s |-> ( %s ` d ) )" % (Qq, KIZ("i", UTt), Qq, Z0j)),
                               c2.st("a1i", [cv2], "( i e. %s |-> ( %s ` i ) ) = ( d e. %s |-> ( %s ` d ) )" % (Qq, Z0j, Qq, Z0j))], "%s = ( i e. %s |-> ( %s ` i ) )" % (RXb3i, Qq, Z0j))
        ri = c2.st("opeq2d", [ri0], "%s = <. %s , ( i e. %s |-> ( %s ` i ) ) >." % (RXb3, OJ, Qq, Z0j))
        rxz = c2.st("eqtrd", [rxe, ri], "%s = <. %s , ( i e. %s |-> ( %s ` i ) ) >." % (RX("D", "S", "T", SHv, LABz), OJ, Qq, Z0j))
        bxV = c2.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % BR("D", "S", "T", SHv)), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BR("D", "S", "T", SHv), BX))], "%s e. _V" % BX)], "%s e. _V" % BX)
        coV = c2.st("a1i", [p.st("fvex", [], "%s e. _V" % COv)], "%s e. _V" % COv)
        E0 = "%s = (/)" % EVu
        GOAL = "( %s ` z ) e. ( %s ` %s )" % (FCx, FI, Z0j)
        CYZ = CY("D", "S", "T", Z0j)
        # facts from the children at a branch b, in a context cc extending c2
        def kch_at(cc, chc, b, bl):
            kall = up(p, kch, "A. y e. %s %s" % (BX, KCHCB_C), chc[1:])
            if b == "y":
                k = cc.st("sylc", [kall, bl, p.st("rsp", [], "( A. y e. %s %s -> ( y e. %s -> %s ) )" % (BX, KCHCB_C, BX, KCHCB_C))], KCHCB_C)
            else:
                k = rsp_at(p, cc, "y", b, BX, lambda y: tsub(KCHCB_C, {"y": y}), kall, bl)
            Wb, e_ = tsub(Wy_, {"y": b}), TGy(b)
            kb_ = "( 1st ` %s )" % b
            C1 = "( %s e. %s /\\ %s e. ( %s ` %s ) /\\ %s e. %s )" % (Wb, KXT(Ak(kb_), NNk(kb_), "S", R0, "T"), CH(b), FIt(e_), Wb, Wb, D2)
            k1 = cc.st("simpld", [k], C1)
            chv = cc.st("simp2d", [k1], "%s e. ( %s ` %s )" % (CH(b), FIt(e_), Wb))
            wD = cc.st("simp3d", [k1], "%s e. %s" % (Wb, D2))
            pe = cc.st("simprld", [k], "%s = %s" % (MPAR("D", Wb, e_), SHv))
            idx = cc.st("simprrd", [k], "<. %s , ( i e. %s |-> ( %s ` i ) ) >. = %s" % (e_, Qk("( 1st ` %s )" % b), Wb, CX("D", "S", "T", SHv, "<. %s , %s >." % (LABz, b))))
            fw = fi_at(cc, chc, Wb, wD, e_)
            return Wb, chv, pe, idx, fw

        def cy_el(cc, X, W, lab, b):
            """from ( H -> X e. CY(W) ) at the target former of branch b get ( H -> ( X e. CO(PAR W) /\\ RX(PAR W, ROOT X) = <. e , ( i e. Q |-> ( W ` i ) ) >. ) )"""
            e_, Qb = TGy(b), Qk("( 1st ` %s )" % b)
            PWW = MPAR("D", W, e_)
            RT = lambda x: "%s = <. %s , ( i e. %s |-> ( %s ` i ) ) >." % (RX("D", "S", "T", PWW, ROOT(x)), e_, Qb, W)
            el = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (X, RT("t"), RT(X)))],
                      "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (X, MCY("D", "S", "T", W, e_), X, CO("D", "S", "T", PWW), RT(X)))
            return cc.st("sylib", [lab, el], "( %s e. %s /\\ %s )" % (X, CO("D", "S", "T", PWW), RT(X)))

        def coh_conv(cc, X, W, b, pe, idx, lab):
            """from CY facts get ( X e. COv /\\ RX(SHv, ROOT X) = CX(SHv, <LABz, b>) )"""
            e_, Qb = TGy(b), Qk("( 1st ` %s )" % b)
            PWW = MPAR("D", W, e_)
            CXb = CX("D", "S", "T", SHv, "<. %s , %s >." % (LABz, b))
            PRW = "<. %s , ( i e. %s |-> ( %s ` i ) ) >." % (e_, Qb, W)
            A0 = "( %s e. %s /\\ %s = %s )" % (X, CO("D", "S", "T", PWW), RX("D", "S", "T", PWW, ROOT(X)), PRW)
            A1 = "( %s e. %s /\\ %s = %s )" % (X, COv, RX("D", "S", "T", SHv, ROOT(X)), PRW)
            A2 = "( %s e. %s /\\ %s = %s )" % (X, COv, RX("D", "S", "T", SHv, ROOT(X)), CXb)
            a1 = cc.st("mpbid", [lab, cc.st("syl", [pe, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (PWW, SHv, A0, A1))], "( %s <-> %s )" % (A0, A1))], A1)
            return cc.st("mpbid", [a1, cc.st("syl", [idx, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (PRW, CXb, A1, A2))], "( %s <-> %s )" % (A1, A2))], A2)
        PHI = lambda b: "( %s e. %s /\\ %s = %s )" % (CH(b), COv, RX("D", "S", "T", SHv, ROOT(CH(b))), CX("D", "S", "T", SHv, "<. %s , %s >." % (LABz, b)))
        KCYH = lambda F: tinst(KCYMK_H, {"Z": SHv, "X": LABz, "F": F, "W": Z0j, "E": OJ})
        KCYC = lambda F: tsub(KCYMK_C, {"Z": SHv, "X": LABz, "F": F, "W": Z0j, "E": OJ})
        COHF = lambda F: "A. b e. %s %s = %s" % (BX, RX("D", "S", "T", SHv, ROOT("( %s ` b )" % F)), CX("D", "S", "T", SHv, "<. %s , b >." % LABz))
        # ---------------- Type case
        c4 = Ctx(p, (c2.t, "-. %s" % E0))
        ch4 = [c.H, c2.H, c4.H]
        M4 = lambda lab, st: up(p, lab, st, [c2.H, c4.H])

        def pty(c7):
            ch7 = ch4 + [c7.H]
            yB = c7.get("y e. %s" % BX)
            Wb, chv, pe, idx, fw = kch_at(c7, ch7, "y", yB)
            CYW = MCY("D", "S", "T", Wb, TGy("y"))
            fw2 = c7.st("eqtrd", [fw, c7.st("iffalsed", [up(p, c4.get("-. %s" % E0), "-. %s" % E0, [c4.H, c7.H])], "%s = %s" % (IFZt(TGy("y"), Wb), CYW))], "( %s ` %s ) = %s" % (FIt(TGy("y")), Wb, CYW))
            inC = c7.st("eleqtrd", [chv, fw2], "%s e. %s" % (CH("y"), CYW))
            return coh_conv(c7, CH("y"), Wb, "y", pe, idx, cy_el(c7, CH("y"), Wb, inC, "y"))
        pt = ral_intro(p, c4, "y", "y", BX, PHI, pty)
        Fm = "( a e. %s |-> %s )" % (BX, CH("a"))
        c8 = Ctx(p, (c4.t, "a e. %s" % BX))
        pa_ = rsp_at(p, c8, "y", "a", BX, PHI, up(p, pt, "A. y e. %s %s" % (BX, PHI("y")), [c4.H, c8.H]), c8.get("a e. %s" % BX))
        fa = c8.st("simpld", [pa_], "%s e. %s" % (CH("a"), COv))
        fmf = p.st("fmptd", [fa, p.st("eqid", [], "%s = %s" % (Fm, Fm))], "( %s -> %s : %s --> %s )" % (c4.H, Fm, BX, COv))
        mg = c4.st("syl2anc", [M4(coV, "%s e. _V" % COv), M4(bxV, "%s e. _V" % BX), p.st("elmapg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( %s e. ( %s ^m %s ) <-> %s : %s --> %s ) )" % (COv, BX, Fm, COv, BX, Fm, BX, COv))],
                   "( %s e. ( %s ^m %s ) <-> %s : %s --> %s )" % (Fm, COv, BX, Fm, BX, COv))
        fmM = c4.st("mpbird", [fmf, mg], "%s e. ( %s ^m %s )" % (Fm, COv, BX))

        def pcoh(c9):
            bB = c9.get("b e. %s" % BX)
            fb = c9.st("syl", [bB, p.st("fvmpt", [p.st("!cong", [], "( a = b -> %s = %s )" % (CH("a"), CH("b"))), p.st("eqid", [], "%s = %s" % (Fm, Fm)), p.st("fvex", [], "%s e. _V" % CH("b"))],
                                         "( b e. %s -> ( %s ` b ) = %s )" % (BX, Fm, CH("b")))], "( %s ` b ) = %s" % (Fm, CH("b")))
            pb = rsp_at(p, c9, "y", "b", BX, PHI, up(p, pt, "A. y e. %s %s" % (BX, PHI("y")), [c4.H, c9.H]), bB)
            rb = c9.st("simprd", [pb], "%s = %s" % (RX("D", "S", "T", SHv, ROOT(CH("b"))), CX("D", "S", "T", SHv, "<. %s , b >." % LABz)))
            e = c9.st("syl", [fb, p.st("!cong", [], "( ( %s ` b ) = %s -> %s = %s )" % (Fm, CH("b"), RX("D", "S", "T", SHv, ROOT("( %s ` b )" % Fm)), RX("D", "S", "T", SHv, ROOT(CH("b")))))],
                      "%s = %s" % (RX("D", "S", "T", SHv, ROOT("( %s ` b )" % Fm)), RX("D", "S", "T", SHv, ROOT(CH("b")))))
            return c9.st("eqtrd", [e, rb], "%s = %s" % (RX("D", "S", "T", SHv, ROOT("( %s ` b )" % Fm)), CX("D", "S", "T", SHv, "<. %s , b >." % LABz)))
        cohm = ral_intro(p, c4, "b", "b", BX, lambda b: "%s = %s" % (RX("D", "S", "T", SHv, ROOT("( %s ` %s )" % (Fm, b))), CX("D", "S", "T", SHv, "<. %s , %s >." % (LABz, b))), pcoh)
        RXZ = "%s = <. %s , ( i e. %s |-> ( %s ` i ) ) >." % (RX("D", "S", "T", SHv, LABz), OJ, Qq, Z0j)
        cfacts = {"%s e. %s" % (SHv, D2): M4(shvD, "%s e. %s" % (SHv, D2)), "%s e. %s" % (LABz, LB("D", "S", "T", SHv)): M4(lL, "%s e. %s" % (LABz, LB("D", "S", "T", SHv))),
                  "%s = %s" % (PW, SHv): M4(pe0, "%s = %s" % (PW, SHv)), RXZ: M4(rxz, RXZ)}
        f1 = dict(cfacts)
        f1.update({"%s e. ( %s ^m %s )" % (Fm, COv, BX): fmM, COHF(Fm): cohm})
        km = kasm.apply(p, c4, "kmcymk", KCYH(Fm), KCYC(Fm), f1)
        TRm = "( %s LWm LamL y e. %s ( %s ` y ) )" % (LABz, BX, Fm)
        def pfm(c9):
            yB = c9.get("y e. %s" % BX)
            return c9.st("syl", [yB, p.st("fvmpt", [p.st("!cong", [], "( a = y -> %s = %s )" % (CH("a"), CH("y"))), p.st("eqid", [], "%s = %s" % (Fm, Fm)), p.st("fvex", [], "%s e. _V" % CH("y"))],
                                          "( y e. %s -> ( %s ` y ) = %s )" % (BX, Fm, CH("y")))], "( %s ` y ) = %s" % (Fm, CH("y")))
        fmy = ral_intro(p, c4, "y", "y", BX, lambda y: "( %s ` %s ) = %s" % (Fm, y, CH(y)), pfm)
        le = c4.st("syl", [fmy, p.st("lamleq", [], "( A. y e. %s ( %s ` y ) = %s -> LamL y e. %s ( %s ` y ) = LamL y e. %s %s )" % (BX, Fm, CH("y"), BX, Fm, BX, CH("y")))],
                   "LamL y e. %s ( %s ` y ) = LamL y e. %s %s" % (BX, Fm, BX, CH("y")))
        tre = c4.st("oveq2d", [le], "%s = %s" % (TRm, TR))
        trC = c4.st("eqeltrrd", [tre, km], "%s e. %s" % (TR, CYZ))
        fcT = c4.st("eqtrd", [M4(fc1, "( %s ` z ) = %s" % (FCx, IFz)), c4.st("iffalsed", [c4.get("-. %s" % E0)], "%s = %s" % (IFz, TR))], "( %s ` z ) = %s" % (FCx, TR))
        fiT = c4.st("eqtrd", [M4(fiz, "( %s ` %s ) = %s" % (FI, Z0j, IFZ(Z0j))), c4.st("iffalsed", [c4.get("-. %s" % E0)], "%s = %s" % (IFZ(Z0j), CYZ))], "( %s ` %s ) = %s" % (FI, Z0j, CYZ))
        gT = c4.st("eleqtrrd", [c4.st("eqeltrd", [fcT, trC], "( %s ` z ) e. %s" % (FCx, CYZ)), fiT], GOAL)
        # ---------------- Prop case
        c5 = Ctx(p, (c2.t, E0))
        ch5 = [c.H, c2.H, c5.H]
        M5_ = lambda lab, st: up(p, lab, st, [c2.H, c5.H])
        PSI = lambda y: "E. x' e. %s x' e. %s" % (COv, MCY("D", "S", "T", tsub(Wy_, {"y": y}), TGy(y)))

        def ppy(c7):
            ch7 = ch5 + [c7.H]
            yB = c7.get("y e. %s" % BX)
            Wb, chv, pe, idx, fw = kch_at(c7, ch7, "y", yB)
            CYW = MCY("D", "S", "T", Wb, TGy("y"))
            IF1 = "if ( %s = (/) , (/) , 1o )" % CYW
            fw2 = c7.st("eqtrd", [fw, c7.st("iftrued", [up(p, c5.get(E0), E0, [c5.H, c7.H])], "%s = %s" % (IFZt(TGy("y"), Wb), IF1))], "( %s ` %s ) = %s" % (FIt(TGy("y")), Wb, IF1))
            inI = c7.st("eleqtrd", [chv, fw2], "%s e. %s" % (CH("y"), IF1))
            n0 = c7.st("syl", [inI, p.st("n0i", [], "( %s e. %s -> -. %s = (/) )" % (CH("y"), IF1, IF1))], "-. %s = (/)" % IF1)
            it = c7.st("a1i", [p.st("iftrue", [], "( %s = (/) -> %s = (/) )" % (CYW, IF1))], "( %s = (/) -> %s = (/) )" % (CYW, IF1))
            nc = c7.st("mtod", [n0, it], "-. %s = (/)" % CYW)
            ex = c7.st("sylib", [nc, p.st("neq0", [], "( -. %s = (/) <-> E. x' x' e. %s )" % (CYW, CYW))], "E. x' x' e. %s" % CYW)
            PWb = MPAR("D", Wb, TGy("y"))
            ss0 = c7.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (CYW, CO("D", "S", "T", PWb)))], "%s C_ %s" % (CYW, CO("D", "S", "T", PWb)))
            ss = c7.st("sseqtrd", [ss0, c7.st("syl", [pe, p.st("!cong", [], "( %s = %s -> %s = %s )" % (PWb, SHv, CO("D", "S", "T", PWb), COv))], "%s = %s" % (CO("D", "S", "T", PWb), COv))],
                           "%s C_ %s" % (CYW, COv))
            im = c7.st("jcad", [c7.st("sseld", [ss], "( x' e. %s -> x' e. %s )" % (CYW, COv)), c7.st("a1i", [p.st("id", [], "( x' e. %s -> x' e. %s )" % (CYW, CYW))], "( x' e. %s -> x' e. %s )" % (CYW, CYW))],
                       "( x' e. %s -> ( x' e. %s /\\ x' e. %s ) )" % (CYW, COv, CYW))
            ex2 = c7.st("mpd", [ex, p.st("eximdv", [im], "( %s -> ( E. x' x' e. %s -> E. x' ( x' e. %s /\\ x' e. %s ) ) )" % (c7.H, CYW, COv, CYW))], "E. x' ( x' e. %s /\\ x' e. %s )" % (COv, CYW))
            return c7.st("sylibr", [ex2, p.st("df-rex", [], "( E. x' e. %s x' e. %s <-> E. x' ( x' e. %s /\\ x' e. %s ) )" % (COv, CYW, COv, CYW))], PSI("y"))
        pp = ral_intro(p, c5, "y", "y", BX, PSI, ppy)
        CYy = MCY("D", "S", "T", Wy_, TGy("y"))
        CYfy = "( f ` y ) e. %s" % CYy
        AC = "E. f ( f : %s --> %s /\\ A. y e. %s %s )" % (BX, COv, BX, CYfy)
        ac = p.st("ac6sg", [p.st("!cong", [], "( x' = ( f ` y ) -> ( x' e. %s <-> %s ) )" % (CYy, CYfy))], "( %s e. _V -> ( A. y e. %s %s -> %s ) )" % (BX, BX, PSI("y"), AC))
        exf = c5.st("sylc", [M5_(bxV, "%s e. _V" % BX), pp, ac], AC)
        c10 = Ctx(p, (c5.t, AC[len("E. f "):]))
        ch10 = ch5 + [c10.H]
        H10 = c10.get(AC[len("E. f "):])
        ff = c10.st("simpld", [H10], "f : %s --> %s" % (BX, COv))
        fA = c10.st("simprd", [H10], "A. y e. %s %s" % (BX, CYfy))
        mg2 = c10.st("syl2anc", [up(p, coV, "%s e. _V" % COv, [c2.H, c5.H, c10.H]), up(p, bxV, "%s e. _V" % BX, [c2.H, c5.H, c10.H]),
                                 p.st("elmapg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( f e. ( %s ^m %s ) <-> f : %s --> %s ) )" % (COv, BX, COv, BX, BX, COv))], "( f e. ( %s ^m %s ) <-> f : %s --> %s )" % (COv, BX, BX, COv))
        fM = c10.st("mpbird", [ff, mg2], "f e. ( %s ^m %s )" % (COv, BX))

        def pcf(c11):
            ch11 = ch10 + [c11.H]
            bB = c11.get("b e. %s" % BX)
            fb = rsp_at(p, c11, "y", "b", BX, lambda y: "( f ` %s ) e. %s" % (y, MCY("D", "S", "T", tsub(Wy_, {"y": y}), TGy(y))), up(p, fA, "A. y e. %s %s" % (BX, CYfy), [c10.H, c11.H]), bB)
            Wb, chv, pe, idx, fw = kch_at(c11, ch11, "b", bB)
            cc_ = coh_conv(c11, "( f ` b )", Wb, "b", pe, idx, cy_el(c11, "( f ` b )", Wb, fb, "b"))
            return c11.st("simprd", [cc_], "%s = %s" % (RX("D", "S", "T", SHv, ROOT("( f ` b )")), CX("D", "S", "T", SHv, "<. %s , b >." % LABz)))
        cohf = ral_intro(p, c10, "b", "b", BX, lambda b: "%s = %s" % (RX("D", "S", "T", SHv, ROOT("( f ` %s )" % b)), CX("D", "S", "T", SHv, "<. %s , %s >." % (LABz, b))), pcf)
        f2 = {"%s e. %s" % (SHv, D2): up(p, shvD, "%s e. %s" % (SHv, D2), [c2.H, c5.H, c10.H]), "%s e. %s" % (LABz, LB("D", "S", "T", SHv)): up(p, lL, "%s e. %s" % (LABz, LB("D", "S", "T", SHv)), [c2.H, c5.H, c10.H]),
              "%s = %s" % (PW, SHv): up(p, pe0, "%s = %s" % (PW, SHv), [c2.H, c5.H, c10.H]),
              RXZ: up(p, rxz, RXZ, [c2.H, c5.H, c10.H]),
              "f e. ( %s ^m %s )" % (COv, BX): fM, COHF("f"): cohf}
        kf = kasm.apply(p, c10, "kmcymk", KCYH("f"), KCYC("f"), f2)
        TRf = "( %s LWm LamL y e. %s ( f ` y ) )" % (LABz, BX)
        nz = c10.st("syl", [kf, p.st("n0i", [], "( %s e. %s -> -. %s = (/) )" % (TRf, CYZ, CYZ))], "-. %s = (/)" % CYZ)
        IF0 = "if ( %s = (/) , (/) , 1o )" % CYZ
        fiP = c10.st("eqtrd", [c10.st("eqtrd", [up(p, fiz, "( %s ` %s ) = %s" % (FI, Z0j, IFZ(Z0j)), [c2.H, c5.H, c10.H]), c10.st("iftrued", [up(p, c5.get(E0), E0, [c5.H, c10.H])], "%s = %s" % (IFZ(Z0j), IF0))],
                                                "( %s ` %s ) = %s" % (FI, Z0j, IF0)), c10.st("iffalsed", [nz], "%s = 1o" % IF0)], "( %s ` %s ) = 1o" % (FI, Z0j))
        fcP = c10.st("eqtrd", [up(p, fc1, "( %s ` z ) = %s" % (FCx, IFz), [c2.H, c5.H, c10.H]), c10.st("iftrued", [up(p, c5.get(E0), E0, [c5.H, c10.H])], "%s = (/)" % IFz)], "( %s ` z ) = (/)" % FCx)
        gP0 = c10.st("eleqtrrd", [c10.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), fiP], "(/) e. ( %s ` %s )" % (FI, Z0j))
        gP1 = c10.st("eqeltrd", [fcP, gP0], GOAL)
        gP = c5.st("mpd", [exf, p.st("exlimdv", [p.st("ex", [gP1], "( %s -> ( %s -> %s ) )" % (c5.H, AC[len("E. f "):], GOAL))], "( %s -> ( %s -> %s ) )" % (c5.H, AC, GOAL))], GOAL)
        gg = p.st("pm2.61dan", [gP, gT], "( %s -> %s )" % (c2.H, GOAL))
        return c2.st("eleqtrrd", [gg, kib], "( %s ` z ) e. %s" % (FCx, KIg(Bj, "z", "U")))
    hyp = ral_intro(p, c, "q", "z", XTC, lambda q: "( %s ` %s ) e. %s" % (FCx, q, KIg(Bj, q, "U")), pz)
    KCB = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> ( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. ) e. %s )" % (
        KPS(e, PF), KXT(e, PF, "S", r, "U"), FCx, KIg(BDy(e, PF), "q", "U"), e, PF, FCx, r, KIg(e, r, "U"))
    k = p.st("kcutyp", [], "( %s e. _om -> ( ( ( S e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (PF, D1, D3, FCx, FD, D2, KCB("e", "r")))
    allr = c.st("sylc", [nPF, c.st("jca", [c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), fcD], "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FCx, FD)), k],
                "A. e e. KEx A. r e. %s %s" % (D2, KCB("e", "r")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (CJ, KCB("e", "r"), KCB(CJ, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, KCB(CJ, "r"), KCB(CJ, R0)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (CJ, R0, D2, D2, KCB("e", "r"), KCB(CJ, R0)))
    b = c.st("sylc", [c.st("jca", [cK, r0], "( %s e. KEx /\\ %s e. %s )" % (CJ, R0, D2)), allr, r2s], KCB(CJ, R0))
    cn = c.st("mpd", [c.st("jca", [kpc, hyp], "( %s /\\ A. q e. %s ( %s ` q ) e. %s )" % (KPS(CJ, PF), XTC, FCx, KIg(Bj, "q", "U"))), b], "%s e. %s" % (CUx, KIg(CJ, R0, "U")))
    c.st("eqeltrd", [vS, cn], KVCB_C)
    p.done()


if __name__ == "__main__":
    gen_kmvcbtyp()
    open("k43g.msrc", "w").write("\n".join(kh.L) + "\n")
