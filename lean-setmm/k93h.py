#!/usr/bin/env python3
"""v2 (k93, eighth part): kfldkic, the domain of an auxiliary field of the
recorded constructor ` O ` at the constant values ` U ` : at a valuation ` H `
reached through ` O ` 's first ` t ` fields from ` ( Z KCons [[ A ]] ) ` at
the levels ` L ` , field ` t ` 's domain is the template value at ` Z ` of
the field's target former in the auxiliary block ( ` H ` rebased onto ` Z ` ,
` kfldins ` , ` C2 ` , ` kliftsh ` : k69b's argument for a valuation that is
only reached up to the field).  The onto direction at a Step 4b former
fills the recursive positions of a label's valuation with the tree's
children through it.  Writes k93h.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, rw
from k13c import rsp_at
from k40a import TGK
from k40c import G3, g3_at
from k42d import RPJ, fJ, Mm
from k63a import D1, D2, D3, DM_
from k64b import RB, XTL
from k64c import KFLDINS_H, KFLDINS_C, KLIFTSH_H, KLIFTSH_C
from k66b import KIC, nest, CEX, PJL0
from k67c import MINJ
from k68b import VNP
from k69a import VNI, KRBSH_C, KRBRB_H, KRBRB_C
from k92f import AUX, BO, KINSk, TPk, QQ, SDI, C2
from k92l import KTWIN_H
from k93b import NLW, FX, xtsh_l, qq_d, bo_dm, pj_at
del kh.L[:]

XTH = XTL(BO, FX, "L", QQ, "U")
KFK_H = (KTWIN_H, ((MINJ, VNI, VNP), nest(NLW)), ((("L = %s" % SDI, "( M ` J ) = O"), ("J e. %s" % Mm, "E e. _V")), (("%s e. %s" % (FX, fJ), AUX(FX)), "H e. %s" % XTH)))
TG = TGK("D", "J", FX)
KDH = lambda lv, h: "( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (DM_(BO, FX), lv, h)
KFK_C = "%s = %s" % (KDH("L", "H"), KIC(TG))
assert "H" not in set(tstr(KTWIN_H).split()) | set(" ".join(NLW).split())


def gen_kfldkic():
    p = P("kfldkic", "v2: at a valuation reached through the recorded constructor's first fields at ` U ` , the domain of the next field, when auxiliary, is the template value of the field's target former.")
    c = Ctx(p, KFK_H)
    g = c.get
    sU, sZ, jM, tF, hX = g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm), g("%s e. %s" % (FX, fJ)), g("H e. %s" % XTH)
    ax = g(AUX(FX))
    tR = c.st("simpld", [ax], "%s e. %s" % (FX, RPJ))
    nN = c.st("simprd", [ax], "-. %s e. N" % TG)
    fO, bK, kpb = g3_at(p, c, "J", jM, g(G3))
    tO = c.st("syl2anc", [tF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (FX, fJ, fJ, FX))], "%s e. _om" % FX)
    boK, bkp = g("%s e. KEx" % BO), g(KPS(BO, fJ))
    ordf = c.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    tss = c.st("syl2anc", [ordf, tF, p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (fJ, FX, fJ, FX, fJ))], "%s C_ %s" % (FX, fJ))
    kpt = c.st("sylc", [tss, bkp, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (FX, fJ, KPS(BO, fJ), KPS(BO, FX)))], KPS(BO, FX))
    qd = qq_d(p, c)
    hs = xtsh_l(p, c, BO, boK, QQ, qd, FX, tO, kpt, "L", g("L e. %s" % D1), "U", sU, "H", hX)
    hD = c.st("simpld", [hs], "H e. %s" % D2)
    SHT = "A. t e. _om ( H ` ( %s +o t ) ) = ( %s ` t )" % (FX, QQ)
    SHW = "A. w e. _om ( H ` ( %s +o w ) ) = ( %s ` w )" % (FX, QQ)
    shw = c.st("sylib", [c.st("simprd", [hs], SHT), p.st("cbvralvw", [p.st("!cong", [], "( t = w -> ( ( H ` ( %s +o t ) ) = ( %s ` t ) <-> ( H ` ( %s +o w ) ) = ( %s ` w ) ) )" % (FX, QQ, FX, QQ))],
                                                        "( %s <-> %s )" % (SHT, SHW))], SHW)
    # H rebased onto Z , with a binder apart from RB 's
    RBZ = RB("H", FX, "Z")
    IFb = lambda u: "if ( %s e. %s , ( H ` %s ) , ( Z ` ( KSb ` <. %s , %s >. ) ) )" % (u, FX, u, u, FX)
    assert RBZ == "( u e. _om |-> %s )" % IFb("u")
    RBH = "( d0 e. _om |-> %s )" % IFb("d0")
    assert "d0" not in set(c.H.split())
    rbe = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( u = d0 -> %s = %s )" % (IFb("u"), IFb("d0")))], "%s = %s" % (RBZ, RBH))], "%s = %s" % (RBZ, RBH))
    mB = {"V": "H", "R": "Z", "N": FX}
    rbs = kasm.apply(p, c, "krbsh", tinst(("V e. %s" % D2, "R e. %s" % D2, "N e. _om"), mB), tinst(KRBSH_C, mB), {"H e. %s" % D2: hD, "Z e. %s" % D2: sZ, "%s e. _om" % FX: tO})
    rbD, _ = rw(p, c, c.st("simp1d", [rbs], "%s e. %s" % (RBZ, D2)), "%s e. %s" % (RBZ, D2), rbe, RBZ, RBH)
    SHU = "A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w )" % (RBZ, FX)
    SHR = "A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w )" % (RBH, FX)
    rbsh, _ = rw(p, c, c.st("simp2d", [rbs], SHU), SHU, rbe, RBZ, RBH)
    AGU = "A. x e. %s ( %s ` x ) = ( H ` x )" % (FX, RBZ)
    ag0, AG0 = rw(p, c, c.st("simp3d", [rbs], AGU), AGU, rbe, RBZ, RBH)
    mR = {"V": "H", "N": FX, "W": RBH, "R": QQ}
    assert tinst(KRBRB_H[1], mR) == (SHW, AG0)
    rbrb = kasm.apply(p, c, "krbrb", tinst(KRBRB_H, mR), tinst(KRBRB_C, mR), {"H e. %s" % D2: hD, "%s e. _om" % FX: tO, SHW: shw, AG0: ag0})
    RR = RB(RBH, FX, QQ)
    assert tinst(KRBRB_C, mR) == "%s = H" % RR
    # kfldins at the rebased valuation
    cm = dict(fO=fO, tF=tF, tO=tO)
    dmo = bo_dm(p, c, cm)
    mS = {"A": KINSk(FX), "B": DM_(BO, FX), "D": "A", "Y": "I", "K": FX, "S": "S", "X": RBH, "U": "U", "Z": "Z"}
    KIN = lambda a: "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (a, RBH)
    e1 = kasm.apply(p, c, "kfldins", tinst(KFLDINS_H, mS), tinst(KFLDINS_C, mS),
                    {"%s = %s" % (KINSk(FX), KINSk(FX)): c.st("a1i", [p.st("eqid", [], "%s = %s" % (KINSk(FX), KINSk(FX)))], "%s = %s" % (KINSk(FX), KINSk(FX))),
                     "%s e. KEx" % DM_(BO, FX): dmo, "%s e. _om" % FX: tO, "%s e. %s" % (RBH, D2): rbD, SHR: rbsh})
    assert tinst(KFLDINS_C, mS) == "%s = %s" % (KIN(KINSk(FX)), KDH(SDI, RR))
    e2 = c.st("syl", [rbrb, p.st("!cong", [], "( %s = H -> %s = %s )" % (RR, KDH(SDI, RR), KDH(SDI, "H")))], "%s = %s" % (KDH(SDI, RR), KDH(SDI, "H")))
    lq = c.st("syl", [g("L = %s" % SDI), p.st("!cong", [], "( L = %s -> %s = %s )" % (SDI, KDH("L", "H"), KDH(SDI, "H")))], "%s = %s" % (KDH("L", "H"), KDH(SDI, "H")))
    # C2 and kliftsh
    KL = "( ( KLift ` %s ) ` <. %s , (/) >. )" % (TPk(FX), FX)
    c2 = c.st("mpd", [ax, rsp_at(p, c, "k", FX, fJ, lambda k: "( %s -> %s = ( ( KLift ` %s ) ` <. %s , (/) >. ) )" % (AUX(k), KINSk(k), TPk(k), k), g(C2), tF)], "%s = %s" % (KINSk(FX), KL))
    e3 = c.st("syl", [c2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KINSk(FX), KL, KIN(KINSk(FX)), KIN(KL)))], "%s = %s" % (KIN(KINSk(FX)), KIN(KL)))
    TGF = "A. k e. %s %s e. dom ( 1st ` D )" % (RPJ, TGK("D", "J", "k"))
    pj = pj_at(p, c, set([TGF]))
    assert TGF in PJL0
    tgD = rsp_at(p, c, "k", FX, RPJ, lambda k: "%s e. dom ( 1st ` D )" % TGK("D", "J", k), pj[TGF], tR)
    cx = c.st("mpd", [nN, rsp_at(p, c, "e", TG, "dom ( 1st ` D )", lambda e: "( -. %s e. N -> ( C ` %s ) e. KEx )" % (e, e), g(CEX), tgD)], "%s e. KEx" % TPk(FX))
    mL = {"A": TPk(FX), "K": FX, "S": "S", "X": RBH, "U": "U", "Z": "Z"}
    e4 = kasm.apply(p, c, "kliftsh", tinst(KLIFTSH_H, mL), tinst(KLIFTSH_C, mL), {"%s e. KEx" % TPk(FX): cx, "%s e. _om" % FX: tO, "%s e. %s" % (RBH, D2): rbD, SHR: rbsh})
    assert tinst(KLIFTSH_C, mL) == "%s = %s" % (KIN(KL), KIC(TG))
    r1 = c.st("eqtrd", [e1, e2], "%s = %s" % (KIN(KINSk(FX)), KDH(SDI, "H")))
    r2 = c.st("eqtr3d", [r1, c.st("eqtrd", [e3, e4], "%s = %s" % (KIN(KINSk(FX)), KIC(TG)))], "%s = %s" % (KDH(SDI, "H"), KIC(TG)))
    c.st("eqtrd", [lq, r2], KFK_C)
    p.done()


if __name__ == "__main__":
    gen_kfldkic()
    open("k93h.msrc", "w").write("\n".join(kh.L) + "\n")
