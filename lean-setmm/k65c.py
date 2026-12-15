#!/usr/bin/env python3
"""Step 4d (k65, third part): ktoin1, KTo's into direction at one tree (v1).
At a tree ( X LWm F ) of an auxiliary constructor ` J ` copying ` O ` of the
recorded block ` E ` , with the per-field facts of k65b and the induction
hypothesis on the children, ` KTo ` of the tree lies in the template's value
` ( C ` OJ ) ` at ` Z ` : ` ktoeq ` , ` kzlcv ` , ` kxtcnvr ` (per field
` ktoinfn ` / ` ktoinfa ` ), ` ktueqrb ` , ` kfsin ` and ` kfldins ` at depth
` (/) ` .  Writes k65c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, trep, up
from k13c import rsp_at, ral_intro
from k41h import Os
from k42c import BJ
from k42d import KZL_CTX, ZLn, RPJ, fJ, PRs, CLn, XTh
from k63a import CV, D1, D2, D3, DM_, XT
from k64a import KZLCV_H, GG, KTO, ZLK, CVG
from k64b import RB, KXTCNVR_H, KXTCNVR_C
from k64c import KFLDINS_H, KFLDINS_C
import k60a
import k62b
from k65b import (NF, AUX, BO, QQ, DVA, SDI, LVS, ZN, X0, KTOINF_H, KTOINF_C)
del kh.L[:]

SPdE = "( ( KBa ` <. <. 2o , <. ( 1st ` ( 1st ` E ) ) , ( i' e. _om |-> <. 4o , i' >. ) >. >. , ( 1st ` ( 1st ` ( 2nd ` E ) ) ) >. ) ` (/) )"
fO = "( 2nd ` ( 2nd ` ( ( 2nd ` ( 2nd ` ( 2nd ` E ) ) ) ` O ) ) )"
PRd = "( ( KEv ` ( 2nd ` ( ( KBd ` ( 2nd ` ( 1st ` E ) ) ) ` ( ( 1st ` ( 1st ` ( 2nd ` E ) ) ) +o ( 2nd ` ( 1st ` ( 2nd ` E ) ) ) ) ) ) ) ` L ) = (/)"
OJ = Os("J")
TPJ = "( C ` %s ) = ( ( KInst ` ( ( KInsL ` %s ) ` I ) ) ` <. A , (/) >. )" % (OJ, SPdE)
RBC = RB(CVG(fJ, ZN), fJ, QQ)
mE = {"S": "L", "T": "U", "U": "U", "D": "E", "Q": QQ, "J": "O", "Z": RBC}
KFS = tinst(k60a.KFSIN_H, mE)
KFS0 = (KFS[0], KFS[1], (KFS[2][0], KFS[2][1], KFS[2][2][0]))
ZHYP = KFS[2][2][1]
PFX = "F e. PiL y e. ( %s \" { X } ) %s" % (k62b.BRX, k62b.TREES)
NG = (KFS0, (PFX, "( M ` J ) = O", "%s = %s" % (fO, fJ)), ("-. %s" % PRd, TPJ, "%s e. KEx" % SPdE))
KTOIN1_H = (KZLCV_H, NF, NG)
KISP = "( ( KI ` %s ) ` <. L , <. %s , U >. >. )" % (SPdE, QQ)
KITP = "( ( KI ` ( C ` %s ) ) ` <. S , <. Z , U >. >. )" % OJ
KTOIN1_C = "%s e. %s" % (KTO("( X LWm F )"), KITP)
KTOV = "<. O , ( %s KTu %s ) >." % (CVG(fJ, ZN), fJ)
KTOIN1_C2 = "( %s = %s /\\ %s )" % (KTO("( X LWm F )"), KTOV, KTOIN1_C)
KFSIN_C = ("if ( %s , (/) , <. O , ( %s KTu %s ) >. ) e. %s" % (PRd, RBC, fO, KISP))


def gen_ktoin1():
    p = P("ktoin1", "v1: ` KTo ` of a tree of an auxiliary constructor whose auxiliary children convert into the templates' values is the pair of the recorded constructor and the converted fields, and lies in the template's value of its former.")
    c = Ctx(p, KTOIN1_H)
    g = c.get
    sS, sT, sU, sZ = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("Z e. %s" % D2)
    from k40c import G3, g3_at
    from k42d import Mm
    fOJ, bK, kpb = g3_at(p, c, "J", g("J e. %s" % Mm), g(G3))
    # ktoeq at the tree, in J's form
    FST, VAL = k62b.parts("W")
    VGv = tinst(VAL, {"a": "X", "f": "F", "g": "G"})
    zV = c.st("elexd", [sZ], "Z e. _V")
    kt = kasm.apply(p, c, "ktoeq", (k62b.CTX_V, ("X e. %s" % k62b.LBX, PFX, "G = LamL x e. ( %s \" { X } ) %s" % (k62b.BRX, KTO("( F \" { x } )")))), "%s = %s" % (KTO("( X LWm F )"), VGv),
                    {"S e. _V": c.st("elexd", [sS], "S e. _V"), "T e. _V": c.st("elexd", [sT], "T e. _V"), "Z e. _V": zV})
    VGJ = VGv.replace("( 1st ` X )", "J")
    vj = c.st("syl", [g("( 1st ` X ) = J"), p.st("!cong", [], "( ( 1st ` X ) = J -> %s = %s )" % (VGv, VGJ))], "%s = %s" % (VGv, VGJ))
    V0J = "if ( %s , (/) , <. ( M ` J ) , ( %s KTu %s ) >. )" % (PRs, ZLK(fJ), fJ)
    assert VGJ == "if ( %s e. LW , %s , (/) )" % (V0J, V0J), VGJ[:300]
    PV = "<. O , ( %s KTu %s ) >." % (CVG(fJ, ZN), fJ)
    zc = kasm.apply(p, c, "kzlcv", KZLCV_H, "%s = %s" % (ZLK(fJ), CVG(fJ, ZN)), {})
    v0 = c.st("eqtrd", [c.st("iffalsed", [g("-. %s" % PRs)], "%s = <. ( M ` J ) , ( %s KTu %s ) >." % (V0J, ZLK(fJ), fJ)),
                        c.st("eqtrd", [c.st("syl", [g("( M ` J ) = O"), p.st("!cong", [], "( ( M ` J ) = O -> <. ( M ` J ) , ( %s KTu %s ) >. = <. O , ( %s KTu %s ) >. )" % (ZLK(fJ), fJ, ZLK(fJ), fJ))],
                                               "<. ( M ` J ) , ( %s KTu %s ) >. = <. O , ( %s KTu %s ) >." % (ZLK(fJ), fJ, ZLK(fJ), fJ)),
                                       c.st("syl", [zc, p.st("!cong", [], "( %s = %s -> <. O , ( %s KTu %s ) >. = %s )" % (ZLK(fJ), CVG(fJ, ZN), ZLK(fJ), fJ, PV))], "<. O , ( %s KTu %s ) >. = %s" % (ZLK(fJ), fJ, PV))],
                              "<. ( M ` J ) , ( %s KTu %s ) >. = %s" % (ZLK(fJ), fJ, PV))], "%s = %s" % (V0J, PV))
    # kxtcnvr: the converted, rebased valuation is reached through O's fields
    zl = kasm.apply(p, c, "kmzlxt", KZL_CTX, CLn(fJ), {})
    zX = c.st("simpld", [zl], "%s e. %s" % (ZN, XTh(fJ, "U")))
    aK, iL = g("A e. KEx"), g("I e. %s" % LVS)
    dvl = c.st("syl2anc", [aK, c.st("3jca", [sS, sZ, sU], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)),
                           p.st("kilw", [], "( ( A e. KEx /\\ ( S e. %s /\\ Z e. %s /\\ U e. %s ) ) -> %s e. LW )" % (D1, D2, D3, DVA))], "%s e. LW" % DVA)
    qd = c.st("syl2anc", [sZ, dvl, p.st("kconscl", [], "( ( Z e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, DVA, QQ, D2))], "%s e. %s" % (QQ, D2))
    mR = {"S": "S", "L": "L", "R": "Z", "Q": QQ, "T": "U", "U": "U", "E": BO, "F": BJ, "N": fJ, "Z": ZN, "G": GG}
    HYPRi = tinst(KXTCNVR_H[2][1], mR)
    BODY = lambda k: tinst(HYPRi[len("A. k e. %s " % fJ):], {"k": k})
    assert HYPRi == "A. k e. %s %s" % (fJ, BODY("k"))

    def pt(ct):
        L = lambda lab, st: up(p, lab, st, [c.H, ct.H])
        cd = Ctx(p, (ct.t, "%s e. %s" % (X0("t"), D2)))
        ca = Ctx(p, (cd.t, AUX("t")))
        cn = Ctx(p, (cd.t, "-. %s" % AUX("t")))
        ra = kasm.apply(p, ca, "ktoinfa", (KTOINF_H, AUX("t")), KTOINF_C, {})
        rn = kasm.apply(p, cn, "ktoinfn", (KTOINF_H, "-. %s" % AUX("t")), KTOINF_C, {})
        r = p.st("pm2.61dan", [ra, rn], "( %s -> %s )" % (cd.H, KTOINF_C))
        return p.st("ex", [r], "( %s -> ( %s e. %s -> %s ) )" % (ct.H, X0("t"), D2, KTOINF_C))
    assert BODY("t") == "( %s e. %s -> %s )" % (X0("t"), D2, KTOINF_C)
    hyr = ral_intro(p, c, "k", "t", fJ, BODY, pt)
    kx = kasm.apply(p, c, "kxtcnvr", tinst(KXTCNVR_H, mR), tinst(KXTCNVR_C, mR),
                    {"%s e. %s" % (QQ, D2): qd, "%s e. KEx" % BJ: bK, KPS(BJ, fJ): kpb, "%s e. %s" % (ZN, XTh(fJ, "U")): zX, HYPRi: hyr, "%s e. _om" % fJ: fOJ})
    assert tinst(KXTCNVR_C, mR) == "%s e. ( ( KXt ` %s ) ` <. %s , <. L , <. %s , U >. >. >. )" % (RBC, BO, fJ, QQ)
    zh = c.st("syl", [g("%s = %s" % (fO, fJ)), p.st("!cong", [], "( %s = %s -> ( %s <-> %s e. ( ( KXt ` %s ) ` <. %s , <. L , <. %s , U >. >. >. ) ) )" % (fO, fJ, ZHYP, RBC, BO, fJ, QQ))],
              "( %s <-> %s e. ( ( KXt ` %s ) ` <. %s , <. L , <. %s , U >. >. >. ) )" % (ZHYP, RBC, BO, fJ, QQ))
    zH = c.st("mpbird", [kx, zh], ZHYP)
    # kfsin
    kf = kasm.apply(p, c, "kfsin", KFS, KFSIN_C, {ZHYP: zH})
    PO = "<. O , ( %s KTu %s ) >." % (RBC, fO)
    kf2 = c.st("eqeltrrd", [c.st("iffalsed", [g("-. %s" % PRd)], "if ( %s , (/) , %s ) = %s" % (PRd, PO, PO)), kf], "%s e. %s" % (PO, KISP))
    CVF = CVG(fJ, ZN)
    tu = c.st("syl3anc", [c.st("a1i", [kh.mptex(p, CVF)], "%s e. _V" % CVF), c.st("elexd", [qd], "%s e. _V" % QQ), fOJ,
                          p.st("ktueqrb", [], "( ( %s e. _V /\\ %s e. _V /\\ %s e. _om ) -> ( %s KTu %s ) = ( %s KTu %s ) )" % (CVF, QQ, fJ, RBC, fJ, CVF, fJ))],
              "( %s KTu %s ) = ( %s KTu %s )" % (RBC, fJ, CVF, fJ))
    PO1 = "<. O , ( %s KTu %s ) >." % (RBC, fJ)
    po = c.st("eqtrd", [c.st("syl", [g("%s = %s" % (fO, fJ)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (fO, fJ, PO, PO1))], "%s = %s" % (PO, PO1)),
                        c.st("syl", [tu, p.st("!cong", [], "( ( %s KTu %s ) = ( %s KTu %s ) -> %s = %s )" % (RBC, fJ, CVF, fJ, PO1, PV))], "%s = %s" % (PO1, PV))], "%s = %s" % (PO, PV))
    pvk = c.st("eqeltrrd", [po, kf2], "%s e. %s" % (PV, KISP))
    # the template's value at Z is the recorded former's at ( Z KCons [[ A ]] )
    SHZ = "A. w e. _om ( Z ` ( (/) +o w ) ) = ( Z ` w )"

    def ps(cs):
        return cs.st("fveq2d", [cs.st("syl", [cs.get("s e. _om"), p.st("nna0r", [], "( s e. _om -> ( (/) +o s ) = s )")], "( (/) +o s ) = s")], "( Z ` ( (/) +o s ) ) = ( Z ` s )")
    shz = ral_intro(p, c, "w", "s", "_om", lambda w: "( Z ` ( (/) +o %s ) ) = ( Z ` %s )" % (w, w), ps)
    mT = {"A": "( C ` %s )" % OJ, "B": SPdE, "D": "A", "Y": "I", "K": "(/)", "S": "S", "X": "Z", "U": "U", "Z": "Z"}
    RB0 = RB("Z", "(/)", QQ)
    tv = kasm.apply(p, c, "kfldins", tinst(KFLDINS_H, mT), tinst(KFLDINS_C, mT), {"(/) e. _om": c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), SHZ: shz})
    assert tinst(KFLDINS_C, mT) == "%s = ( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (KITP, SPdE, SDI, RB0)
    rb0 = c.st("syl", [qd, p.st("krb0", [], "( %s e. %s -> %s = %s )" % (QQ, D2, RB0, QQ))], "%s = %s" % (RB0, QQ))
    KM = "( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (SPdE, SDI, QQ)
    lq = c.st("eqtr4d", [c.st("syl", [g("L = %s" % SDI), p.st("!cong", [], "( L = %s -> %s = %s )" % (SDI, KISP, KM))], "%s = %s" % (KISP, KM)),
                         c.st("syl", [rb0, p.st("!cong", [], "( %s = %s -> ( ( KI ` %s ) ` <. %s , <. %s , U >. >. ) = %s )" % (RB0, QQ, SPdE, SDI, RB0, KM))], "( ( KI ` %s ) ` <. %s , <. %s , U >. >. ) = %s" % (SPdE, SDI, RB0, KM))],
              "%s = ( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (KISP, SPdE, SDI, RB0))
    kk = c.st("eqtr4d", [tv, lq], "%s = %s" % (KITP, KISP))
    # KTo at the tree
    kil = c.st("syl2anc", [g("%s e. KEx" % SPdE), c.st("3jca", [g("L e. %s" % D1), qd, sU], "( L e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, QQ, D2, D3)),
                           p.st("kilw", [], "( ( %s e. KEx /\\ ( L e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s e. LW )" % (SPdE, D1, QQ, D2, D3, KISP))], "%s e. LW" % KISP)
    pvl = c.st("syl2anc", [kil, pvk, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (KISP, PV, KISP, PV))], "%s e. LW" % PV)
    v0l = c.st("eqeltrd", [v0, pvl], "%s e. LW" % V0J)
    vg = c.st("iftrued", [v0l], "%s = %s" % (VGJ, V0J))
    ktv = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [kt, vj], "%s = %s" % (KTO("( X LWm F )"), VGJ)), vg], "%s = %s" % (KTO("( X LWm F )"), V0J)), v0],
               "%s = %s" % (KTO("( X LWm F )"), PV))
    assert PV == KTOV
    kin = c.st("eqeltrd", [ktv, c.st("eleqtrrd", [pvk, kk], "%s e. %s" % (PV, KITP))], KTOIN1_C)
    c.st("jca", [ktv, kin], KTOIN1_C2)
    p.done()


if __name__ == "__main__":
    gen_ktoin1()
    open("k65c.msrc", "w").write("\n".join(kh.L) + "\n")
