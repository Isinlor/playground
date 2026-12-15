#!/usr/bin/env python3
"""v2 (k93, third part): kontow, the common part of ` KTw ` 's onto direction
at one value (k69c's first half with k93b's fields).  For a fields valuation
` X ` of the recorded constructor ` O ` copied by the auxiliary constructor
` J ` , whose auxiliary fields' values have preimages by the induction
hypothesis: ` kxtcnvr ` with the roles of k65 reversed (per field
` kontofaw ` / ` kontofnw ` ) makes the converted valuation, rebased onto
` Z ` , a fields valuation ` W ` of ` J ` at ` U ` , and ` kontogw ` gives back
` X ` 's values from ` W ` 's under ` GQ ` .  Writes k93c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import up, trep
from k13c import rsp_at, ral_intro
from k40c import G3, g3_at
from k42c import BJ
from k42d import fJ, Mm, XTh
from k63a import D2
from k64b import RB, XTL, KXTCNVR_H, KXTCNVR_C
from k92f import BO, QQ, GQ, CVQ
from k93b import KONTOF_CTX, FX, GI, CVI, PFQ, QT, KONTOFA_H, KONTOFN_H, KONTOF_C, KONTOG_H, KONTOG_C, AUX, qq_d, xtsh_l, XTQ
from k63a import D1, D3
from k13b import KPS
del kh.L[:]

IB = "l0"
CVI2 = trep(CVI(fJ, "X"), "i", IB)
WV2 = RB(CVI2, fJ, "Z")
KONTOW_H = KONTOF_CTX
PB = lambda k: "( %s ` %s ) = ( X ` %s )" % (CVQ(fJ, WV2), k, k)
KONTOW_C = "( %s e. %s /\\ A. k e. %s %s )" % (WV2, XTh(fJ, "U"), fJ, PB("k"))
_T = set(tstr(KONTOW_H).split())
assert IB not in _T and "i" not in set(GI.split()) and "i" not in set(WV2.split()) and "k" not in set(CVQ(fJ, WV2).split())


def gen_kontow():
    p = P("kontow", "v2, ` KTw ` onto: a fields valuation of the recorded constructor copied by an auxiliary constructor, whose auxiliary fields' values have preimages by the induction hypothesis, converts by ` GI ` into a fields valuation of the auxiliary constructor that ` GQ ` converts back.")
    c = Ctx(p, KONTOW_H)
    g = c.get
    jM = g("J e. %s" % Mm)
    fOJ, bK, kpb = g3_at(p, c, "J", jM, g(G3))
    # the per-field hypothesis of kxtcnvr
    mO = {"S": "L", "L": "S", "R": QQ, "Q": "Z", "T": "U", "U": "U", "E": BJ, "F": BO, "N": fJ, "Z": "X", "G": GI}
    HYPRi = tinst(KXTCNVR_H[2][1], mO)
    BODY = lambda k: tinst(HYPRi[len("A. k e. %s " % fJ):], {"k": k})
    assert HYPRi == "A. k e. %s %s" % (fJ, BODY("k"))
    assert BODY(FX) == "( %s e. %s -> %s )" % (CVI(FX, PFQ(FX)), D2, KONTOF_C)

    def pt(ct):
        cd = Ctx(p, (ct.t, "%s e. %s" % (CVI(FX, PFQ(FX)), D2)))
        ca = Ctx(p, (cd.t, AUX(FX)))
        cn = Ctx(p, (cd.t, "-. %s" % AUX(FX)))
        ra = kasm.apply(p, ca, "kontofaw", KONTOFA_H, KONTOF_C, {})
        rn = kasm.apply(p, cn, "kontofnw", KONTOFN_H, KONTOF_C, {})
        r = p.st("pm2.61dan", [ra, rn], "( %s -> %s )" % (cd.H, KONTOF_C))
        return p.st("ex", [r], "( %s -> ( %s e. %s -> %s ) )" % (ct.H, CVI(FX, PFQ(FX)), D2, KONTOF_C))
    hyr = ral_intro(p, c, "k", FX, fJ, BODY, pt)
    qd = qq_d(p, c)
    kx = kasm.apply(p, c, "kxtcnvr", tinst(KXTCNVR_H, mO), tinst(KXTCNVR_C, mO),
                    {"%s e. %s" % (QQ, D2): qd, "%s e. KEx" % BJ: bK, KPS(BJ, fJ): kpb, "%s e. _om" % fJ: fOJ, HYPRi: hyr})
    WV = RB(CVI(fJ, "X"), fJ, "Z")
    assert tinst(KXTCNVR_C, mO) == "%s e. %s" % (WV, XTh(fJ, "U")) and XTh(fJ, "U") == XTL(BJ, fJ, "S", "Z", "U")
    # the conversion's binder renamed apart from CVQ 's
    CIb = lambda i: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( X ` %s ) ) , ( X ` %s ) )" % (i, fJ, GI, fJ, i, i, i)
    assert CVI(fJ, "X") == "( i e. _om |-> %s )" % CIb("i") and CVI2 == "( %s e. _om |-> %s )" % (IB, CIb(IB))
    ci2 = p.st("cbvmptv", [p.st("!cong", [], "( i = %s -> %s = %s )" % (IB, CIb("i"), CIb(IB)))], "%s = %s" % (CVI(fJ, "X"), CVI2))
    wv2 = p.st("ax-mp", [ci2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (CVI(fJ, "X"), CVI2, WV, WV2))], "%s = %s" % (WV, WV2))
    XTW2 = "%s e. %s" % (WV2, XTh(fJ, "U"))
    kx2 = c.st("eqeltrrd", [c.st("a1i", [wv2], "%s = %s" % (WV, WV2)), kx], XTW2)
    # GQ undoes GI , position by position
    ag = ral_intro(p, c, FX, FX, fJ, lambda x: tinst(KONTOG_C, {FX: x}), lambda cv: kasm.apply(p, cv, "kontogw", KONTOG_H, KONTOG_C, {}))
    AG = "A. %s e. %s %s" % (FX, fJ, KONTOG_C)
    i0 = "d0"
    assert i0 not in set(c.H.split()) | set(WV2.split()) | set(GI.split())
    CVb = lambda i: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) ) , ( %s ` %s ) )" % (i, fJ, GQ, fJ, i, WV2, i, WV2, i)
    RBb = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( Z ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, CVI2, u, u, fJ)
    assert CVQ(fJ, WV2) == "( i e. _om |-> %s )" % CVb("i") and WV2 == "( u e. _om |-> %s )" % RBb("u") and "i" not in set(WV2.split())

    def pos(ci):
        L = lambda lab, st: up(p, lab, st, [c.H, ci.H])
        iF = ci.get("%s e. %s" % (i0, fJ))
        iO = ci.st("syl2anc", [iF, L(fOJ, "%s e. _om" % fJ), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (i0, fJ, fJ, i0))], "%s e. _om" % i0)
        KB = "( KSb ` <. %s , suc %s >. )" % (fJ, i0)
        GB = "( ( %s ` %s ) ` ( X ` %s ) )" % (GI, KB, i0)
        WI = "( %s ` %s )" % (WV2, i0)
        f1 = ci.st("syl2anc", [iO, ci.st("a1i", [p.st("ifex", [p.st("fvex", [], "( ( %s ` %s ) ` %s ) e. _V" % (GQ, KB, WI)), p.st("fvex", [], "%s e. _V" % WI)], "%s e. _V" % CVb(i0))], "%s e. _V" % CVb(i0)),
                               p.st("fvmptg", [p.st("!cong", [], "( i = %s -> %s = %s )" % (i0, CVb("i"), CVb(i0))), p.st("eqid", [], "%s = %s" % (CVQ(fJ, WV2), CVQ(fJ, WV2)))],
                                    "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (i0, CVb(i0), CVQ(fJ, WV2), i0, CVb(i0)))],
                   "( %s ` %s ) = %s" % (CVQ(fJ, WV2), i0, CVb(i0)))
        f2 = ci.st("eqtrd", [f1, ci.st("iftrued", [iF], "%s = ( ( %s ` %s ) ` %s )" % (CVb(i0), GQ, KB, WI))], "( %s ` %s ) = ( ( %s ` %s ) ` %s )" % (CVQ(fJ, WV2), i0, GQ, KB, WI))
        CI0 = "( %s ` %s )" % (CVI2, i0)
        w1 = ci.st("syl2anc", [iO, ci.st("a1i", [p.st("ifex", [p.st("fvex", [], "%s e. _V" % CI0), p.st("fvex", [], "( Z ` ( KSb ` <. %s , %s >. ) ) e. _V" % (i0, fJ))], "%s e. _V" % RBb(i0))], "%s e. _V" % RBb(i0)),
                               p.st("fvmptg", [p.st("!cong", [], "( u = %s -> %s = %s )" % (i0, RBb("u"), RBb(i0))), p.st("eqid", [], "%s = %s" % (WV2, WV2))],
                                    "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (i0, RBb(i0), WV2, i0, RBb(i0)))], "%s = %s" % (WI, RBb(i0)))
        w2 = ci.st("eqtrd", [w1, ci.st("iftrued", [iF], "%s = %s" % (RBb(i0), CI0))], "%s = %s" % (WI, CI0))
        c1 = ci.st("syl2anc", [iO, ci.st("a1i", [p.st("ifex", [p.st("fvex", [], "%s e. _V" % GB), p.st("fvex", [], "( X ` %s ) e. _V" % i0)], "%s e. _V" % CIb(i0))], "%s e. _V" % CIb(i0)),
                               p.st("fvmptg", [p.st("!cong", [], "( %s = %s -> %s = %s )" % (IB, i0, CIb(IB), CIb(i0))), p.st("eqid", [], "%s = %s" % (CVI2, CVI2))],
                                    "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (i0, CIb(i0), CVI2, i0, CIb(i0)))], "%s = %s" % (CI0, CIb(i0)))
        c2 = ci.st("eqtrd", [c1, ci.st("iftrued", [iF], "%s = %s" % (CIb(i0), GB))], "%s = %s" % (CI0, GB))
        wg = ci.st("eqtrd", [w2, c2], "%s = %s" % (WI, GB))
        f3 = ci.st("eqtrd", [f2, ci.st("fveq2d", [wg], "( ( %s ` %s ) ` %s ) = ( ( %s ` %s ) ` %s )" % (GQ, KB, WI, GQ, KB, GB))], "( %s ` %s ) = ( ( %s ` %s ) ` %s )" % (CVQ(fJ, WV2), i0, GQ, KB, GB))
        # the binder of position i and back
        kr = ci.st("syl2anc", [L(fOJ, "%s e. _om" % fJ), iF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fJ, i0, fJ, KB, fJ, fJ, KB, i0))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (KB, fJ, fJ, KB, i0))
        kbF = ci.st("simpld", [kr], "%s e. %s" % (KB, fJ))
        kbi = ci.st("simprd", [kr], "( KSb ` <. %s , suc %s >. ) = %s" % (fJ, KB, i0))
        gk = rsp_at(p, ci, FX, KB, fJ, lambda x: tinst(KONTOG_C, {FX: x}), L(ag, AG), kbF)
        GQK = tinst(KONTOG_C, {FX: KB})
        assert GQK == "( ( %s ` %s ) ` ( ( %s ` %s ) ` %s ) ) = %s" % (GQ, KB, GI, KB, QT(KB), QT(KB)) and QT(KB) == "( X ` ( KSb ` <. %s , suc %s >. ) )" % (fJ, KB)
        qi = ci.st("fveq2d", [kbi], "%s = ( X ` %s )" % (QT(KB), i0))
        GQ2 = "( ( %s ` %s ) ` %s ) = ( X ` %s )" % (GQ, KB, GB, i0)
        gq2 = ci.st("mpbid", [gk, ci.st("syl", [qi, p.st("!cong", [], "( %s = ( X ` %s ) -> ( %s <-> %s ) )" % (QT(KB), i0, GQK, GQ2))], "( %s <-> %s )" % (GQK, GQ2))], GQ2)
        return ci.st("eqtrd", [f3, gq2], PB(i0))
    allp = ral_intro(p, c, "k", i0, fJ, PB, pos)
    c.st("jca", [kx2, allp], KONTOW_C)
    p.done()


def kontow_qs(p, c):
    """( c.H -> ( X e. D2 /\\ A. t e. _om ( X ` ( fJ +o t ) ) = ( QQ ` t ) ) ) in a context with KONTOF_CTX 's facts"""
    g = c.get
    fOJ = g3_at(p, c, "J", g("J e. %s" % Mm), g(G3))[0]
    return xtsh_l(p, c, BO, g("%s e. KEx" % BO), QQ, qq_d(p, c), fJ, fOJ, g(KPS(BO, fJ)), "L", g("L e. %s" % D1), "U", g("U e. %s" % D3), "X", g("X e. %s" % XTQ))


if __name__ == "__main__":
    gen_kontow()
    open("k93c.msrc", "w").write("\n".join(kh.L) + "\n")
