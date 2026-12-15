#!/usr/bin/env python3
"""Step 4d (k69, third part): konto1, KTo's onto direction at one value (v1).
For a fields valuation ` Q ` of the recorded constructor ` O ` copied by the
auxiliary constructor ` J ` , with the induction hypothesis for values of
smaller rank than ` ( Q KTu fJ ) ` : ` kxtcnvr ` with the roles of k65
reversed (per field ` kontofa ` / ` kontofn ` ) makes the converted valuation,
rebased onto ` Z ` , a fields valuation ` W ` of ` J ` at ` U ` ; ` kontree `
gives a coherent tree of ` J ` 's former converting to
` <. ( M ` J ) , ( CVG ( fJ , W ) KTu fJ ) >. ` , and ` kontog ` with
` ktueq ` makes that ` <. O , ( Q KTu fO ) >. ` .  Writes k69c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import up, trep
from k13c import rsp_at, ral_intro
from k40c import G3, g3_at
from k41h import Os
from k42c import BJ
from k42d import fJ, Mm, XTh
from k57a import leaves_of
from k63a import CV, D1, D2, D3
from k64a import GG, KTO, CVG
from k64b import RB, XTL, KXTCNVR_H, KXTCNVR_C
from k65b import AUX, BO, QQ, KPS
from k65c import fO
from k66b import COt, RF, nest
from k68c import EXTRA, KONT_H, KONT_C
from k69b import (KONTOF_CTX, FX, GI, CVI, PFQ, WRQ, QT, XTQ, KONTOFA_H, KONTOFN_H, KONTOF_C, KONTOG_H, KONTOG_C, qq_d, xtsh_l)
del kh.L[:]

_C = set(leaves_of(KONTOF_CTX))
KONTO1_H = (KONTOF_CTX, (nest([l for l in EXTRA if l not in _C]), "-. %s e. N" % Os("J")))
KONTOV = "<. O , ( Q KTu %s ) >." % fO
KONTO1B = lambda t: "( %s = %s /\\ %s = %s )" % (RF(t), Os("J"), KTO(t), KONTOV)
KONTO1_C = "E. t e. %s %s" % (COt, KONTO1B("t"))
WV = RB(CVI(fJ, "Q"), fJ, "Z")
IB = "l0"
CVI2 = trep(CVI(fJ, "Q"), "i", IB)
WV2 = RB(CVI2, fJ, "Z")
XB = "x'"
assert FX not in set(tstr(KONTO1_H).split()) and "i" not in set(GI.split()) and XB not in set(tstr(KONTO1_H).split()) and IB not in set(tstr(KONTO1_H).split())


def gen_konto1():
    p = P("konto1", "v1: a fields valuation of the recorded constructor copied by an auxiliary constructor, whose auxiliary fields' values have preimages by the induction hypothesis, gives a coherent tree of the auxiliary former converting to the recorded constructor's value.")
    c = Ctx(p, KONTO1_H)
    g = c.get
    sS, sU, sZ, jM = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm)
    fOJ, bK, kpb = g3_at(p, c, "J", jM, g(G3))
    # the per-field hypothesis of kxtcnvr
    mO = {"S": "L", "L": "S", "R": QQ, "Q": "Z", "T": "U", "U": "U", "E": BJ, "F": BO, "N": fJ, "Z": "Q", "G": GI}
    HYPRi = tinst(KXTCNVR_H[2][1], mO)
    BODY = lambda k: tinst(HYPRi[len("A. k e. %s " % fJ):], {"k": k})
    assert HYPRi == "A. k e. %s %s" % (fJ, BODY("k"))
    assert BODY(FX) == "( %s e. %s -> %s )" % (CVI(FX, PFQ(FX)), D2, KONTOF_C)

    def pt(ct):
        cd = Ctx(p, (ct.t, "%s e. %s" % (CVI(FX, PFQ(FX)), D2)))
        ca = Ctx(p, (cd.t, AUX(FX)))
        cn = Ctx(p, (cd.t, "-. %s" % AUX(FX)))
        ra = kasm.apply(p, ca, "kontofa", KONTOFA_H, KONTOF_C, {})
        rn = kasm.apply(p, cn, "kontofn", KONTOFN_H, KONTOF_C, {})
        r = p.st("pm2.61dan", [ra, rn], "( %s -> %s )" % (cd.H, KONTOF_C))
        return p.st("ex", [r], "( %s -> ( %s e. %s -> %s ) )" % (ct.H, CVI(FX, PFQ(FX)), D2, KONTOF_C))
    hyr = ral_intro(p, c, "k", FX, fJ, BODY, pt)
    qd = qq_d(p, c)
    kx = kasm.apply(p, c, "kxtcnvr", tinst(KXTCNVR_H, mO), tinst(KXTCNVR_C, mO),
                    {"%s e. %s" % (QQ, D2): qd, "%s e. KEx" % BJ: bK, KPS(BJ, fJ): kpb, "%s e. _om" % fJ: fOJ, HYPRi: hyr})
    XTW = "%s e. %s" % (WV, XTh(fJ, "U"))
    assert tinst(KXTCNVR_C, mO) == XTW and XTh(fJ, "U") == XTL(BJ, fJ, "S", "Z", "U")
    # the constructor's tree at W , with the conversion's binder renamed apart from CVG 's
    CIb = lambda i: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( Q ` %s ) ) , ( Q ` %s ) )" % (i, fJ, GI, fJ, i, i, i)
    assert CVI(fJ, "Q") == "( i e. _om |-> %s )" % CIb("i") and CVI2 == "( %s e. _om |-> %s )" % (IB, CIb(IB))
    ci2 = p.st("cbvmptv", [p.st("!cong", [], "( i = %s -> %s = %s )" % (IB, CIb("i"), CIb(IB)))], "%s = %s" % (CVI(fJ, "Q"), CVI2))
    wv2 = p.st("ax-mp", [ci2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (CVI(fJ, "Q"), CVI2, WV, WV2))], "%s = %s" % (WV, WV2))
    XTW2 = "%s e. %s" % (WV2, XTh(fJ, "U"))
    kx2 = c.st("eqeltrrd", [c.st("a1i", [wv2], "%s = %s" % (WV, WV2)), kx], XTW2)
    XTX = "%s e. %s" % (XB, XTh(fJ, "U"))
    KCB = lambda b: tinst(KONT_C, {"B": b})
    allk = ral_intro(p, c, XB, XB, XTh(fJ, "U"), KCB, lambda cv: kasm.apply(p, cv, "kontree", tinst(KONT_H, {"B": XB}), KCB(XB), {}))
    kt = rsp_at(p, c, XB, WV2, XTh(fJ, "U"), KCB, allk, kx2)
    KTV = "<. ( M ` J ) , ( %s KTu %s ) >." % (CVG(fJ, WV2), fJ)
    assert KCB(WV2) == "E. t e. %s ( %s = %s /\\ %s = %s )" % (COt, RF("t"), Os("J"), KTO("t"), KTV)
    # its conversion is O 's value at Q
    ag = ral_intro(p, c, FX, FX, fJ, lambda x: tinst(KONTOG_C, {FX: x}), lambda cv: kasm.apply(p, cv, "kontog", KONTOG_H, KONTOG_C, {}))
    AG = "A. %s e. %s %s" % (FX, fJ, KONTOG_C)
    i0 = "d0"
    assert i0 not in set(c.H.split()) | set(WV2.split()) | set(GI.split())
    CVb = lambda i: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) ) , ( %s ` %s ) )" % (i, fJ, GG, fJ, i, WV2, i, WV2, i)
    RBb = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( Z ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, CVI2, u, u, fJ)
    assert CVG(fJ, WV2) == "( i e. _om |-> %s )" % CVb("i") and WV2 == "( u e. _om |-> %s )" % RBb("u") and "i" not in set(WV2.split())

    def pos(ci):
        L = lambda lab, st: up(p, lab, st, [c.H, ci.H])
        iF = ci.get("%s e. %s" % (i0, fJ))
        iO = ci.st("syl2anc", [iF, L(fOJ, "%s e. _om" % fJ), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (i0, fJ, fJ, i0))], "%s e. _om" % i0)
        KB = "( KSb ` <. %s , suc %s >. )" % (fJ, i0)
        GB = "( ( %s ` %s ) ` ( Q ` %s ) )" % (GI, KB, i0)
        WI = "( %s ` %s )" % (WV2, i0)
        f1 = ci.st("syl2anc", [iO, ci.st("a1i", [p.st("ifex", [p.st("fvex", [], "( ( %s ` %s ) ` %s ) e. _V" % (GG, KB, WI)), p.st("fvex", [], "%s e. _V" % WI)], "%s e. _V" % CVb(i0))], "%s e. _V" % CVb(i0)),
                               p.st("fvmptg", [p.st("!cong", [], "( i = %s -> %s = %s )" % (i0, CVb("i"), CVb(i0))), p.st("eqid", [], "%s = %s" % (CVG(fJ, WV2), CVG(fJ, WV2)))],
                                    "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (i0, CVb(i0), CVG(fJ, WV2), i0, CVb(i0)))],
                   "( %s ` %s ) = %s" % (CVG(fJ, WV2), i0, CVb(i0)))
        f2 = ci.st("eqtrd", [f1, ci.st("iftrued", [iF], "%s = ( ( %s ` %s ) ` %s )" % (CVb(i0), GG, KB, WI))], "( %s ` %s ) = ( ( %s ` %s ) ` %s )" % (CVG(fJ, WV2), i0, GG, KB, WI))
        CI0 = "( %s ` %s )" % (CVI2, i0)
        w1 = ci.st("syl2anc", [iO, ci.st("a1i", [p.st("ifex", [p.st("fvex", [], "%s e. _V" % CI0), p.st("fvex", [], "( Z ` ( KSb ` <. %s , %s >. ) ) e. _V" % (i0, fJ))], "%s e. _V" % RBb(i0))], "%s e. _V" % RBb(i0)),
                               p.st("fvmptg", [p.st("!cong", [], "( u = %s -> %s = %s )" % (i0, RBb("u"), RBb(i0))), p.st("eqid", [], "%s = %s" % (WV2, WV2))],
                                    "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (i0, RBb(i0), WV2, i0, RBb(i0)))], "%s = %s" % (WI, RBb(i0)))
        w2 = ci.st("eqtrd", [w1, ci.st("iftrued", [iF], "%s = %s" % (RBb(i0), CI0))], "%s = %s" % (WI, CI0))
        c1 = ci.st("syl2anc", [iO, ci.st("a1i", [p.st("ifex", [p.st("fvex", [], "%s e. _V" % GB), p.st("fvex", [], "( Q ` %s ) e. _V" % i0)], "%s e. _V" % CIb(i0))], "%s e. _V" % CIb(i0)),
                               p.st("fvmptg", [p.st("!cong", [], "( %s = %s -> %s = %s )" % (IB, i0, CIb(IB), CIb(i0))), p.st("eqid", [], "%s = %s" % (CVI2, CVI2))],
                                    "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (i0, CIb(i0), CVI2, i0, CIb(i0)))], "%s = %s" % (CI0, CIb(i0)))
        c2 = ci.st("eqtrd", [c1, ci.st("iftrued", [iF], "%s = %s" % (CIb(i0), GB))], "%s = %s" % (CI0, GB))
        wg = ci.st("eqtrd", [w2, c2], "%s = %s" % (WI, GB))
        f3 = ci.st("eqtrd", [f2, ci.st("fveq2d", [wg], "( ( %s ` %s ) ` %s ) = ( ( %s ` %s ) ` %s )" % (GG, KB, WI, GG, KB, GB))], "( %s ` %s ) = ( ( %s ` %s ) ` %s )" % (CVG(fJ, WV2), i0, GG, KB, GB))
        # the binder of position i and back
        kr = ci.st("syl2anc", [L(fOJ, "%s e. _om" % fJ), iF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fJ, i0, fJ, KB, fJ, fJ, KB, i0))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (KB, fJ, fJ, KB, i0))
        kbF = ci.st("simpld", [kr], "%s e. %s" % (KB, fJ))
        kbi = ci.st("simprd", [kr], "( KSb ` <. %s , suc %s >. ) = %s" % (fJ, KB, i0))
        gk = rsp_at(p, ci, FX, KB, fJ, lambda x: tinst(KONTOG_C, {FX: x}), L(ag, AG), kbF)
        GQ = tinst(KONTOG_C, {FX: KB})
        assert GQ == "( ( %s ` %s ) ` ( ( %s ` %s ) ` %s ) ) = %s" % (GG, KB, GI, KB, QT(KB), QT(KB)) and QT(KB) == "( Q ` ( KSb ` <. %s , suc %s >. ) )" % (fJ, KB)
        qi = ci.st("fveq2d", [kbi], "%s = ( Q ` %s )" % (QT(KB), i0))
        GQ2 = "( ( %s ` %s ) ` %s ) = ( Q ` %s )" % (GG, KB, GB, i0)
        gq2 = ci.st("mpbid", [gk, ci.st("syl", [qi, p.st("!cong", [], "( %s = ( Q ` %s ) -> ( %s <-> %s ) )" % (QT(KB), i0, GQ, GQ2))], "( %s <-> %s )" % (GQ, GQ2))], GQ2)
        return ci.st("eqtrd", [f3, gq2], "( %s ` %s ) = ( Q ` %s )" % (CVG(fJ, WV2), i0, i0))
    PB = lambda k: "( %s ` %s ) = ( Q ` %s )" % (CVG(fJ, WV2), k, k)
    allp = ral_intro(p, c, "k", i0, fJ, PB, pos)
    qD = c.st("simpld", [k69b_qs(p, c)], "Q e. %s" % D2)
    TUE = "( %s KTu %s ) = ( Q KTu %s )" % (CVG(fJ, WV2), fJ, fJ)
    tu = c.st("syl21anc", [c.st("jca", [c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % CVG(fJ, WV2))], "%s e. _V" % CVG(fJ, WV2)), c.st("elexd", [qD], "Q e. _V")],
                               "( %s e. _V /\\ Q e. _V )" % CVG(fJ, WV2)), fOJ, allp,
                          p.st("ktueq", [], "( ( ( ( %s e. _V /\\ Q e. _V ) /\\ %s e. _om ) /\\ A. k e. %s %s ) -> %s )" % (CVG(fJ, WV2), fJ, fJ, PB("k"), TUE))], TUE)
    V1 = KTV
    V2 = "<. O , ( Q KTu %s ) >." % fJ
    e1 = c.st("syl", [g("( M ` J ) = O"), p.st("!cong", [], "( ( M ` J ) = O -> %s = <. O , ( %s KTu %s ) >. )" % (V1, CVG(fJ, WV2), fJ))], "%s = <. O , ( %s KTu %s ) >." % (V1, CVG(fJ, WV2), fJ))
    e2 = c.st("syl", [tu, p.st("!cong", [], "( %s -> <. O , ( %s KTu %s ) >. = %s )" % (TUE, CVG(fJ, WV2), fJ, V2))], "<. O , ( %s KTu %s ) >. = %s" % (CVG(fJ, WV2), fJ, V2))
    FOE = "%s = %s" % (fO, fJ)
    e3 = c.st("syl", [c.st("eqcomd", [g(FOE)], "%s = %s" % (fJ, fO)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (fJ, fO, V2, KONTOV))], "%s = %s" % (V2, KONTOV))
    vv = c.st("eqtrd", [c.st("eqtrd", [e1, e2], "%s = %s" % (V1, V2)), e3], "%s = %s" % (V1, KONTOV))
    KB1 = lambda t: "( %s = %s /\\ %s = %s )" % (RF(t), Os("J"), KTO(t), V1)
    bi = c.st("syl", [vv, p.st("!cong", [], "( %s = %s -> ( E. t e. %s %s <-> %s ) )" % (V1, KONTOV, COt, KB1("t"), KONTO1_C))], "( E. t e. %s %s <-> %s )" % (COt, KB1("t"), KONTO1_C))
    c.st("mpbid", [kt, bi], KONTO1_C)
    p.done()


def k69b_qs(p, c):
    """( c.H -> ( Q e. D2 /\\ A. t e. _om ... ) )"""
    g = c.get
    fOJ = g3_at(p, c, "J", g("J e. %s" % Mm), g(G3))[0]
    return xtsh_l(p, c, BO, g("%s e. KEx" % BO), QQ, qq_d(p, c), fJ, fOJ, g(KPS(BO, fJ)), "L", g("L e. %s" % D1), "U", g("U e. %s" % D3), "Q", g("Q e. %s" % XTQ))


if __name__ == "__main__":
    gen_konto1()
    open("k69c.msrc", "w").write("\n".join(kh.L) + "\n")
