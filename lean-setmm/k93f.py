#!/usr/bin/env python3
"""v2 (k93, sixth part): kontob1, ` KTw ` 's onto direction at one value of
an auxiliary former with a Step 4b container: for a fields valuation ` X `
of the recorded constructor ` O ` copied by the auxiliary constructor ` J `
(whose fields targeting its own former are ` O ` 's recursive positions),
with the induction hypothesis for the values of rank in ` P ` , ` kontow `
gives a fields valuation ` W ` of ` J ` at ` U ` that ` GQ ` converts back to
` X ` , and ` kontreeb ` a coherent tree of ` J ` 's former whose image under
` KTw ` is the tree with the label ` <. O , ( ZR ( X ) KTu fO ) >. ` ( ` kzrw `
blanks ` X ` 's recursive positions, ` krbrb ` ) and, at each branch
` <. k , (/) >. ` of a recursive position, the child ` X ` 's value there
( ` Q ` of ` W ` 's value, ` GQ ` being the conversion by ` Q ` at the
own-former fields).  Writes k93f.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import up, eq_sub, rw, trep
from k13c import rsp_at, ral_intro
from k24a import ZR, RP
from k24n import xtsh2
from k40c import G3, g3_at
from k40a import TGK
from k41h import Os
from k42c import BJ
from k42d import fJ, Mm, XTh, RPJ, PRs
from k57a import leaves_of
from k63a import D2, D3
from k64b import RB
from k65c import fO
from k66b import COt, RF, nest, Glob
from k69a import KRBRB_H, KRBRB_C
from k92a import SELF
from k92c import CVG as CVW, COND, KF
from k92f import CVQ, GQ, GQb, gq_at, QQ
from k92h import KZRW_H, KZRW
import k92b
from k93b import KONTOF_CTX
from k93c import KONTOW_H, KONTOW_C, WV2, CVI2, PB, kontow_qs
from k92o import EXTRA, KONT_H, KONT_C
del kh.L[:]

KTW = k92b.KTW
SELFJ = SELF("D", "J")
RPEO = RP("E", "O")
SRE = "%s = %s" % (SELFJ, RPEO)
_C = set(leaves_of(KONTOF_CTX))
KONTOB1_H = (KONTOF_CTX, (nest([l for l in EXTRA if l not in _C]), (("-. %s e. N" % Os("J"), "%s e. K" % Os("J")), SRE)))
ZRX = ZR("E", "O", "X")
CHX = "( X ` ( KSb ` <. %s , suc ( 1st ` y ) >. ) )" % fO
YB = "( <. O , ( %s KTu %s ) >. LWm LamL y e. ( %s X. { (/) } ) %s )" % (ZRX, fO, RPEO, CHX)
KONTOB1B = lambda t: "( %s = %s /\\ %s = %s )" % (RF(t), Os("J"), KTW(t), YB)
KONTOB1_C = "E. t e. %s %s" % (COt, KONTOB1B("t"))
XB = "x'"
_T = set(tstr(KONTOB1_H).split())
assert XB not in _T and "H" not in _T
assert TGK("D", "J", "k") in SELFJ and SELFJ == "{ k e. %s | %s = %s }" % (RPJ, TGK("D", "J", "k"), Os("J"))


def gen_kontob1():
    p = P("kontob1", "v2: a fields valuation of the recorded constructor copied by an auxiliary constructor whose former has a Step 4b container, whose auxiliary fields' values have preimages by the induction hypothesis, gives a coherent tree of the auxiliary former converting under ` KTw ` to the tree with the recorded constructor's label at the blanked valuation and the valuation's values at the recursive positions as children.")
    c = Ctx(p, KONTOB1_H)
    g = c.get
    sU, sZ, jM = g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm)
    fOJ, bK, kpb = g3_at(p, c, "J", jM, g(G3))
    sre, nOJ, npr = g(SRE), g("-. %s e. N" % Os("J")), g("-. %s" % PRs)
    kw = kasm.apply(p, c, "kontow", KONTOW_H, KONTOW_C, {})
    XTW2 = "%s e. %s" % (WV2, XTh(fJ, "U"))
    kx2 = c.st("simpld", [kw], XTW2)
    allp = c.st("simprd", [kw], "A. k e. %s %s" % (fJ, PB("k")))
    # W with its binder renamed apart from RB 's ( u )
    UB = "g0"
    assert UB not in set(c.H.split()) | set(WV2.split()) and "u" not in set(CVI2.split())
    RBF = lambda v: "if ( %s e. %s , ( %s ` %s ) , ( Z ` ( KSb ` <. %s , %s >. ) ) )" % (v, fJ, CVI2, v, v, fJ)
    assert WV2 == "( u e. _om |-> %s )" % RBF("u")
    WV3 = "( %s e. _om |-> %s )" % (UB, RBF(UB))
    wv23 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( u = %s -> %s = %s )" % (UB, RBF("u"), RBF(UB)))], "%s = %s" % (WV2, WV3))], "%s = %s" % (WV2, WV3))
    kx3, _x3 = rw(p, c, kx2, XTW2, wv23, WV2, WV3)
    allp3, _a3 = rw(p, c, allp, "A. k e. %s %s" % (fJ, PB("k")), wv23, WV2, WV3)
    PB3 = lambda k: trep(PB(k), WV2, WV3)
    wD = c.st("simpld", [xtsh2(p, c, BJ, bK, "Z", sZ, fJ, fOJ, kpb, "U", sU, WV3, kx3)], "%s e. %s" % (WV3, D2))
    xs = kontow_qs(p, c)
    xD = c.st("simpld", [xs], "X e. %s" % D2)
    # the constructor's tree at W
    KCB = lambda b: tinst(KONT_C, {"H": b})
    allk = ral_intro(p, c, XB, XB, XTh(fJ, "U"), KCB, lambda cv: kasm.apply(p, cv, "kontreeb", tinst(KONT_H, {"H": XB}), KCB(XB), {}))
    kt = rsp_at(p, c, XB, WV3, XTh(fJ, "U"), KCB, allk, kx3)
    LBW = "<. ( M ` J ) , ( %s KTu %s ) >." % (CVW(fJ, WV3), fJ)
    SXJ = "( %s X. { (/) } )" % SELFJ
    KS = lambda y: "( KSb ` <. %s , suc ( 1st ` %s ) >. )" % (fJ, y)
    CHW = lambda y: "( Q ` ( %s ` %s ) )" % (WV3, KS(y))
    VW = "( %s LWm LamL y e. %s %s )" % (LBW, SXJ, CHW("y"))
    assert KCB(WV3) == "E. t e. %s ( %s = %s /\\ %s = %s )" % (COt, RF("t"), Os("J"), KTW("t"), VW)
    # the label: X rebased from its converted values is X ( krbrb ) , and kzrw
    SHT = "A. t e. _om ( X ` ( %s +o t ) ) = ( %s ` t )" % (fJ, QQ)
    SHW = "A. w e. _om ( X ` ( %s +o w ) ) = ( %s ` w )" % (fJ, QQ)
    shw = c.st("sylib", [c.st("simprd", [xs], SHT), p.st("cbvralvw", [p.st("!cong", [], "( t = w -> ( ( X ` ( %s +o t ) ) = ( %s ` t ) <-> ( X ` ( %s +o w ) ) = ( %s ` w ) ) )" % (fJ, QQ, fJ, QQ))],
                                                        "( %s <-> %s )" % (SHT, SHW))], SHW)
    CQW = CVQ(fJ, WV3)
    AGW = "A. x e. %s ( %s ` x ) = ( X ` x )" % (fJ, CQW)
    assert "x" not in set(CQW.split())
    agw = c.st("sylib", [allp3, p.st("cbvralvw", [p.st("!cong", [], "( k = x -> ( %s <-> ( %s ` x ) = ( X ` x ) ) )" % (PB3("k"), CQW))], "( A. k e. %s %s <-> %s )" % (fJ, PB3("k"), AGW))], AGW)
    mR = {"V": "X", "N": fJ, "W": CQW, "R": QQ}
    assert tinst(KRBRB_H[1], mR) == (SHW, AGW)
    rbx = kasm.apply(p, c, "krbrb", tinst(KRBRB_H, mR), tinst(KRBRB_C, mR), {"X e. %s" % D2: xD, "%s e. _om" % fJ: fOJ, SHW: shw, AGW: agw})
    RBQ = RB(CQW, fJ, QQ)
    assert tinst(KRBRB_C, mR) == "%s = X" % RBQ
    FOE = "%s = %s" % (fO, fJ)
    mZ = {"V": WV3, "R": QQ}
    kz = kasm.apply(p, c, "kzrw", tinst(KZRW_H, mZ), tinst(KZRW, mZ), {"%s e. _om" % fJ: fOJ, FOE: g(FOE), SRE: sre, "%s e. %s" % (WV3, D2): wD})
    RBW = RB(CVW(fJ, WV3), fJ, QQ)
    assert tinst(KZRW, mZ) == "%s = %s" % (ZR("E", "O", RBQ), RBW)
    zx, ZXe = eq_sub(p, c, rbx, RBQ, "X", ZR("E", "O", RBQ))
    assert ZXe == ZRX
    zrw = c.st("eqtr3d", [zx, kz], "%s = %s" % (ZRX, RBW))
    # the tuple of the rebased valuation is the tuple of the valuation
    i0 = "d0"
    assert i0 not in set(c.H.split()) | set(RBW.split())
    RBb = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, CVW(fJ, WV3), u, QQ, u, fJ)
    assert RBW == "( u e. _om |-> %s )" % RBb("u")
    PR = lambda k: "( %s ` %s ) = ( %s ` %s )" % (RBW, k, CVW(fJ, WV3), k)

    def prb(ci):
        iF = ci.get("%s e. %s" % (i0, fJ))
        iO = ci.st("syl2anc", [iF, up(p, fOJ, "%s e. _om" % fJ, [c.H, ci.H]), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (i0, fJ, fJ, i0))], "%s e. _om" % i0)
        CI0 = "( %s ` %s )" % (CVW(fJ, WV3), i0)
        w1 = ci.st("syl2anc", [iO, ci.st("a1i", [p.st("ifex", [p.st("fvex", [], "%s e. _V" % CI0), p.st("fvex", [], "( %s ` ( KSb ` <. %s , %s >. ) ) e. _V" % (QQ, i0, fJ))], "%s e. _V" % RBb(i0))], "%s e. _V" % RBb(i0)),
                               p.st("fvmptg", [p.st("!cong", [], "( u = %s -> %s = %s )" % (i0, RBb("u"), RBb(i0))), p.st("eqid", [], "%s = %s" % (RBW, RBW))],
                                    "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (i0, RBb(i0), RBW, i0, RBb(i0)))], "( %s ` %s ) = %s" % (RBW, i0, RBb(i0)))
        return ci.st("eqtrd", [w1, ci.st("iftrued", [iF], "%s = %s" % (RBb(i0), CI0))], PR(i0))
    allr = ral_intro(p, c, "k", i0, fJ, PR, prb)
    TUE = "( %s KTu %s ) = ( %s KTu %s )" % (RBW, fJ, CVW(fJ, WV3), fJ)
    tu = c.st("syl21anc", [c.st("a1i", [p.st("pm3.2i", [kh.mptex(p, RBW), kh.mptex(p, CVW(fJ, WV3))], "( %s e. _V /\\ %s e. _V )" % (RBW, CVW(fJ, WV3)))], "( %s e. _V /\\ %s e. _V )" % (RBW, CVW(fJ, WV3))), fOJ, allr,
                          p.st("ktueq", [], "( ( ( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om ) /\\ A. k e. %s %s ) -> %s )" % (RBW, CVW(fJ, WV3), fJ, fJ, PR("k"), TUE))], TUE)
    TZX = "( %s KTu %s )" % (ZRX, fJ)
    t1, _T1 = eq_sub(p, c, zrw, ZRX, RBW, TZX)
    tz = c.st("eqtrd", [t1, tu], "%s = ( %s KTu %s )" % (TZX, CVW(fJ, WV3), fJ))
    LB1 = "<. O , ( %s KTu %s ) >." % (ZRX, fJ)
    l1 = c.st("eqtr4d", [c.st("syl", [g("( M ` J ) = O"), p.st("!cong", [], "( ( M ` J ) = O -> %s = <. O , ( %s KTu %s ) >. )" % (LBW, CVW(fJ, WV3), fJ))], "%s = <. O , ( %s KTu %s ) >." % (LBW, CVW(fJ, WV3), fJ)),
                         c.st("opeq2d", [tz], "%s = <. O , ( %s KTu %s ) >." % (LB1, CVW(fJ, WV3), fJ))], "%s = %s" % (LBW, LB1))
    # the children: Q of W at an own-former field is X there
    w0 = "z0"
    assert w0 not in set(c.H.split()) | set(CHW("y").split()) | set(SXJ.split())
    CHXJ = lambda y: "( X ` %s )" % KS(y)
    PT = lambda y: "%s = %s" % (CHW(y), CHXJ(y))
    jV = c.st("elexd", [jM], "J e. _V")
    rps = c.st("syl2anc", [Glob(p, c).vD, jV, p.st("kmrpss", [], "( ( D e. _V /\\ J e. _V ) -> %s C_ %s )" % (RPJ, fJ))], "%s C_ %s" % (RPJ, fJ))
    SCk = lambda k: "%s = %s" % (TGK("D", "J", k), Os("J"))

    def pw(cw):
        Lw = lambda lab, st: up(p, lab, st, [c.H, cw.H])
        wS = cw.get("%s e. %s" % (w0, SXJ))
        K1 = "( 1st ` %s )" % w0
        kS = cw.st("syl", [wS, p.st("xp1st", [], "( %s e. %s -> %s e. %s )" % (w0, SXJ, K1, SELFJ))], "%s e. %s" % (K1, SELFJ))
        el = cw.st("sylib", [kS, p.st("elrab", [p.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (K1, SCk("k"), SCk(K1)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (K1, SELFJ, K1, RPJ, SCk(K1)))],
                     "( %s e. %s /\\ %s )" % (K1, RPJ, SCk(K1)))
        kR = cw.st("simpld", [el], "%s e. %s" % (K1, RPJ))
        tgo = cw.st("simprd", [el], SCk(K1))
        kF = cw.st("sseldd", [Lw(rps, "%s C_ %s" % (RPJ, fJ)), kR], "%s e. %s" % (K1, fJ))
        I1 = KS(w0)
        kr = cw.st("syl2anc", [Lw(fOJ, "%s e. _om" % fJ), kF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fJ, K1, fJ, I1, fJ, fJ, I1, K1))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (I1, fJ, fJ, I1, K1))
        iF = cw.st("simpld", [kr], "%s e. %s" % (I1, fJ))
        ibk = cw.st("simprd", [kr], "( KSb ` <. %s , suc %s >. ) = %s" % (fJ, I1, K1))
        iO = cw.st("syl2anc", [iF, Lw(fOJ, "%s e. _om" % fJ), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (I1, fJ, fJ, I1))], "%s e. _om" % I1)
        # CVQ at the index
        KB = "( KSb ` <. %s , suc %s >. )" % (fJ, I1)
        WI = "( %s ` %s )" % (WV3, I1)
        CVb = lambda i: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) ) , ( %s ` %s ) )" % (i, fJ, GQ, fJ, i, WV3, i, WV3, i)
        assert CQW == "( i e. _om |-> %s )" % CVb("i")
        f1 = cw.st("syl2anc", [iO, cw.st("a1i", [p.st("ifex", [p.st("fvex", [], "( ( %s ` %s ) ` %s ) e. _V" % (GQ, KB, WI)), p.st("fvex", [], "%s e. _V" % WI)], "%s e. _V" % CVb(I1))], "%s e. _V" % CVb(I1)),
                               p.st("fvmptg", [p.st("!cong", [], "( i = %s -> %s = %s )" % (I1, CVb("i"), CVb(I1))), p.st("eqid", [], "%s = %s" % (CQW, CQW))],
                                    "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (I1, CVb(I1), CQW, I1, CVb(I1)))], "( %s ` %s ) = %s" % (CQW, I1, CVb(I1)))
        f2 = cw.st("eqtrd", [f1, cw.st("iftrued", [iF], "%s = ( ( %s ` %s ) ` %s )" % (CVb(I1), GQ, KB, WI))], "( %s ` %s ) = ( ( %s ` %s ) ` %s )" % (CQW, I1, GQ, KB, WI))
        f3 = cw.st("eqtrd", [f2, cw.st("fveq1d", [cw.st("fveq2d", [ibk], "( %s ` %s ) = ( %s ` %s )" % (GQ, KB, GQ, K1))], "( ( %s ` %s ) ` %s ) = ( ( %s ` %s ) ` %s )" % (GQ, KB, WI, GQ, K1, WI))],
                   "( %s ` %s ) = ( ( %s ` %s ) ` %s )" % (CQW, I1, GQ, K1, WI))
        # GQ at an own-former field is the conversion by Q
        kO = cw.st("syl2anc", [kF, Lw(fOJ, "%s e. _om" % fJ), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (K1, fJ, fJ, K1))], "%s e. _om" % K1)
        nT = cw.st("mtbird", [Lw(nOJ, "-. %s e. N" % Os("J")), cw.st("eleq1d", [tgo], "( %s e. N <-> %s e. N )" % (TGK("D", "J", K1), Os("J")))], "-. %s e. N" % TGK("D", "J", K1))
        cnd = cw.st("jca", [kR, cw.st("jca", [Lw(npr, "-. %s" % PRs), nT], "( -. %s /\\ -. %s e. N )" % (PRs, TGK("D", "J", K1)))], COND(K1))
        gk = cw.st("eqtrd", [gq_at(p, cw, K1, kO), cw.st("iftrued", [cnd], "%s = %s" % (GQb(K1), KF))], "( %s ` %s ) = %s" % (GQ, K1, KF))
        wl = cw.st("syl", [Lw(wD, "%s e. %s" % (WV3, D2)), p.st("kfvlw", [], "( %s e. %s -> %s e. LW )" % (WV3, D2, WI))], "%s e. LW" % WI)
        QW = "( Q ` %s )" % WI
        kf = cw.st("syl", [wl, p.st("fvmpt", [p.st("!cong", [], "( w' = %s -> ( Q ` w' ) = %s )" % (WI, QW)), p.st("eqid", [], "%s = %s" % (KF, KF)), p.st("fvex", [], "%s e. _V" % QW)],
                                    "( %s e. LW -> ( %s ` %s ) = %s )" % (WI, KF, WI, QW))], "( %s ` %s ) = %s" % (KF, WI, QW))
        qg = cw.st("eqtrd", [cw.st("fveq1d", [gk], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GQ, K1, WI, KF, WI)), kf], "( ( %s ` %s ) ` %s ) = %s" % (GQ, K1, WI, QW))
        f4 = cw.st("eqtrd", [f3, qg], "( %s ` %s ) = %s" % (CQW, I1, QW))
        ap = rsp_at(p, cw, "k", I1, fJ, PB3, Lw(allp3, "A. k e. %s %s" % (fJ, PB3("k"))), iF)
        assert CHW(w0) == QW and CHXJ(w0) == "( X ` %s )" % I1
        return cw.st("eqtr3d", [f4, ap], PT(w0))
    alw = ral_intro(p, c, "y", w0, SXJ, PT, pw)
    LCW, LCX = "LamL y e. %s %s" % (SXJ, CHW("y")), "LamL y e. %s %s" % (SXJ, CHXJ("y"))
    lq = c.st("syl", [alw, p.st("lamleq", [], "( A. y e. %s %s -> %s = %s )" % (SXJ, PT("y"), LCW, LCX))], "%s = %s" % (LCW, LCX))
    V1 = "( %s LWm %s )" % (LB1, LCX)
    v1 = c.st("oveq12d", [l1, lq], "%s = %s" % (VW, V1))
    v2l, V2 = eq_sub(p, c, sre, SELFJ, RPEO, V1)
    v3l, V3 = eq_sub(p, c, c.st("eqcomd", [g(FOE)], "%s = %s" % (fJ, fO)), fJ, fO, V2)
    assert V3 == YB, V3[:300]
    vy = c.st("eqtrd", [c.st("eqtrd", [v1, v2l], "%s = %s" % (VW, V2)), v3l], "%s = %s" % (VW, YB))
    KB1 = lambda t: "( %s = %s /\\ %s = %s )" % (RF(t), Os("J"), KTW(t), VW)
    bi = c.st("syl", [vy, p.st("!cong", [], "( %s = %s -> ( E. t e. %s %s <-> %s ) )" % (VW, YB, COt, KB1("t"), KONTOB1_C))], "( E. t e. %s %s <-> %s )" % (COt, KB1("t"), KONTOB1_C))
    c.st("mpbid", [kt, bi], KONTOB1_C)
    p.done()


if __name__ == "__main__":
    gen_kontob1()
    open("k93f.msrc", "w").write("\n".join(kh.L) + "\n")
