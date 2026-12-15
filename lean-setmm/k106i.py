#!/usr/bin/env python3
"""v3 copy of k96h (base ` Z ` , a hypothesis): kcvsagwp, the restored recursor's converter and
a rule's converter agree on the motives and the minor premises.  When the
entries of the recursor valuation ` q0 ` after its major premise are the
entries of the rule valuation ` w0 ` after its ` F ` fields, the two
converters take the same value at every binder ` b ` before ` NFM ` (the
minor premises read the same earlier entries: ` PFq ( q0 , b ) =
PFr ( w0 , b ) ` ), and the converted prefixes agree up to ` NFM ` (induction
along ` seqom ` , ` kctvalw ` and ` kcnvvalw ` for the converters' values).
Writes k106i.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from karith import Arith
from k13b import up, rw, eq_sub
from k13c import rsp_at, ral_intro
from k63a import D2
from k72a import NFM, NS
from k41h import NF, Mm
from k105b import MCV
from k105e import B0, GVq, GVL, CVSq, FFq, JCV, NCq, PFq
from k106g import F, NLr, FRq, GRq, GRL, CVSr, NCr, PFr, FCV
from k106h import KCTVAL_H, KCNVVAL_H, KCTVAL_C, KCNVVAL_C
del kh.L[:]

KTW = k92b.KTW

om = lambda x: "%s e. _om" % x
SH = "A. u e. _om ( q0 ` suc u ) = ( w0 ` ( %s +o u ) )" % F
KCVSAG_H = (("w0 e. %s" % D2, "q0 e. %s" % D2, SH), ("%s e. _om" % NF, "%s e. _om" % Mm, "%s e. _om" % F), "%s e. %s" % (B0, D2))
C1b = lambda b, a, y: "%s = %s" % (GVL("q0", b, a, y), GRL("w0", b, a, y))
C1 = "A. b e. %s A. a e. %s A. y e. LW %s" % (NFM, D2, C1b("b", "a", "y"))
C2b = lambda k: "%s = %s" % (CVSq("q0", k), CVSr("w0", k))
C2 = "A. k e. suc %s %s" % (NFM, C2b("k"))
KCVSAG_C = "( %s /\\ %s )" % (C1, C2)


def gen_kcvsagw():
    p = P("kcvsagwp", "When a recursor valuation's entries after the major premise are a rule valuation's entries after the fields, the two converters agree on the motives and the minor "
          "premises, and so do the converted prefixes up to the major premise.")
    H = tstr(KCVSAG_H)
    c = Ctx(p, KCVSAG_H)
    g = c.get
    w0D, q0D, sh, nfO, mO, fO = g("w0 e. %s" % D2), g("q0 e. %s" % D2), g(SH), g(om(NF)), g(om(Mm)), g(om(F))
    A = Arith(p, c, {NF: nfO, Mm: mO, F: fO})
    nfm, nsO, nlO = A.mem(NFM), A.mem(NS), A.mem(NLr)
    # C1
    c1 = Ctx(p, (c.t, ("b e. %s" % NFM, "a e. %s" % D2, "y e. LW")))
    ch1 = [c.H, c1.H]
    L1 = lambda lab, st: up(p, lab, st, ch1)
    bM = c1.get("b e. %s" % NFM)
    nfm1, nf1, f1, nl1, ns1 = L1(nfm, om(NFM)), L1(nfO, om(NF)), L1(fO, om(F)), L1(nlO, om(NLr)), L1(nsO, om(NS))
    bO = c1.st("syl2anc", [bM, nfm1, p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NFM, NFM))], om("b"))
    GQ, GR = GVq("q0", "b", "a", "y"), GRq("w0", "b", "a", "y")
    cA = Ctx(p, (c1.t, "b e. %s" % NF))
    bF = cA.get("b e. %s" % NF)
    eA = cA.st("eqtr4d", [cA.st("iftrued", [bF], "%s = %s" % (GQ, MCV("b", "y"))), cA.st("iftrued", [bF], "%s = %s" % (GR, MCV("b", "y")))], "%s = %s" % (GQ, GR))
    cB = Ctx(p, (c1.t, "-. b e. %s" % NF))
    chB = [c.H, c1.H, cB.H]
    LB = lambda lab, st: up(p, lab, st, chB)
    LBb = lambda lab, st: up(p, lab, st, [c1.H, cB.H])
    nbF = cB.get("-. b e. %s" % NF)
    bMB = LBb(bM, "b e. %s" % NFM)
    nbe = cB.st("syl2anc", [bMB, cB.st("a1i", [p.st("elirr", [], "-. %s e. %s" % (NFM, NFM))], "-. %s e. %s" % (NFM, NFM)),
                            p.st("nelneq", [], "( ( b e. %s /\\ -. %s e. %s ) -> -. b = %s )" % (NFM, NFM, NFM, NFM))], "-. b = %s" % NFM)
    IFQ = "if ( b = %s , %s , %s )" % (NFM, JCV("y"), NCq("q0", "b", "a", "y"))
    IFR = "if ( b e. %s , %s , %s )" % (NFM, NCr("w0", "b", "a", "y"), FCV("b", "y"))
    gq = cB.st("eqtrd", [cB.st("iffalsed", [nbF], "%s = %s" % (GQ, IFQ)), cB.st("iffalsed", [nbe], "%s = %s" % (IFQ, NCq("q0", "b", "a", "y")))], "%s = %s" % (GQ, NCq("q0", "b", "a", "y")))
    gr = cB.st("eqtrd", [cB.st("iffalsed", [nbF], "%s = %s" % (GR, IFR)), cB.st("iftrued", [bMB], "%s = %s" % (IFR, NCr("w0", "b", "a", "y")))], "%s = %s" % (GR, NCr("w0", "b", "a", "y")))
    # the prefixes read off q0 and w0 agree
    DQ = "( KSb ` <. %s , b >. )" % NFM
    nfmB, nsB, nlB, fB = LB(nfm, om(NFM)), LB(nsO, om(NS)), LB(nlO, om(NLr)), LB(fO, om(F))
    bOB = LBb(bO, om("b"))
    kq = cB.st("syl2anc", [nfmB, bMB, p.st("ksbk", [], "( ( %s e. _om /\\ b e. %s ) -> ( %s e. _om /\\ ( b +o %s ) = %s ) )" % (NFM, NFM, DQ, DQ, NFM))], "( %s e. _om /\\ ( b +o %s ) = %s )" % (DQ, DQ, NFM))
    dqO, dqe = cB.st("simpld", [kq], om(DQ)), cB.st("simprd", [kq], "( b +o %s ) = %s" % (DQ, NFM))
    bNS = cB.st("syl", [bMB, p.st("elelsuc", [], "( b e. %s -> b e. %s )" % (NFM, NS))], "b e. %s" % NS)
    bNL = cB.st("sseldd", [cB.st("syl2anc", [nfmB, fB, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (NFM, F, NFM, NLr))], "%s C_ %s" % (NFM, NLr)), bMB], "b e. %s" % NLr)
    KSQ, KSR = "( KSb ` <. %s , b >. )" % NS, "( KSb ` <. %s , b >. )" % NLr
    kS = cB.st("syl2anc", [nsB, bNS, p.st("ksbk", [], "( ( %s e. _om /\\ b e. %s ) -> ( %s e. _om /\\ ( b +o %s ) = %s ) )" % (NS, NS, KSQ, KSQ, NS))], "( %s e. _om /\\ ( b +o %s ) = %s )" % (KSQ, KSQ, NS))
    kL = cB.st("syl2anc", [nlB, bNL, p.st("ksbk", [], "( ( %s e. _om /\\ b e. %s ) -> ( %s e. _om /\\ ( b +o %s ) = %s ) )" % (NLr, NLr, KSR, KSR, NLr))], "( %s e. _om /\\ ( b +o %s ) = %s )" % (KSR, KSR, NLr))
    ksqO, ksq = cB.st("simpld", [kS], om(KSQ)), cB.st("simprd", [kS], "( b +o %s ) = %s" % (KSQ, NS))
    ksrO, ksr = cB.st("simpld", [kL], om(KSR)), cB.st("simprd", [kL], "( b +o %s ) = %s" % (KSR, NLr))
    AB = Arith(p, cB, {"b": bOB, DQ: dqO, F: fB, NF: LB(nfO, om(NF)), Mm: LB(mO, om(Mm))})
    SDQ = "suc %s" % DQ
    s1 = AB.eq("( b +o %s )" % SDQ, "suc ( b +o %s )" % DQ)
    s2 = cB.st("eqtrd", [s1, cB.st("suceqd", [dqe], "suc ( b +o %s ) = %s" % (DQ, NS))], "( b +o %s ) = %s" % (SDQ, NS))
    sdO = AB.mem(SDQ)
    canq = cB.st("mpbid", [cB.st("eqtr4d", [ksq, s2], "( b +o %s ) = ( b +o %s )" % (KSQ, SDQ)),
                           cB.st("syl3anc", [bOB, ksqO, sdO, p.st("nnacan", [], "( ( b e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( b +o %s ) = ( b +o %s ) <-> %s = %s ) )" % (KSQ, SDQ, KSQ, SDQ, KSQ, SDQ))],
                                 "( ( b +o %s ) = ( b +o %s ) <-> %s = %s )" % (KSQ, SDQ, KSQ, SDQ))], "%s = %s" % (KSQ, SDQ))
    DF = "( %s +o %s )" % (DQ, F)
    r1 = AB.eq("( b +o %s )" % DF, "( ( b +o %s ) +o %s )" % (DQ, F))
    r2 = cB.st("eqtrd", [r1, cB.st("oveq1d", [dqe], "( ( b +o %s ) +o %s ) = %s" % (DQ, F, NLr))], "( b +o %s ) = %s" % (DF, NLr))
    canr = cB.st("mpbid", [cB.st("eqtr4d", [ksr, r2], "( b +o %s ) = ( b +o %s )" % (KSR, DF)),
                           cB.st("syl3anc", [bOB, ksrO, AB.mem(DF), p.st("nnacan", [], "( ( b e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( b +o %s ) = ( b +o %s ) <-> %s = %s ) )" % (KSR, DF, KSR, DF, KSR, DF))],
                                 "( ( b +o %s ) = ( b +o %s ) <-> %s = %s )" % (KSR, DF, KSR, DF))], "%s = %s" % (KSR, DF))
    cv = Ctx(p, (cB.t, "v e. _om"))
    chv = chB + [cv.H]
    Lv = lambda lab, st: up(p, lab, st, [cB.H, cv.H])
    vO = cv.get("v e. _om")
    AV = Arith(p, cv, {"v": vO, DQ: Lv(dqO, om(DQ)), F: up(p, fO, om(F), chv)})
    QV = "( q0 ` ( %s +o v ) )" % KSQ
    WV = "( w0 ` ( %s +o v ) )" % KSR
    DV = "( %s +o v )" % DQ
    q1 = cv.st("fveq2d", [cv.st("oveq1d", [Lv(canq, "%s = %s" % (KSQ, SDQ))], "( %s +o v ) = ( %s +o v )" % (KSQ, SDQ))], "%s = ( q0 ` ( %s +o v ) )" % (QV, SDQ))
    q2 = cv.st("fveq2d", [AV.eq("( %s +o v )" % SDQ, "suc %s" % DV)], "( q0 ` ( %s +o v ) ) = ( q0 ` suc %s )" % (SDQ, DV))
    q3 = rsp_at(p, cv, "u", DV, "_om", lambda u: "( q0 ` suc %s ) = ( w0 ` ( %s +o %s ) )" % (u, F, u), up(p, sh, SH, chv), AV.mem(DV))
    w1 = cv.st("fveq2d", [cv.st("oveq1d", [Lv(canr, "%s = %s" % (KSR, DF))], "( %s +o v ) = ( %s +o v )" % (KSR, DF))], "%s = ( w0 ` ( %s +o v ) )" % (WV, DF))
    w2 = cv.st("fveq2d", [AV.eq("( %s +o v )" % DF, "( %s +o %s )" % (F, DV))], "( w0 ` ( %s +o v ) ) = ( w0 ` ( %s +o %s ) )" % (DF, F, DV))
    qw = cv.st("eqtr4d", [cv.st("3eqtrd", [q1, q2, q3], "%s = ( w0 ` ( %s +o %s ) )" % (QV, F, DV)), cv.st("eqtrd", [w1, w2], "%s = ( w0 ` ( %s +o %s ) )" % (WV, F, DV))], "%s = %s" % (QV, WV))
    pfe = cB.st("mpteq2dva", [qw], "%s = %s" % (PFq("q0", "b"), PFr("w0", "b")))
    nce, NCE = eq_sub(p, cB, pfe, PFq("q0", "b"), PFr("w0", "b"), NCq("q0", "b", "a", "y"))
    assert NCE == NCr("w0", "b", "a", "y"), NCE[:200]
    eB = cB.st("eqtr4d", [cB.st("eqtrd", [gq, nce], "%s = %s" % (GQ, NCr("w0", "b", "a", "y"))), gr], "%s = %s" % (GQ, GR))
    eG = p.st("pm2.61dan", [eA, eB], "( %s -> %s = %s )" % (c1.H, GQ, GR))
    eL, EL = eq_sub(p, c1, eG, GQ, GR, GVL("q0", "b", "a", "y"))
    assert EL == GRL("w0", "b", "a", "y")
    c1l = p.st("ralrimivvva", [eL], "( %s -> %s )" % (c.H, C1))
    # C2 by induction
    PSI = lambda m: "( %s -> ( %s C_ %s -> %s ) )" % (H, m, NFM, C2b(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI("m"), PSI(v))) for v in ("(/)", "j", "suc j", "k")]
    SEQQ, SEQR = CVSq("q0", "k")[len("( "):-len(" ` k )")], CVSr("w0", "k")[len("( "):-len(" ` k )")]
    assert CVSq("q0", "k") == "( %s ` k )" % SEQQ
    cb = Ctx(p, (KCVSAG_H, "(/) C_ %s" % NFM))
    b0D = cb.get("%s e. %s" % (B0, D2))
    s0q = cb.st("syl", [b0D, p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQQ, SEQQ))], "( %s e. %s -> %s = %s )" % (B0, D2, CVSq("q0", "(/)"), B0))], "%s = %s" % (CVSq("q0", "(/)"), B0))
    s0r = cb.st("syl", [b0D, p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQR, SEQR))], "( %s e. %s -> %s = %s )" % (B0, D2, CVSr("w0", "(/)"), B0))], "%s = %s" % (CVSr("w0", "(/)"), B0))
    base = p.st("ex", [cb.st("eqtr4d", [s0q, s0r], C2b("(/)"))], PSI("(/)"))
    cs = Ctx(p, ((("j e. _om", PSI("j")), KCVSAG_H), "suc j C_ %s" % NFM))
    gs = cs.get
    jo, sj = gs("j e. _om"), gs("suc j C_ %s" % NFM)
    hH = gs(H)
    jn = cs.st("syl", [sj, p.st("ax-mp", [p.st("vex", [], "j e. _V"), p.st("sucssel", [], "( j e. _V -> ( suc j C_ %s -> j e. %s ) )" % (NFM, NFM))], "( suc j C_ %s -> j e. %s )" % (NFM, NFM))], "j e. %s" % NFM)
    jsub = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "j C_ suc j")], "j C_ suc j"), sj], "j C_ %s" % NFM)
    ih = cs.st("mpd", [jsub, cs.st("mpd", [hH, gs(PSI("j"))], "( j C_ %s -> %s )" % (NFM, C2b("j")))], C2b("j"))
    lift = lambda lab, st: cs.st("syl", [hH, lab], st)
    sw0, sq0, ssh = gs("w0 e. %s" % D2), gs("q0 e. %s" % D2), gs(SH)
    snf, sm, sf = gs(om(NF)), gs(om(Mm)), gs(om(F))
    AS = Arith(p, cs, {NF: snf, Mm: sm, F: sf})
    snfm, sns, snl = AS.mem(NFM), AS.mem(NS), AS.mem(NLr)
    kct = kasm.apply(p, c, "kctvalwp", KCTVAL_H, KCTVAL_C, {})
    kcn = kasm.apply(p, c, "kcnvvalwp", KCNVVAL_H, KCNVVAL_C, {})
    kcs, kns = lift(kct, KCTVAL_C), lift(kcn, KCNVVAL_C)
    c1s = lift(c1l, C1)
    FFEq = KCTVAL_C[KCTVAL_C.rindex(" /\\ A. i1 e. ") + 4:-2]
    FFEr = KCNVVAL_C[KCNVVAL_C.rindex(" /\\ A. i1 e. ") + 4:-2]
    CSDq = "A. k e. suc %s %s e. %s" % (NS, CVSq("q0", "k"), D2)
    CSDr = "A. k e. suc %s %s e. %s" % (NLr, CVSr("w0", "k"), D2)
    ffq, ffr = cs.st("simp3d", [kcs], FFEq), cs.st("simp3d", [kns], FFEr)
    csq, csr = cs.st("simp2d", [kcs], CSDq), cs.st("simp2d", [kns], CSDr)
    jO = jo
    jNS = cs.st("syl", [jn, p.st("elelsuc", [], "( j e. %s -> j e. %s )" % (NFM, NS))], "j e. %s" % NS)
    jNL = cs.st("sseldd", [cs.st("syl2anc", [snfm, sf, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (NFM, F, NFM, NLr))], "%s C_ %s" % (NFM, NLr)), jn], "j e. %s" % NLr)
    jSS = cs.st("syl", [jNS, p.st("elelsuc", [], "( j e. %s -> j e. suc %s )" % (NS, NS))], "j e. suc %s" % NS)
    jSL = cs.st("syl", [jNL, p.st("elelsuc", [], "( j e. %s -> j e. suc %s )" % (NLr, NLr))], "j e. suc %s" % NLr)
    cqD = rsp_at(p, cs, "k", "j", "suc %s" % NS, lambda k: "%s e. %s" % (CVSq("q0", k), D2), csq, jSS)
    crD = rsp_at(p, cs, "k", "j", "suc %s" % NLr, lambda k: "%s e. %s" % (CVSr("w0", k), D2), csr, jSL)
    XQ = "( q0 ` ( KSb ` <. %s , suc j >. ) )" % NS
    XR = "( w0 ` ( KSb ` <. %s , suc j >. ) )" % NLr
    xqL = cs.st("syl", [sq0, p.st("kfvlw", [], "( q0 e. %s -> %s e. LW )" % (D2, XQ))], "%s e. LW" % XQ)
    xrL = cs.st("syl", [sw0, p.st("kfvlw", [], "( w0 e. %s -> %s e. LW )" % (D2, XR))], "%s e. LW" % XR)

    def ff3(lab, FFE_, N, b, bl, a_, al, y, yl, FF, GVLf):
        FV = lambda b_, a2, y2: "( ( %s ` %s ) ` <. %s , %s >. )" % (FF, b_, a2, y2)
        B = lambda b_, a2, y2: "%s = %s" % (FV(b_, a2, y2), GVLf(b_, a2, y2))
        f_1 = rsp_at(p, cs, "i1", b, N, lambda i: "A. j1 e. %s A. u1 e. LW %s" % (D2, B(i, "j1", "u1")), lab, bl)
        f_2 = rsp_at(p, cs, "j1", a_, D2, lambda j_: "A. u1 e. LW %s" % B(b, j_, "u1"), f_1, al)
        return rsp_at(p, cs, "u1", y, "LW", lambda u: B(b, a_, u), f_2, yl)
    fq = ff3(ffq, FFEq, NS, "j", jNS, CVSq("q0", "j"), cqD, XQ, xqL, FFq("q0"), lambda b, a_, y: GVL("q0", b, a_, y))
    fr = ff3(ffr, FFEr, NLr, "j", jNL, CVSr("w0", "j"), crD, XR, xrL, FRq("w0"), lambda b, a_, y: GRL("w0", b, a_, y))

    def seqstep(SEQ, CVSf, FF, q, N, X, fl):
        """CVSf ( suc j ) = ( CVSf ( j ) KCons ( ( FF ` j ) ` <. CVSf ( j ) , X >. ) )"""
        STEP = SEQ[len("seqom ( "):SEQ.rindex(" , ")]
        XZ = lambda b: "( %s ` ( KSb ` <. %s , suc %s >. ) )" % (q, N, b)
        assert STEP == "( t0 e. _om , e0 e. _V |-> ( e0 KCons ( ( %s ` t0 ) ` <. e0 , %s >. ) ) )" % (FF, XZ("t0")), STEP[:300]
        STEP2 = "( d' e. _om , e' e. _V |-> ( e' KCons ( ( %s ` d' ) ` <. e' , %s >. ) ) )" % (FF, XZ("d'"))
        STj = "( %s KCons ( ( %s ` j ) ` <. %s , %s >. ) )" % (CVSf("j"), FF, CVSf("j"), X)
        ss = cs.st("syl", [jO, p.st("seqomsuc", [p.st("eqid", [], "%s = %s" % (SEQ, SEQ))], "( j e. _om -> %s = ( j %s %s ) )" % (CVSf("suc j"), STEP, CVSf("j")))], "%s = ( j %s %s )" % (CVSf("suc j"), STEP, CVSf("j")))
        cbs = p.st("cbvmpov", [p.st("!cong", [], "( t0 = d' -> ( e0 KCons ( ( %s ` t0 ) ` <. e0 , %s >. ) ) = ( e0 KCons ( ( %s ` d' ) ` <. e0 , %s >. ) ) )" % (FF, XZ("t0"), FF, XZ("d'"))),
                               p.st("!cong", [], "( e0 = e' -> ( e0 KCons ( ( %s ` d' ) ` <. e0 , %s >. ) ) = ( e' KCons ( ( %s ` d' ) ` <. e' , %s >. ) ) )" % (FF, XZ("d'"), FF, XZ("d'")))], "%s = %s" % (STEP, STEP2))
        R1 = "( e' KCons ( ( %s ` j ) ` <. e' , %s >. ) )" % (FF, X)
        ov0 = p.st("ovmpog", [p.st("!cong", [], "( d' = j -> ( e' KCons ( ( %s ` d' ) ` <. e' , %s >. ) ) = %s )" % (FF, XZ("d'"), R1)),
                              p.st("!cong", [], "( e' = %s -> %s = %s )" % (CVSf("j"), R1, STj)), p.st("eqid", [], "%s = %s" % (STEP2, STEP2))],
                   "( ( j e. _om /\\ %s e. _V /\\ %s e. _V ) -> ( j %s %s ) = %s )" % (CVSf("j"), STj, STEP2, CVSf("j"), STj))
        ov1 = cs.st("syl3anc", [jO, cs.st("a1i", [p.st("fvex", [], "%s e. _V" % CVSf("j"))], "%s e. _V" % CVSf("j")), cs.st("a1i", [p.st("ovex", [], "%s e. _V" % STj)], "%s e. _V" % STj), ov0],
                    "( j %s %s ) = %s" % (STEP2, CVSf("j"), STj))
        ov2 = cs.st("eqtrd", [cs.st("a1i", [p.st("oveqi", [cbs], "( j %s %s ) = ( j %s %s )" % (STEP, CVSf("j"), STEP2, CVSf("j")))], "( j %s %s ) = ( j %s %s )" % (STEP, CVSf("j"), STEP2, CVSf("j"))), ov1],
                    "( j %s %s ) = %s" % (STEP, CVSf("j"), STj))
        return cs.st("eqtrd", [ss, ov2], "%s = %s" % (CVSf("suc j"), STj)), STj
    sq_, STQ = seqstep(SEQQ, lambda k: CVSq("q0", k), FFq("q0"), "q0", NS, XQ, fq)
    sr_, STR = seqstep(SEQR, lambda k: CVSr("w0", k), FRq("w0"), "w0", NLr, XR, fr)
    # the entries read are the same
    DJ = "( KSb ` <. %s , suc j >. )" % NFM
    KQ, KR = "( KSb ` <. %s , suc j >. )" % NS, "( KSb ` <. %s , suc j >. )" % NLr

    def inv(N, Nl, jl, K):
        r = cs.st("syl2anc", [Nl, jl, p.st("ksbreg", [], "( ( %s e. _om /\\ j e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = j ) )" % (N, N, K, N, N, K))],
                  "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = j )" % (K, N, N, K))
        kO = cs.st("syl2anc", [cs.st("simpld", [r], "%s e. %s" % (K, N)), Nl, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (K, N, N, K))], om(K))
        e = cs.st("syl2anc", [Nl, jl, p.st("ksbinvg", [], "( ( %s e. _om /\\ j e. %s ) -> ( suc j +o %s ) = %s )" % (N, N, K, N))], "( suc j +o %s ) = %s" % (K, N))
        return kO, e
    djO, dje = inv(NFM, snfm, jn, DJ)
    kqO, kqe = inv(NS, sns, jNS, KQ)
    krO, kre = inv(NLr, snl, jNL, KR)
    AJ = Arith(p, cs, {"j": jO, DJ: djO, NF: snf, Mm: sm, F: sf})
    sj1 = AJ.eq("( suc j +o suc %s )" % DJ, "suc ( suc j +o %s )" % DJ)
    sj2 = cs.st("eqtrd", [sj1, cs.st("suceqd", [dje], "suc ( suc j +o %s ) = %s" % (DJ, NS))], "( suc j +o suc %s ) = %s" % (DJ, NS))
    sjO = AJ.mem("suc j")
    can1 = cs.st("mpbid", [cs.st("eqtr4d", [kqe, sj2], "( suc j +o %s ) = ( suc j +o suc %s )" % (KQ, DJ)),
                           cs.st("syl3anc", [sjO, kqO, AJ.mem("suc %s" % DJ), p.st("nnacan", [], "( ( suc j e. _om /\\ %s e. _om /\\ suc %s e. _om ) -> ( ( suc j +o %s ) = ( suc j +o suc %s ) <-> %s = suc %s ) )" % (KQ, DJ, KQ, DJ, KQ, DJ))],
                                 "( ( suc j +o %s ) = ( suc j +o suc %s ) <-> %s = suc %s )" % (KQ, DJ, KQ, DJ))], "%s = suc %s" % (KQ, DJ))
    DF = "( %s +o %s )" % (DJ, F)
    rj1 = AJ.eq("( suc j +o %s )" % DF, "( ( suc j +o %s ) +o %s )" % (DJ, F))
    rj2 = cs.st("eqtrd", [rj1, cs.st("oveq1d", [dje], "( ( suc j +o %s ) +o %s ) = %s" % (DJ, F, NLr))], "( suc j +o %s ) = %s" % (DF, NLr))
    can2 = cs.st("mpbid", [cs.st("eqtr4d", [kre, rj2], "( suc j +o %s ) = ( suc j +o %s )" % (KR, DF)),
                           cs.st("syl3anc", [sjO, krO, AJ.mem(DF), p.st("nnacan", [], "( ( suc j e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( suc j +o %s ) = ( suc j +o %s ) <-> %s = %s ) )" % (KR, DF, KR, DF, KR, DF))],
                                 "( ( suc j +o %s ) = ( suc j +o %s ) <-> %s = %s )" % (KR, DF, KR, DF))], "%s = %s" % (KR, DF))
    x1 = cs.st("fveq2d", [can1], "%s = ( q0 ` suc %s )" % (XQ, DJ))
    x2 = rsp_at(p, cs, "u", DJ, "_om", lambda u: "( q0 ` suc %s ) = ( w0 ` ( %s +o %s ) )" % (u, F, u), ssh, djO)
    x3 = cs.st("eqtrd", [cs.st("fveq2d", [can2], "%s = ( w0 ` %s )" % (XR, DF)), cs.st("fveq2d", [AJ.eq(DF, "( %s +o %s )" % (F, DJ))], "( w0 ` %s ) = ( w0 ` ( %s +o %s ) )" % (DF, F, DJ))],
               "%s = ( w0 ` ( %s +o %s ) )" % (XR, F, DJ))
    xe = cs.st("eqtr4d", [cs.st("eqtrd", [x1, x2], "%s = ( w0 ` ( %s +o %s ) )" % (XQ, F, DJ)), x3], "%s = %s" % (XQ, XR))
    # the step
    GQj = GVL("q0", "j", CVSq("q0", "j"), XQ)
    g1, G1_ = eq_sub(p, cs, ih, CVSq("q0", "j"), CVSr("w0", "j"), GQj)
    g2, G2_ = eq_sub(p, cs, xe, XQ, XR, G1_)
    assert G2_ == GVL("q0", "j", CVSr("w0", "j"), XR)
    c1j = rsp_at(p, cs, "b", "j", NFM, lambda b: "A. a e. %s A. y e. LW %s" % (D2, C1b(b, "a", "y")), c1s, jn)
    c1a = rsp_at(p, cs, "a", CVSr("w0", "j"), D2, lambda a_: "A. y e. LW %s" % C1b("j", a_, "y"), c1j, crD)
    c1y = rsp_at(p, cs, "y", XR, "LW", lambda y: C1b("j", CVSr("w0", "j"), y), c1a, xrL)
    GRj = GRL("w0", "j", CVSr("w0", "j"), XR)
    ge = cs.st("3eqtrd", [g1, g2, c1y], "%s = %s" % (GQj, GRj))
    FQj = "( ( %s ` j ) ` <. %s , %s >. )" % (FFq("q0"), CVSq("q0", "j"), XQ)
    FRj = "( ( %s ` j ) ` <. %s , %s >. )" % (FRq("w0"), CVSr("w0", "j"), XR)
    fe = cs.st("eqtr4d", [cs.st("eqtrd", [fq, ge], "%s = %s" % (FQj, GRj)), fr], "%s = %s" % (FQj, FRj))
    ke = cs.st("oveq12d", [ih, fe], "%s = %s" % (STQ, STR))
    stp = cs.st("eqtr4d", [cs.st("eqtrd", [sq_, ke], "%s = %s" % (CVSq("q0", "suc j"), STR)), sr_], C2b("suc j"))
    s1 = p.st("ex", [stp], "( %s -> ( suc j C_ %s -> %s ) )" % (tstr((("j e. _om", PSI("j")), KCVSAG_H)), NFM, C2b("suc j")))
    s2 = p.st("ex", [s1], "( ( j e. _om /\\ %s ) -> %s )" % (PSI("j"), PSI("suc j")))
    s3 = p.st("ex", [s2], "( j e. _om -> ( %s -> %s ) )" % (PSI("j"), PSI("suc j")))
    fin = p.st("finds", f + [base, s3], "( k e. _om -> %s )" % PSI("k"))
    cf = Ctx(p, (KCVSAG_H, "k e. suc %s" % NFM))
    gf = cf.get
    Af = Arith(p, cf, {NF: gf(om(NF)), Mm: gf(om(Mm))})
    nfmf = Af.mem(NFM)
    ko = cf.st("syl2anc", [gf("k e. suc %s" % NFM), cf.st("syl", [nfmf, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (NFM, NFM))], "suc %s e. _om" % NFM),
                           p.st("elnn", [], "( ( k e. suc %s /\\ suc %s e. _om ) -> k e. _om )" % (NFM, NFM))], "k e. _om")
    kon = cf.st("syl", [ko, p.st("nnon", [], "( k e. _om -> k e. On )")], "k e. On")
    non = cf.st("syl", [nfmf, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (NFM, NFM))], "%s e. On" % NFM)
    kN = cf.st("mpbird", [gf("k e. suc %s" % NFM), cf.st("syl2anc", [kon, non, p.st("onsssuc", [], "( ( k e. On /\\ %s e. On ) -> ( k C_ %s <-> k e. suc %s ) )" % (NFM, NFM, NFM))],
                                                         "( k C_ %s <-> k e. suc %s )" % (NFM, NFM))], "k C_ %s" % NFM)
    cl = cf.st("mpd", [kN, cf.st("mpd", [gf(H), cf.st("syl", [ko, fin], PSI("k"))], "( k C_ %s -> %s )" % (NFM, C2b("k")))], C2b("k"))
    c2l = p.st("ralrimiva", [cl], "( %s -> %s )" % (H, C2))
    c.st("jca", [c1l, c2l], KCVSAG_C)
    p.done()


if __name__ == "__main__":
    gen_kcvsagw()
    open("k106i.msrc", "w").write("\n".join(kh.L) + "\n")
