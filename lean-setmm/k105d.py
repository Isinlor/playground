#!/usr/bin/env python3
"""v3 (k105, fourth part): krcvn2wp, k95c's ` krcvn2w ` with parameters:
the conversion of a minor premise from facts about its binder types, its
codomain and the constructor's values, when the bases ` A ` and ` B ` hold
the parameters' valuation ` Z ` past the motives ( ` SHZ ` ).  The
recursive fields' domains are their targets' values applied to ` Z ` at
valuations whose shift by the binder is ` A ` ( ` IHR ` ); the codomain
applies the owner's motive to the constructor applied to ` Z ` and the
fields ( ` CD ` , at valuations holding ` Z ` past the motives); the
constructor fact ` HC ` at bases holding ` Z ` .  Writes k105d.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, up, trep
from k13c import rsp_at, ral_intro
from k16a import BD
from k63a import D1, D2, D3
from k41h import NF, MOFF, Pp
from k105b import MCV, AX, AXA, KRCVMB_H, KRCVMB_C
import k105c
from k105c import KIa, XTa, DMk, CJ, KPSo, B1, C1, G2, KRCVN_C, KRCVNX_C
del kh.L[:]

KTW = k92b.KTW
JN = "( J +o %s )" % NF
IJ = {"I": JN}
A1, A2, B2 = tinst(k105c.A1, IJ), tinst(k105c.A2, IJ), tinst(k105c.B2, IJ)
KRCVN_H, KRCVNX_H = tinst(k105c.KRCVN_H, IJ), tinst(k105c.KRCVNX_H, IJ)
SHA = lambda a, c_: tinst(k105c.SHI(a, c_), IJ)

PQ = "A. c e. ( H \\ F ) ( ( Q ` c ) e. %s /\\ ( P ` c ) = ( J +o %s ) )" % (NF, MOFF("( Q ` c )"))
IHR = ("A. c e. ( H \\ F ) ( ( ( W ` c ) e. X -> ( -. ( Q ` c ) e. N /\\ A. a e. %s ( %s -> %s = %s ) ) ) /\\ ( -. ( W ` c ) e. X -> ( Q ` c ) e. N ) )"
       % (D2, SHA("a", "( W ` c )"), KIa(DMk("( W ` c )"), "a", "U"), AXA("U", "( Q ` c )")))
JM = "( J +o %s )" % MOFF("O")
POS = "( H +o %s )" % JM
SHn = lambda a: "( w e. _om |-> ( %s ` ( ( KSb ` <. H , F >. ) +o w ) ) )" % a
CTZ = lambda Xm: "( KAw ` <. ( ( %s ` C ) ` S ) , <. %s , Z >. >. )" % (Xm, Pp)
KAWf = lambda Xm, a: "( KAw ` <. %s , <. F , %s >. >. )" % (CTZ(Xm), SHn(a))
SHZ = lambda r: "A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w )" % (r, JN)
SHZH = lambda r: "A. w e. _om ( %s ` ( ( H +o %s ) +o w ) ) = ( Z ` w )" % (r, JN)
CDf = lambda Xm: "%s = ( ( a ` %s ) \" { %s } )" % (KIa(BD("E", "H"), "a", Xm), POS, KAWf(Xm, "a"))
CD = "A. a e. %s ( %s -> ( %s /\\ %s ) )" % (D2, SHZH("a"), CDf("U"), CDf("V"))
TU = lambda e: KAWf("U", e)
CJb = lambda b: trep(CJ, "B", b)
TV = lambda e, b="B": KAWf("V", "( %s ` %s )" % (CJb(b), e))
HCe = lambda e, b: "( %s e. %s /\\ ( -. O e. N -> %s = %s ) /\\ ( O e. N -> %s = %s ) )" % (TU(e), AX("U", "O"), KTW(TU(e)), TV(e, b), TU(e), TV(e, b))
HC = "A. b e. %s A. a e. %s ( %s -> A. e e. %s %s )" % (D2, D2, SHZ("a"), XTa("a", "U"), HCe("e", "b"))
BRt = lambda t: "( A ` ( J +o %s ) ) = %s" % (MOFF(t), MCV(t, "( B ` ( J +o %s ) )" % MOFF(t)))
BR = "A. t e. %s %s" % (NF, BRt("t"))
KRCVN2_H = ((("s e. %s" % D1, "U e. %s" % D3, "V e. %s" % D3), ("A e. %s" % D2, "B e. %s" % D2, "Y e. %s" % KIa("E", "B", "V"))), G2,
            ((A1, A2, B1), (PQ, IHR, BR), ((CD, HC), ("O e. %s" % NF, "J e. _om", "%s e. _om" % NF), (SHZ("A"), SHZ("B")))))
B2pre = "A. c e. ( H \\ F ) "
assert B2.startswith(B2pre)
B2b = lambda c_: trep(B2[len(B2pre):], "c", c_)
C1pre = "A. d' e. %s " % XTa("A", "U")
assert C1.startswith(C1pre)
C1b = lambda d: trep(C1[len(C1pre):], "d'", d)


def gen_krcvn2wp():
    p = P("krcvn2wp", "The conversion of a minor premise ( krcvn ) from facts about its binder types, its codomain and the constructor's values that do not depend on the bases, when the base of the auxiliary side holds the converted motives.")
    c = Ctx(p, KRCVN2_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    kpo = g(KPSo)
    kpE = c.st("sylib", [kpo, p.st("cbvralvw", [p.st("!cong", [], "( o = k -> ( ( 1st ` ( ( KBd ` E ) ` o ) ) = 5o <-> ( 1st ` ( ( KBd ` E ) ` k ) ) = 5o ) )")], "( %s <-> %s )" % (KPSo, KPS("E", "H")))], KPS("E", "H"))

    def beta(cc, Cv, Yv, Av, nlab, alab):
        """( cc.H -> ( MCV ( Cv , Yv ) " { Av } ) = ( Yv " { KTO ( Av ) } ) )"""
        m = {"C": Cv, "Y": Yv, "A": Av}
        Hb, Cb = tinst(KRCVMB_H, m), tinst(KRCVMB_C, m)
        return cc.st("syl2anc", [nlab, alab, p.st("krcvmbwp", [], "( %s -> %s )" % (tstr(Hb), Cb))], Cb)

    # B2
    def pB2(cf):
        fH = cf.get("f e. ( H \\ F )")
        QF, PF_ = "( Q ` f )", "( P ` f )"
        MP = "( J +o %s )" % MOFF(QF)
        pq = rsp_at(p, cf, "c", "f", "( H \\ F )", lambda c_: "( ( Q ` %s ) e. %s /\\ ( P ` %s ) = ( J +o %s ) )" % (c_, NF, c_, MOFF("( Q ` %s )" % c_)), cf.get(PQ), fH)
        IHRb = lambda c_: trep(IHR[len("A. c e. ( H \\ F ) "):], "c", c_)
        ihr = rsp_at(p, cf, "c", "f", "( H \\ F )", IHRb, cf.get(IHR), fH)
        qN = cf.st("simpld", [pq], "%s e. %s" % (QF, NF))
        pe = cf.st("simprd", [pq], "%s = %s" % (PF_, MP))
        br = rsp_at(p, cf, "t", QF, NF, BRt, cf.get(BR), qN)
        aP = cf.st("fveq2d", [pe], "( A ` %s ) = ( A ` %s )" % (PF_, MP))
        bP = cf.st("fveq2d", [pe], "( B ` %s ) = ( B ` %s )" % (PF_, MP))
        BM = "( B ` %s )" % MP
        # an auxiliary field
        c1 = Ctx(p, (cf.t, "( W ` f ) e. X"))
        L1 = lambda lab, st: up(p, lab, st, [cf.H, c1.H])
        DVa = lambda a: "( %s -> %s = %s )" % (SHA(a, "( W ` f )"), KIa(DMk("( W ` f )"), a, "U"), AXA("U", QF))
        IH1 = "( -. %s e. N /\\ A. a e. %s %s )" % (QF, D2, DVa("a"))
        i1 = c1.st("mpd", [c1.get("( W ` f ) e. X"), c1.st("simpld", [L1(ihr, IHRb("f"))], "( ( W ` f ) e. X -> %s )" % IH1)], IH1)
        nQ = c1.st("simpld", [i1], "-. %s e. N" % QF)
        dv = c1.st("simprd", [i1], "A. a e. %s %s" % (D2, DVa("a")))
        XB = lambda x: "( ( A ` %s ) \" { %s } ) = ( ( B ` %s ) \" { %s } )" % (PF_, x, PF_, KTW(x))
        DOMx = lambda a: "( %s i^i LW )" % KIa(DMk("( W ` f )"), a, "U")

        def pa(ca):
            cs = Ctx(p, (ca.t, SHA("h", "( W ` f )")))

            def px(cq):
                ch = [cf.H, c1.H, ca.H, cs.H, cq.H]
                L = lambda lab, st: up(p, lab, st, ch)
                d0 = rsp_at(p, cq, "a", "h", D2, DVa, L(dv, "A. a e. %s %s" % (D2, DVa("a"))), cq.get("h e. %s" % D2))
                d1 = cq.st("mpd", [cq.get(SHA("h", "( W ` f )")), d0], "%s = %s" % (KIa(DMk("( W ` f )"), "h", "U"), AXA("U", QF)))
                qA = cq.st("eleqtrd", [cq.get("q e. %s" % DOMx("h")), cq.st("ineq1d", [d1], "%s = %s" % (DOMx("h"), AX("U", QF)))], "q e. %s" % AX("U", QF))
                bt = beta(cq, QF, BM, "q", L(nQ, "-. %s e. N" % QF), qA)
                e1 = cq.st("eqtrd", [cq.st("imaeq1d", [L(cf.st("eqtrd", [aP, br], "( A ` %s ) = %s" % (PF_, MCV(QF, BM))), "( A ` %s ) = %s" % (PF_, MCV(QF, BM)))],
                                                 "( ( A ` %s ) \" { q } ) = ( %s \" { q } )" % (PF_, MCV(QF, BM))), bt], "( ( A ` %s ) \" { q } ) = ( %s \" { %s } )" % (PF_, BM, KTW("q")))
                return cq.st("eqtr4d", [e1, cq.st("imaeq1d", [L(bP, "( B ` %s ) = %s" % (PF_, BM))], "( ( B ` %s ) \" { %s } ) = ( %s \" { %s } )" % (PF_, KTW("q"), BM, KTW("q")))], XB("q"))
            ax = ral_intro(p, cs, "x", "q", DOMx("h"), XB, px)
            return p.st("ex", [ax], "( %s -> ( %s -> A. x e. %s %s ) )" % (ca.H, SHA("h", "( W ` f )"), DOMx("h"), XB("x")))
        AXa = lambda a: "( %s -> A. x e. %s %s )" % (SHA(a, "( W ` f )"), DOMx(a), XB("x"))
        al = ral_intro(p, c1, "a", "h", D2, AXa, pa)
        im1 = p.st("ex", [al], "( %s -> ( ( W ` f ) e. X -> A. a e. %s %s ) )" % (cf.H, D2, AXa("a")))
        # a field outside X
        c2 = Ctx(p, (cf.t, "-. ( W ` f ) e. X"))
        L2 = lambda lab, st: up(p, lab, st, [cf.H, c2.H])
        qN2 = c2.st("mpd", [c2.get("-. ( W ` f ) e. X"), c2.st("simprd", [L2(ihr, IHRb("f"))], "( -. ( W ` f ) e. X -> %s e. N )" % QF)], "%s e. N" % QF)
        mc = c2.st("iftrued", [qN2], "%s = %s" % (MCV(QF, BM), BM))
        e2 = c2.st("eqtr4d", [c2.st("3eqtrd", [L2(aP, "( A ` %s ) = ( A ` %s )" % (PF_, MP)), L2(br, BRt(QF)), mc], "( A ` %s ) = %s" % (PF_, BM)), L2(bP, "( B ` %s ) = %s" % (PF_, BM))],
                     "( A ` %s ) = ( B ` %s )" % (PF_, PF_))
        im2 = p.st("ex", [e2], "( %s -> ( -. ( W ` f ) e. X -> ( A ` %s ) = ( B ` %s ) ) )" % (cf.H, PF_, PF_))
        return cf.st("jca", [im1, im2], B2b("f"))
    b2 = ral_intro(p, c, "c", "f", "( H \\ F )", B2b, pB2)

    # C1
    def xtd2(cc, ch, q, ql, r, rl, Xm, Xl):
        """( cc.H -> ( q e. D2 /\\ A. w e. _om ( q ` ( H +o w ) ) = ( r ` w ) ) ) from q e. XT ( r , Xm )"""
        L = lambda lab, st: up(p, lab, st, ch)
        XQ = lambda e, r_: "A. q e. ( ( KXt ` %s ) ` <. H , <. s , <. %s , %s >. >. >. ) ( q e. %s /\\ A. w e. _om ( q ` ( H +o w ) ) = ( %s ` w ) )" % (e, r_, Xm, D2, r_)
        XR = lambda e: "A. r e. %s ( %s -> %s )" % (D2, KPS(e, "H"), XQ(e, "r"))
        k1 = cc.st("mpd", [cc.st("jca", [L(g("s e. %s" % D1), "s e. %s" % D1), Xl], "( s e. %s /\\ %s e. %s )" % (D1, Xm, D3)),
                           cc.st("syl", [L(g("H e. _om"), "H e. _om"), p.st("kxtsh", [], "( H e. _om -> ( ( s e. %s /\\ %s e. %s ) -> A. e e. KEx %s ) )" % (D1, Xm, D3, XR("e")))],
                                 "( ( s e. %s /\\ %s e. %s ) -> A. e e. KEx %s )" % (D1, Xm, D3, XR("e")))], "A. e e. KEx %s" % XR("e"))
        k2 = rsp_at(p, cc, "e", "E", "KEx", XR, k1, L(g("E e. KEx"), "E e. KEx"))
        k3 = rsp_at(p, cc, "r", r, D2, lambda r_: "( %s -> %s )" % (KPS("E", "H"), XQ("E", r_)), k2, rl)
        k4 = cc.st("mpd", [L(kpE, KPS("E", "H")), k3], XQ("E", r))
        return rsp_at(p, cc, "q", q, "( ( KXt ` E ) ` <. H , <. s , <. %s , %s >. >. >. )" % (r, Xm), lambda q_: "( %s e. %s /\\ A. w e. _om ( %s ` ( H +o w ) ) = ( %s ` w ) )" % (q_, D2, q_, r), k4, ql)
    jn0 = c.st("syl2anc", [g("J e. _om"), g("%s e. _om" % NF), p.st("nnacl", [], "( ( J e. _om /\\ %s e. _om ) -> %s e. _om )" % (NF, JN))], "%s e. _om" % JN)
    xall = kasm.apply(p, c, "krcvnxwp", KRCVNX_H, KRCVNX_C, {B2: b2, "%s e. _om" % JN: jn0})
    CJd = "( %s ` d' )" % CJ

    def shzh(cc, ch, q, qsh, r, rsh, hO, jnO):
        """( cc.H -> SHZH ( q ) ) from q's shift by H being r and r's shift by J +o NF being Z"""
        assert "v" not in cc.H.split()

        def pv(cv):
            L = lambda lab, st: up(p, lab, st, [cc.H, cv.H])
            vO = cv.get("v e. _om")
            hl, jl = L(hO, "H e. _om"), L(jnO, "%s e. _om" % JN)
            JV = "( %s +o v )" % JN
            jvO = cv.st("syl2anc", [jl, vO, p.st("nnacl", [], "( ( %s e. _om /\\ v e. _om ) -> %s e. _om )" % (JN, JV))], "%s e. _om" % JV)
            a1 = cv.st("syl3anc", [hl, jl, vO, p.st("nnaass", [], "( ( H e. _om /\\ %s e. _om /\\ v e. _om ) -> ( ( H +o %s ) +o v ) = ( H +o %s ) )" % (JN, JN, JV))], "( ( H +o %s ) +o v ) = ( H +o %s )" % (JN, JV))
            e1 = cv.st("fveq2d", [a1], "( %s ` ( ( H +o %s ) +o v ) ) = ( %s ` ( H +o %s ) )" % (q, JN, q, JV))
            e2 = rsp_at(p, cv, "w", JV, "_om", lambda w: "( %s ` ( H +o %s ) ) = ( %s ` %s )" % (q, w, r, w), L(qsh, "A. w e. _om ( %s ` ( H +o w ) ) = ( %s ` w )" % (q, r)), jvO)
            e3 = rsp_at(p, cv, "w", "v", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( Z ` %s )" % (r, JN, w, w), L(rsh, SHZ(r)), vO)
            return cv.st("3eqtrd", [e1, e2, e3], "( %s ` ( ( H +o %s ) +o v ) ) = ( Z ` v )" % (q, JN))
        return ral_intro(p, cc, "w", "v", "_om", lambda w: "( %s ` ( ( H +o %s ) +o %s ) ) = ( Z ` %s )" % (q, JN, w, w), pv)

    def pC1(cd):
        ch = [c.H, cd.H]
        L = lambda lab, st: up(p, lab, st, ch)
        dX = cd.get("d' e. %s" % XTa("A", "U"))
        cjX = rsp_at(p, cd, "w0", "d'", XTa("A", "U"), lambda w: "( %s ` %s ) e. %s" % (CJ, w, XTa("B", "V")), L(xall, KRCVNX_C), dX)
        dS = xtd2(cd, ch, "d'", dX, "A", cd.get("A e. %s" % D2), "U", cd.get("U e. %s" % D3))
        cS = xtd2(cd, ch, CJd, cjX, "B", cd.get("B e. %s" % D2), "V", cd.get("V e. %s" % D3))
        dD = cd.st("simpld", [dS], "d' e. %s" % D2)
        cD = cd.st("simpld", [cS], "%s e. %s" % (CJd, D2))
        oN = cd.get("O e. %s" % NF)
        nfO = cd.get("%s e. _om" % NF)
        ks = cd.st("syl2anc", [nfO, oN, p.st("ksbreg", [], "( ( %s e. _om /\\ O e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = O ) )" % (NF, NF, MOFF("O"), NF, NF, MOFF("O")))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = O )" % (MOFF("O"), NF, NF, MOFF("O")))
        moO = cd.st("syl2anc", [cd.st("simpld", [ks], "%s e. %s" % (MOFF("O"), NF)), nfO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (MOFF("O"), NF, NF, MOFF("O")))], "%s e. _om" % MOFF("O"))
        jmO = cd.st("syl2anc", [cd.get("J e. _om"), moO, p.st("nnacl", [], "( ( J e. _om /\\ %s e. _om ) -> %s e. _om )" % (MOFF("O"), JM))], "%s e. _om" % JM)
        p1 = rsp_at(p, cd, "w", JM, "_om", lambda w: "( d' ` ( H +o %s ) ) = ( A ` %s )" % (w, w), cd.st("simprd", [dS], "A. w e. _om ( d' ` ( H +o w ) ) = ( A ` w )"), jmO)
        p2 = rsp_at(p, cd, "w", JM, "_om", lambda w: "( %s ` ( H +o %s ) ) = ( B ` %s )" % (CJd, w, w), cd.st("simprd", [cS], "A. w e. _om ( %s ` ( H +o w ) ) = ( B ` w )" % CJd), jmO)
        HCb = lambda b: "A. a e. %s ( %s -> A. e e. %s %s )" % (D2, SHZ("a"), XTa("a", "U"), HCe("e", b))
        HCa = lambda a: "( %s -> A. e e. %s %s )" % (SHZ(a), XTa(a, "U"), HCe("e", "B"))
        hb = rsp_at(p, cd, "b", "B", D2, HCb, cd.get(HC), cd.get("B e. %s" % D2))
        ha = cd.st("mpd", [cd.get(SHZ("A")), rsp_at(p, cd, "a", "A", D2, HCa, hb, cd.get("A e. %s" % D2))], "A. e e. %s %s" % (XTa("A", "U"), HCe("e", "B")))
        hc = rsp_at(p, cd, "e", "d'", XTa("A", "U"), lambda e: HCe(e, "B"), ha, dX)
        CDa = lambda a: "( %s /\\ %s )" % (trep(CDf("U"), "a", a), trep(CDf("V"), "a", a))
        CDi = lambda a: "( %s -> %s )" % (SHZH(a), CDa(a))
        jnO = cd.st("syl2anc", [cd.get("J e. _om"), nfO, p.st("nnacl", [], "( ( J e. _om /\\ %s e. _om ) -> %s e. _om )" % (NF, JN))], "%s e. _om" % JN)
        hO = cd.get("H e. _om")
        szd = shzh(cd, ch, "d'", cd.st("simprd", [dS], "A. w e. _om ( d' ` ( H +o w ) ) = ( A ` w )"), "A", cd.get(SHZ("A")), hO, jnO)
        szc = shzh(cd, ch, CJd, cd.st("simprd", [cS], "A. w e. _om ( %s ` ( H +o w ) ) = ( B ` w )" % CJd), "B", cd.get(SHZ("B")), hO, jnO)
        cdU = cd.st("simpld", [cd.st("mpd", [szd, rsp_at(p, cd, "a", "d'", D2, CDi, cd.get(CD), dD)], CDa("d'"))], trep(CDf("U"), "a", "d'"))
        cdV = cd.st("simprd", [cd.st("mpd", [szc, rsp_at(p, cd, "a", CJd, D2, CDi, cd.get(CD), cD)], CDa(CJd))], trep(CDf("V"), "a", CJd))
        assert trep(CDf("V"), "a", CJd) == "%s = ( ( %s ` %s ) \" { %s } )" % (KIa(BD("E", "H"), CJd, "V"), CJd, POS, TV("d'"))
        br = rsp_at(p, cd, "t", "O", NF, BRt, cd.get(BR), oN)
        BM = "( B ` %s )" % JM
        u1 = cd.st("eqtrd", [cdU, cd.st("imaeq1d", [cd.st("eqtrd", [p1, br], "( d' ` %s ) = %s" % (POS, MCV("O", BM)))], "( ( d' ` %s ) \" { %s } ) = ( %s \" { %s } )" % (POS, TU("d'"), MCV("O", BM), TU("d'")))],
                   "%s = ( %s \" { %s } )" % (KIa(BD("E", "H"), "d'", "U"), MCV("O", BM), TU("d'")))
        v1 = cd.st("eqtrd", [cdV, cd.st("imaeq1d", [p2], "( ( %s ` %s ) \" { %s } ) = ( %s \" { %s } )" % (CJd, POS, TV("d'"), BM, TV("d'")))], "%s = ( %s \" { %s } )" % (KIa(BD("E", "H"), CJd, "V"), BM, TV("d'")))
        # an original owner
        co1 = Ctx(p, (cd.t, "O e. N"))
        Lo1 = lambda lab, st: up(p, lab, st, [cd.H, co1.H])
        oN1 = co1.get("O e. N")
        t1 = co1.st("mpd", [oN1, co1.st("simp3d", [Lo1(hc, HCe("d'", "B"))], "( O e. N -> %s = %s )" % (TU("d'"), TV("d'")))], "%s = %s" % (TU("d'"), TV("d'")))
        m1 = co1.st("iftrued", [oN1], "%s = %s" % (MCV("O", BM), BM))
        r1 = co1.st("eqtr4d", [Lo1(v1, "%s = ( %s \" { %s } )" % (KIa(BD("E", "H"), CJd, "V"), BM, TV("d'"))),
                               co1.st("eqtrd", [Lo1(u1, "%s = ( %s \" { %s } )" % (KIa(BD("E", "H"), "d'", "U"), MCV("O", BM), TU("d'"))), co1.st("imaeq12d", [m1, co1.st("sneqd", [t1], "{ %s } = { %s }" % (TU("d'"), TV("d'")))],
                                                                                                                                                                         "( %s \" { %s } ) = ( %s \" { %s } )" % (MCV("O", BM), TU("d'"), BM, TV("d'")))],
                                       "%s = ( %s \" { %s } )" % (KIa(BD("E", "H"), "d'", "U"), BM, TV("d'")))], C1b("d'"))
        # an auxiliary owner
        co2 = Ctx(p, (cd.t, "-. O e. N"))
        Lo2 = lambda lab, st: up(p, lab, st, [cd.H, co2.H])
        nO = co2.get("-. O e. N")
        tA = co2.st("simp1d", [Lo2(hc, HCe("d'", "B"))], "%s e. %s" % (TU("d'"), AX("U", "O")))
        t2 = co2.st("mpd", [nO, co2.st("simp2d", [Lo2(hc, HCe("d'", "B"))], "( -. O e. N -> %s = %s )" % (KTW(TU("d'")), TV("d'")))], "%s = %s" % (KTW(TU("d'")), TV("d'")))
        bt = beta(co2, "O", BM, TU("d'"), nO, tA)
        r2 = co2.st("eqtr4d", [Lo2(v1, "%s = ( %s \" { %s } )" % (KIa(BD("E", "H"), CJd, "V"), BM, TV("d'"))),
                               co2.st("3eqtrd", [Lo2(u1, "%s = ( %s \" { %s } )" % (KIa(BD("E", "H"), "d'", "U"), MCV("O", BM), TU("d'"))), bt,
                                                 co2.st("imaeq2d", [co2.st("sneqd", [t2], "{ %s } = { %s }" % (KTW(TU("d'")), TV("d'")))], "( %s \" { %s } ) = ( %s \" { %s } )" % (BM, KTW(TU("d'")), BM, TV("d'")))],
                                       "%s = ( %s \" { %s } )" % (KIa(BD("E", "H"), "d'", "U"), BM, TV("d'")))], C1b("d'"))
        return p.st("pm2.61dan", [r1, r2], "( %s -> %s )" % (cd.H, C1b("d'")))
    c1 = ral_intro(p, c, "d'", "d'", XTa("A", "U"), C1b, pC1)
    kasm.apply(p, c, "krcvnwp", KRCVN_H, KRCVN_C, {B2: b2, C1: c1, "%s e. _om" % JN: jn0})
    p.done()


if __name__ == "__main__":
    gen_krcvn2wp()
    open("k105d.msrc", "w").write("\n".join(kh.L) + "\n")
