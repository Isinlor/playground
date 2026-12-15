#!/usr/bin/env python3
"""Step 4d (k84, fourth part): khcii, the second part of the constructor
fact ` HC ` (v1), for a constructor ` J ` of an auxiliary former: at a
valuation ` e ` of its minor premise ` ( W1 ` J ) ` at Step 4c's model,
` KTo ` of the constructor's value applied to the fields is the restored
value at the constructor's name applied to the converted fields
` FVC ( b , e ) ` .  The constructor's value applied to the fields is the
body ` FCx ` at the rebased fields ( ` khci ` ), ` KTo ` of which is the
recorded constructor's pair at ` KTo ` 's conversion ` CVG ` of the fields
( ` kontrees2 ` ), which is the restored value applied to the rebased
conversion ( ` kctv ` ), which agrees with ` FVC ( b , e ) ` below the field
count ( ` kfvc ` , ` kawext ` ).  Writes k84d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, rw, eq_sub
from k13c import ral_intro, rsp_at, AW
from k15b import R0
from k16c import xtsh_l
from k44m import grp
from k57a import leaves_of
from k64a import KTO
from k64b import RB
from k66b import SUBm
import k43g
import k68c
import k83c
import k83e
import k84a
import k84b
import k84c
del kh.L[:]

om = lambda x: "%s e. _om" % x
fJ, CJ, Pp, OJ = k43g.fJ, k43g.CJ, k43g.Pp, k43g.OJ
KHCI1_H, KHCI1_C = tinst(k83e.KHCI_H, {"W": "W1"}), tinst(k83e.KHCI_C, {"W": "W1"})
assert "W" not in tstr(k43g.KVCB_H).split()
XTB = k68c.XTB
MK = SUBm("J")
MKB = lambda e: dict(MK, B=RBF1(e))
_C0 = [k84b.ZHB, "L = %s" % k84b.SDI, "E e. _V"]
_L = []
for _l in (leaves(KHCI1_H) + [l for l in leaves_of(k68c.KONT_H) if l != XTB] + [tinst(l, MK) for l in leaves(k84b.KCTV_H) if l not in _C0] +
           leaves(k84c.KFVC_H) + ["Z = %s" % R0]):
    if _l not in _L:
        _L.append(_l)
KHCII_H = grp(_L)
XTW = k84c.XTW
FV, RBF, FVC = k83e.FV, k83e.RBF, k84c.FVC
RBF1 = lambda e: tsub(RBF(e), {"u": "u1"})
KUS = k83e.KUS
KVS0 = tinst(k84b.KVS, {})
X_ = lambda e: KTO(AW(KUS, fJ, FV(e)))
Y_ = lambda b, e: AW(KVS0, fJ, FVC(b, e))
assert ("( -. %s e. N -> %s = %s )" % (OJ, X_("e"), Y_("b", "e"))) in k84c.HCJ1
HB = lambda b, e: "%s = %s" % (X_(e), Y_(b, e))
KHCII_C = "A. b e. %s A. a e. %s A. e e. %s %s" % (D2, D2, XTW("a"), HB("b", "e"))


def gen_khcii():
    p = P("khcii", "v1: for a constructor of an auxiliary former, ` KTo ` of the constructor's value at a minor premise valuation's fields is the restored value of the constructor applied to the converted fields.")
    c = Ctx(p, KHCII_H)
    g = c.get
    used = set(c.H.split()) | set(KHCII_C.split())
    BV, AV, EV, OV = [[v for v in cands if v not in used][0] for cands in (("q0", "r1", "y0"), ("d1", "f1", "g1"), ("e0", "e1"), ("t0", "m0"))]
    hci = kasm.apply(p, c, "khci", KHCI1_H, KHCI1_C, {})
    kfv = kasm.apply(p, c, "kfvc", k84c.KFVC_H, k84c.KFVC_C, {})
    zr = g("Z = %s" % R0)
    cK, vnp = g("%s e. KEx" % CJ), g("%s = (/)" % Pp)
    fO = k43g.g3_at(p, c, "J", g("J e. %s" % k43g.Mm), g(k43g.G3))[0]
    PF = "( %s +o %s )" % (Pp, fJ)
    pf = c.st("eqtrd", [c.st("oveq1d", [vnp], "%s = ( (/) +o %s )" % (PF, fJ)), c.st("syl", [fO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (fJ, fJ, fJ))], "( (/) +o %s ) = %s" % (fJ, fJ))], "%s = %s" % (PF, fJ))
    BDC = "( ( KBd ` %s ) ` %s )" % (CJ, Pp)
    bd = c.st("eqtrd", [c.st("fveq2d", [vnp], "%s = ( ( KBd ` %s ) ` (/) )" % (BDC, CJ)), c.st("syl", [cK, p.st("kbd0", [], "( %s e. KEx -> ( ( KBd ` %s ) ` (/) ) = %s )" % (CJ, CJ, CJ))], "( ( KBd ` %s ) ` (/) ) = %s" % (CJ, CJ))], "%s = %s" % (BDC, CJ))
    XTBS = "( ( KXt ` %s ) ` <. %s , <. S , <. Z , U >. >. >. )" % (BDC, fJ)
    assert XTB == "B e. %s" % XTBS
    e1 = c.st("fveq2d", [c.st("eqcomd", [bd], "%s = %s" % (CJ, BDC))], "( KXt ` %s ) = ( KXt ` %s )" % (CJ, BDC))
    o1 = c.st("opeq1d", [c.st("eqcomd", [zr], "%s = Z" % R0)], "<. %s , U >. = <. Z , U >." % R0)
    o2 = c.st("opeq2d", [o1], "<. S , <. %s , U >. >. = <. S , <. Z , U >. >." % R0)
    o3 = c.st("opeq12d", [pf, o2], "<. %s , <. S , <. %s , U >. >. >. = <. %s , <. S , <. Z , U >. >. >." % (PF, R0, fJ))
    xeq = c.st("fveq12d", [e1, o3], "%s = %s" % (k43g.XTC, XTBS))
    # the recorded constructor's type: its body after the parameters
    CTY, PE, fOr, BO = [tinst(x, MK) for x in (k84b.CTY, k84b.PE, k84b.fO, k84b.BO)]
    PFr = "( %s +o %s )" % (PE, fOr)
    pO, ffj, cyK, kpc = g(om(PE)), g("%s = %s" % (fOr, fJ)), g("%s e. KEx" % CTY), g(KPS(CTY, PFr))
    foO = c.st("eqeltrd", [ffj, fO], om(fOr))
    pss = c.st("syl2anc", [pO, foO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (PE, fOr, PE, PFr))], "%s C_ %s" % (PE, PFr))
    kpP = c.st("sylc", [pss, kpc, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (PE, PFr, KPS(CTY, PFr), KPS(CTY, PE)))], KPS(CTY, PE))
    boK = c.st("syl3anc", [cyK, pO, kpP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CTY, PE, KPS(CTY, PE), BO))], "%s e. KEx" % BO)
    boP = c.st("syl2anc", [c.st("jca", [cyK, kpc], "( %s e. KEx /\\ %s )" % (CTY, KPS(CTY, PFr))), c.st("jca", [pO, foO], "( %s e. _om /\\ %s e. _om )" % (PE, fOr)),
                           p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (CTY, KPS(CTY, PFr), PE, fOr, KPS(BO, fOr)))], KPS(BO, fOr))
    QQx = tinst(k84b.QQ, MK)
    aK, sS, sZ, sU = g("%s e. KEx" % MK["A"]), g("S e. %s" % D1), g("Z e. %s" % D2), g("U e. %s" % D3)
    DVAx = tinst(k84b.DVA, MK)
    dvl = c.st("syl2anc", [aK, c.st("3jca", [sS, sZ, sU], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)),
                           p.st("kilw", [], "( ( %s e. KEx /\\ ( S e. %s /\\ Z e. %s /\\ U e. %s ) ) -> %s e. LW )" % (MK["A"], D1, D2, D3, DVAx))], "%s e. LW" % DVAx)
    qd = c.st("syl2anc", [sZ, dvl, p.st("kconscl", [], "( ( Z e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, DVAx, QQx, D2))], "%s e. %s" % (QQx, D2))
    LJ = MK["L"]

    def pb(c2):
        def pa(c3):
            def pe(c4):
                ch = [c.H, c2.H, c3.H, c4.H]
                L = lambda lab, st: up(p, lab, st, ch)
                eX = c4.get("%s e. %s" % (EV, XTW(AV)))
                a4 = c4.get("%s e. %s" % (AV, D2))
                h1 = rsp_at(p, c4, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), tinst(k83e.HCIb("e"), {"W": "W1"})), L(hci, KHCI1_C), a4)
                HCB = lambda e: tinst(k83e.HCIb(e), {"W": "W1"})
                h2 = rsp_at(p, c4, "e", EV, XTW(AV), HCB, h1, eX)
                # rename the rebased fields' binder away from the lemmas' bound variables
                RB0, RB_ = RBF(EV), RBF1(EV)
                assert RB0.split().count("u") == 4 and "u1" not in RB0.split()
                IU = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, k83e.FVp(EV), u, R0, u, fJ)
                assert RB0 == "( u e. _om |-> %s )" % IU("u") and RB_ == "( u1 e. _om |-> %s )" % IU("u1")
                rbeq = c4.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( u = u1 -> %s = %s )" % (IU("u"), IU("u1")))], "%s = %s" % (RB0, RB_))], "%s = %s" % (RB0, RB_))
                rbX = c4.st("eqeltrrd", [rbeq, c4.st("simp1d", [h2], "%s e. %s" % (RB0, k43g.XTC))], "%s e. %s" % (RB_, k43g.XTC))
                kaw = c4.st("eqtrd", [c4.st("simp2d", [h2], "%s = ( %s ` %s )" % (AW(KUS, fJ, FV(EV)), k43g.FCx, RB0)),
                                      c4.st("fveq2d", [rbeq], "( %s ` %s ) = ( %s ` %s )" % (k43g.FCx, RB0, k43g.FCx, RB_))], "%s = ( %s ` %s )" % (AW(KUS, fJ, FV(EV)), k43g.FCx, RB_))
                xtb = c4.st("eleqtrd", [rbX, L(xeq, "%s = %s" % (k43g.XTC, XTBS))], "%s e. %s" % (RB_, XTBS))
                mB = {"B": RB_}
                KS2 = tinst(k84a.KONTS2_C, mB)
                kt = kasm.apply(p, c4, "kontrees2", tinst(k68c.KONT_H, mB), KS2, {"%s e. %s" % (RB_, XTBS): xtb})
                FCB = "( %s ` %s )" % (k43g.FCx, RB_)
                KV = tinst(k68c.KONTV, mB)
                KS1 = tinst(k83c.KONTS_C, mB)
                ZH = tinst(k84a.ZHB, mB)
                assert KS2 == "( %s /\\ %s )" % (KS1, ZH)
                ks1 = c4.st("simpld", [kt], KS1)
                zh = c4.st("simprd", [kt], ZH)
                KTB = "( %s = %s /\\ %s = %s )" % (k68c.RF(FCB), OJ, KTO(FCB), KV)
                assert KS1 == "( %s e. %s /\\ %s )" % (FCB, k68c.COt, KTB)
                kto = c4.st("simprd", [c4.st("simprd", [ks1], KTB)], "%s = %s" % (KTO(FCB), KV))
                # kctv at the rebased fields
                mK = MKB(EV)
                HK, CK = tinst(k84b.KCTV_H, mK), tinst(k84b.KCTV_C, mK)
                LQ = tinst("L = %s" % k84b.SDI, mK)
                EV_ = tinst("E e. _V", mK)
                assert tinst(k84b.ZHB, mK) == ZH
                fk = {ZH: zh, LQ: c4.st("a1i", [p.st("eqid", [], "%s = %s" % (LJ, LJ))], LQ), EV_: c4.st("a1i", [p.st("fvex", [], EV_)], EV_)}
                assert LQ == "%s = %s" % (LJ, LJ)
                kc = kasm.apply(p, c4, "kctv", HK, CK, fk)
                RBC = tinst(k84b.RBC, mK)
                CVR = tinst(k84b.CVB, mK)
                assert CK == "%s = %s" % (AW(KVS0, fJ, RBC), KV)
                # the rebased conversion is a valuation
                xs = xtsh_l(p, c4, BO, L(boK, "%s e. KEx" % BO), fOr, L(foO, om(fOr)), L(boP, KPS(BO, fOr)), RBC, zh, R=QQx, Rl=L(qd, "%s e. %s" % (QQx, D2)), s_=LJ, t="U")
                rbD = c4.st("simpld", [xs], "%s e. %s" % (RBC, D2))
                # the converted fields
                b4 = c4.get("%s e. %s" % (BV, D2))
                FVb = lambda b, e: k84c.FVCb(b, e)
                f1 = rsp_at(p, c4, "b", BV, D2, lambda b: "A. a e. %s A. e e. %s %s" % (D2, XTW("a"), FVb(b, "e")), L(kfv, k84c.KFVC_C), b4)
                f2 = rsp_at(p, c4, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), FVb(BV, "e")), f1, a4)
                f3 = rsp_at(p, c4, "e", EV, XTW(AV), lambda e: FVb(BV, e), f2, eX)
                FVc = FVC(BV, EV)
                CVR0 = k84c.CVR(EV)
                cvq, CVQ = eq_sub(p, c4, rbeq, RB0, RB_, CVR0)
                assert CVQ == CVR
                AGc = "A. o e. %s ( %s ` o ) = ( %s ` o )" % (fJ, FVc, CVR0)
                fvD = c4.st("simpld", [f3], "%s e. %s" % (FVc, D2))
                ag0 = c4.st("simprd", [f3], AGc)
                IFR = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, CVR, u, QQx, u, fJ)
                assert RBC == "( u e. _om |-> %s )" % IFR("u")
                CVQ_S = "%s = %s" % (CVR0, CVR)
                AGb = lambda o: "( %s ` %s ) = ( %s ` %s )" % (FVc, o, RBC, o)

                def po(c5):
                    oF = c5.get("%s e. %s" % (OV, fJ))
                    oO = c5.st("syl2anc", [oF, up(p, fO, om(fJ), ch + [c5.H]), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (OV, fJ, fJ, OV))], om(OV))
                    ifx = p.st("ifex", [p.st("fvex", [], "( %s ` %s ) e. _V" % (CVR, OV)), p.st("fvex", [], "( %s ` ( KSb ` <. %s , %s >. ) ) e. _V" % (QQx, OV, fJ))], "%s e. _V" % IFR(OV))
                    r1 = c5.st("syl", [oO, p.st("fvmpt", [p.st("!cong", [], "( u = %s -> %s = %s )" % (OV, IFR("u"), IFR(OV))), p.st("eqid", [], "%s = %s" % (RBC, RBC)), ifx],
                                                        "( %s e. _om -> ( %s ` %s ) = %s )" % (OV, RBC, OV, IFR(OV)))], "( %s ` %s ) = %s" % (RBC, OV, IFR(OV)))
                    r2 = c5.st("iftrued", [oF], "%s = ( %s ` %s )" % (IFR(OV), CVR, OV))
                    a0 = rsp_at(p, c5, "o", OV, fJ, lambda o: "( %s ` %s ) = ( %s ` %s )" % (FVc, o, CVR0, o), up(p, ag0, AGc, [c4.H, c5.H]), oF)
                    a1 = c5.st("eqtrd", [a0, c5.st("fveq1d", [up(p, cvq, CVQ_S, [c4.H, c5.H])], "( %s ` %s ) = ( %s ` %s )" % (CVR0, OV, CVR, OV))], "( %s ` %s ) = ( %s ` %s )" % (FVc, OV, CVR, OV))
                    return c5.st("eqtr4d", [a1, c5.st("eqtrd", [r1, r2], "( %s ` %s ) = ( %s ` %s )" % (RBC, OV, CVR, OV))], AGb(OV))
                ag = ral_intro(p, c4, "o", OV, fJ, AGb, po)
                BA = lambda a: "A. b e. %s ( A. o e. %s ( b ` o ) = ( %s ` o ) -> ( KAw ` <. %s , <. %s , b >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (D2, fJ, RBC, a, fJ, a, fJ, RBC)
                BB = lambda b: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> ( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (fJ, b, RBC, KVS0, fJ, b, KVS0, fJ, RBC)
                KX = "( %s -> ( %s e. %s -> A. a e. _V %s ) )" % (om(fJ), RBC, D2, BA("a"))
                kx = c4.st("sylc", [L(fO, om(fJ)), rbD, p.st("kawext", [], KX)], "A. a e. _V %s" % BA("a"))
                k1 = rsp_at(p, c4, "a", KVS0, "_V", BA, kx, c4.st("a1i", [p.st("fvex", [], "%s e. _V" % KVS0)], "%s e. _V" % KVS0))
                k2 = rsp_at(p, c4, "b", FVc, D2, BB, k1, fvD)
                kw = c4.st("mpd", [ag, k2], "%s = %s" % (AW(KVS0, fJ, FVc), AW(KVS0, fJ, RBC)))
                t1, T1 = eq_sub(p, c4, kaw, AW(KUS, fJ, FV(EV)), FCB, X_(EV))
                assert T1 == KTO(FCB)
                fin = c4.st("eqtr4d", [c4.st("eqtrd", [c4.st("eqtrd", [t1, kto], "%s = %s" % (X_(EV), KV)), c4.st("eqcomd", [kc], "%s = %s" % (KV, AW(KVS0, fJ, RBC)))], "%s = %s" % (X_(EV), AW(KVS0, fJ, RBC))), kw],
                               HB(BV, EV))
                return fin
            return ral_intro(p, c3, "e", EV, XTW(AV), lambda e: HB(BV, e), pe)
        return ral_intro(p, c2, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), HB(BV, "e")), pa)
    ral_intro(p, c, "b", BV, D2, lambda b: "A. a e. %s A. e e. %s %s" % (D2, XTW("a"), HB(b, "e")), pb)
    p.done()



if __name__ == "__main__":
    gen_khcii()
    open("k84d.msrc", "w").write("\n".join(kh.L) + "\n")
