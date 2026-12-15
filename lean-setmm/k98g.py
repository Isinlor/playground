#!/usr/bin/env python3
"""v2 (k98, seventh part): the second part of the constructor fact ` HC `
for a constructor ` J ` of an auxiliary former, through ` KTw ` (k84d's
` khcii ` ).  At a valuation ` e ` of the minor premise ` ( W1 ` J ) ` at
Step 4c's model, ` KTw ` of the constructor's value applied to the fields is
the restored value at the constructor's name applied to the converted
fields ` FVC ( b , e ) ` .  The constructor's value applied to the fields
is the body ` FCx ` at the rebased fields ( ` khci ` ); khciia, for a former
without a Step 4b container: ` KTw ` of it is the recorded constructor's
pair at the converted fields ( ` kontreesa ` ), the restored value applied
to the rebased conversion ( ` kctvw ` ); khciib, for a former with a Step 4b
container: ` KTw ` of it is the tree of ` kontreesb ` , the restored value
applied to the rebased conversion ( ` kctvb ` , ` kctvbt ` ); in both, the
rebased conversion agrees with ` FVC ( b , e ) ` below the field count
( ` kfvcw ` , ` kawext ` ).  Writes k98g.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, KPS, up, eq_sub
from k13c import ral_intro, rsp_at, AW
from k15b import R0
from k16c import xtsh_l
from k44m import grp
from k57a import leaves_of
from k66b import SUBm
from k92l import SUBmB
import k43g
import k83e
import k92b
import k92o
import k93d
import k98b
import k98c
import k98d
import k98e
import k98f
del kh.L[:]

KTW = k92b.KTW
om = lambda x: "%s e. _om" % x
fJ, CJ, Pp, OJ = k43g.fJ, k43g.CJ, k43g.Pp, k43g.OJ
KHCI1_H, KHCI1_C = tinst(k83e.KHCI_H, {"W": "W1"}), tinst(k83e.KHCI_C, {"W": "W1"})
XTBH = k93d.XTB
assert XTBH == k92o.XTB
XTW, FVC = k98f.XTW, k98f.FVC
FV, RBF = k83e.FV, k83e.RBF
RBF1 = lambda e: tsub(RBF(e), {"u": "u1"})
KUS = k83e.KUS
KVS0 = k98c.KVS
MKA, MKB0 = SUBm("J"), SUBmB("J")
X_ = lambda e: KTW(AW(KUS, fJ, FV(e)))
Y_ = lambda b, e: AW(KVS0, fJ, FVC(b, e))
HB = lambda b, e: "%s = %s" % (X_(e), Y_(b, e))
KHCII_C = "A. b e. %s A. a e. %s A. e e. %s %s" % (D2, D2, XTW("a"), HB("b", "e"))
QQA = tinst(k98c.QQ, MKA)
assert tinst(k98c.QQ, MKB0) == QQA

_C0 = [k98c.ZHB, "L = %s" % k98c.SDI, "E e. _V"]
_T0 = ["B e. %s" % D2, k98c.ZHB, "%s e. %s" % (k98e.LBX, k98e.LBE), "%s e. %s" % (k98c.QQ, D2), "J e. _V"]
assert all(l in leaves(k98e.KCTVBT_H) for l in _T0)


def _uniq(ls):
    out = []
    for l in ls:
        if l not in out:
            out.append(l)
    return out


_LA = _uniq(leaves(KHCI1_H) + [l for l in leaves_of(k98b.KONTSA_H) if l != XTBH] + [tinst(l, MKA) for l in leaves(k98c.KCTV_H) if l not in _C0] +
            leaves(k98f.KFVC_H) + ["Z = %s" % R0])
_LB = _uniq(leaves(KHCI1_H) + [l for l in leaves_of(k98b.KONTSB_H) if l != XTBH] + [tinst(l, MKB0) for l in leaves(k98d.KCTVB_H) if l not in _C0] +
            [tinst(l, MKB0) for l in leaves(k98e.KCTVBT_H) if l not in _T0] + leaves(k98f.KFVC_H) + ["Z = %s" % R0])
KHCIIA_H, KHCIIB_H = grp(_LA), grp(_LB)
for _l in (_LA + _LB):
    assert "B" not in _l.split() or _l in leaves_of(k98b.KONTSB_H) or _l in leaves(KHCI1_H) or _l in leaves(tinst(k98d.KCTVB_H, MKB0)) or _l in leaves(tinst(k98e.KCTVBT_H, MKB0)), _l[:200]


def gen_khcii(case):
    name = "khciia" if case == "a" else "khciib"
    desc = {"a": "v2: for a constructor of an auxiliary former without a Step 4b container, ` KTw ` of the constructor's value at a minor premise valuation's fields is the restored value of the constructor applied to the converted fields.",
            "b": "v2: for a constructor of an auxiliary former with a Step 4b container, ` KTw ` of the constructor's value at a minor premise valuation's fields is the restored value of the constructor applied to the converted fields."}[case]
    p = P(name, desc)
    HH = KHCIIA_H if case == "a" else KHCIIB_H
    MK = MKA if case == "a" else MKB0
    c = Ctx(p, HH)
    g = c.get
    used = set(c.H.split()) | set(KHCII_C.split())
    BV, AV, EV, OV = [[v for v in cands if v not in used][0] for cands in (("q0", "r1", "y0"), ("d1", "f1", "g1"), ("e0", "e1"), ("t0", "m0"))]
    hci = kasm.apply(p, c, "khci", KHCI1_H, KHCI1_C, {})
    kfv = kasm.apply(p, c, "kfvcw", k98f.KFVC_H, k98f.KFVC_C, {})
    zr = g("Z = %s" % R0)
    cK, vnp = g("%s e. KEx" % CJ), g("%s = (/)" % Pp)
    fO, bJK, kpbJ = k43g.g3_at(p, c, "J", g("J e. %s" % k43g.Mm), g(k43g.G3))
    assert k43g.BJ == "( ( KBd ` %s ) ` %s )" % (CJ, Pp)
    PF = "( %s +o %s )" % (Pp, fJ)
    pf = c.st("eqtrd", [c.st("oveq1d", [vnp], "%s = ( (/) +o %s )" % (PF, fJ)), c.st("syl", [fO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (fJ, fJ, fJ))], "( (/) +o %s ) = %s" % (fJ, fJ))], "%s = %s" % (PF, fJ))
    BDC = k43g.BJ
    bd = c.st("eqtrd", [c.st("fveq2d", [vnp], "%s = ( ( KBd ` %s ) ` (/) )" % (BDC, CJ)), c.st("syl", [cK, p.st("kbd0", [], "( %s e. KEx -> ( ( KBd ` %s ) ` (/) ) = %s )" % (CJ, CJ, CJ))], "( ( KBd ` %s ) ` (/) ) = %s" % (CJ, CJ))], "%s = %s" % (BDC, CJ))
    XTBS = "( ( KXt ` %s ) ` <. %s , <. S , <. Z , U >. >. >. )" % (BDC, fJ)
    assert XTBH == "H e. %s" % XTBS
    e1 = c.st("fveq2d", [c.st("eqcomd", [bd], "%s = %s" % (CJ, BDC))], "( KXt ` %s ) = ( KXt ` %s )" % (CJ, BDC))
    o1 = c.st("opeq1d", [c.st("eqcomd", [zr], "%s = Z" % R0)], "<. %s , U >. = <. Z , U >." % R0)
    o2 = c.st("opeq2d", [o1], "<. S , <. %s , U >. >. = <. S , <. Z , U >. >." % R0)
    o3 = c.st("opeq12d", [pf, o2], "<. %s , <. S , <. %s , U >. >. >. = <. %s , <. S , <. Z , U >. >. >." % (PF, R0, fJ))
    xeq = c.st("fveq12d", [e1, o3], "%s = %s" % (k43g.XTC, XTBS))
    # the recorded constructor's type: its body after the parameters
    CTY, PE, fOr, BO = [tinst(x, MK) for x in (k98c.CTY, k98c.PE, k98c.fO, k98c.BO)]
    PFr = "( %s +o %s )" % (PE, fOr)
    pO, ffj, cyK, kpc = g(om(PE)), g("%s = %s" % (fOr, fJ)), g("%s e. KEx" % CTY), g(KPS(CTY, PFr))
    foO = c.st("eqeltrd", [ffj, fO], om(fOr))
    pss = c.st("syl2anc", [pO, foO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (PE, fOr, PE, PFr))], "%s C_ %s" % (PE, PFr))
    kpP = c.st("sylc", [pss, kpc, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (PE, PFr, KPS(CTY, PFr), KPS(CTY, PE)))], KPS(CTY, PE))
    boK = c.st("syl3anc", [cyK, pO, kpP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CTY, PE, KPS(CTY, PE), BO))], "%s e. KEx" % BO)
    boP = c.st("syl2anc", [c.st("jca", [cyK, kpc], "( %s e. KEx /\\ %s )" % (CTY, KPS(CTY, PFr))), c.st("jca", [pO, foO], "( %s e. _om /\\ %s e. _om )" % (PE, fOr)),
                           p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (CTY, KPS(CTY, PFr), PE, fOr, KPS(BO, fOr)))], KPS(BO, fOr))
    AK = MK["A"]
    aK, sS, sZ, sU = g("%s e. KEx" % AK), g("S e. %s" % D1), g("Z e. %s" % D2), g("U e. %s" % k98c.D3)
    DVAx = tinst(k98c.DVA, MK)
    dvl = c.st("syl2anc", [aK, c.st("3jca", [sS, sZ, sU], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, k98c.D3)),
                           p.st("kilw", [], "( ( %s e. KEx /\\ ( S e. %s /\\ Z e. %s /\\ U e. %s ) ) -> %s e. LW )" % (AK, D1, D2, k98c.D3, DVAx))], "%s e. LW" % DVAx)
    qd = c.st("syl2anc", [sZ, dvl, p.st("kconscl", [], "( ( Z e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, DVAx, QQA, D2))], "%s e. %s" % (QQA, D2))
    LJ = MK["L"]
    jV = c.st("elexd", [g("J e. %s" % k43g.Mm)], "J e. _V")

    def pb(c2):
        def pa(c3):
            def pe(c4):
                ch = [c.H, c2.H, c3.H, c4.H]
                L = lambda lab, st: up(p, lab, st, ch)
                eX = c4.get("%s e. %s" % (EV, XTW(AV)))
                a4 = c4.get("%s e. %s" % (AV, D2))
                HCB = lambda e: tinst(k83e.HCIb(e), {"W": "W1"})
                h1 = rsp_at(p, c4, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), HCB("e")), L(hci, KHCI1_C), a4)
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
                FCB = "( %s ` %s )" % (k43g.FCx, RB_)
                mH = {"H": RB_}
                mK = dict(MK, B=RB_)
                RBC = tinst(k98c.RBC, mK)
                CVR = tinst(k98c.CVB, mK)
                ZHO = tinst(k98c.ZHB, mK)
                LQ = tinst("L = %s" % k98c.SDI, mK)
                EV_ = tinst("E e. _V", mK)
                assert LQ == "%s = %s" % (LJ, LJ)
                fk0 = {LQ: c4.st("a1i", [p.st("eqid", [], "%s = %s" % (LJ, LJ))], LQ), EV_: c4.st("a1i", [p.st("fvex", [], EV_)], EV_)}

                def zh_o(zh, ZH):
                    """the converted fields' reachability with the recorded constructor's field count"""
                    assert trep_once(ZHO, fOr, fJ) == ZH, (ZHO[:200], ZH[:200])
                    bi = c4.st("syl", [L(ffj, "%s = %s" % (fOr, fJ)), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (fOr, fJ, ZHO, ZH))], "( %s <-> %s )" % (ZHO, ZH))
                    return c4.st("mpbird", [zh, bi], ZHO)
                if case == "a":
                    KS2 = tinst(k98b.KONTSA_C, mH)
                    kt = kasm.apply(p, c4, "kontreesa", tinst(k98b.KONTSA_H, mH), KS2, {"%s e. %s" % (RB_, XTBS): xtb})
                    KV = tinst(k93d.KONTAV, mH)
                    KS1 = tinst(k98b.KONTSA(k98b.FCH), mH)
                    ZH = tinst(k98b.ZHA, mH)
                    assert KS1 == tinst(k98b.KONTSA(FCB), mH) and KS2 == "( %s /\\ %s )" % (KS1, ZH)
                    ks1 = c4.st("simpld", [kt], KS1)
                    zh = c4.st("simprd", [kt], ZH)
                    KTB = "( %s = %s /\\ %s = %s )" % (k93d.RF(FCB), OJ, KTW(FCB), KV)
                    assert KS1 == "( %s e. %s /\\ %s )" % (FCB, k93d.COt, KTB)
                    kto = c4.st("simprd", [c4.st("simprd", [ks1], KTB)], "%s = %s" % (KTW(FCB), KV))
                    zhO = zh_o(zh, ZH)
                    HK, CK = tinst(k98c.KCTV_H, mK), tinst(k98c.KCTV_C, mK)
                    assert CK == "%s = %s" % (AW(KVS0, fJ, RBC), KV), CK[:300]
                    kc = kasm.apply(p, c4, "kctvw", HK, CK, dict(fk0, **{ZHO: zhO}))
                else:
                    KS2 = tinst(k98b.KONTSB_C, mH)
                    kt = kasm.apply(p, c4, "kontreesb", tinst(k98b.KONTSB_H, mH), KS2, {"%s e. %s" % (RB_, XTBS): xtb})
                    KV = tinst(k92o.KONTV, mH)
                    KS1 = tinst(k98b.KONTSB(k98b.FCH), mH)
                    ZH, LBh = tinst(k98b.ZHB, mH), tinst(k98b.LBB, mH)
                    ZL = "( %s /\\ %s )" % (ZH, LBh)
                    assert KS1 == tinst(k98b.KONTSB(FCB), mH) and KS2 == "( %s /\\ %s )" % (KS1, ZL)
                    ks1 = c4.st("simpld", [kt], KS1)
                    zl = c4.st("simprd", [kt], ZL)
                    zh, lbh = c4.st("simpld", [zl], ZH), c4.st("simprd", [zl], LBh)
                    KTB = "( %s = %s /\\ %s = %s )" % (k92o.RF(FCB), OJ, KTW(FCB), KV)
                    assert KS1 == "( %s e. %s /\\ %s )" % (FCB, k92o.COt, KTB)
                    kto = c4.st("simprd", [c4.st("simprd", [ks1], KTB)], "%s = %s" % (KTW(FCB), KV))
                    zhO = zh_o(zh, ZH)
                    HK, CK = tinst(k98d.KCTVB_H, mK), tinst(k98d.KCTVB_C, mK)
                    TRC = tinst(k98d.TRb(k98c.RBC), mK)
                    assert CK == "%s = %s" % (AW(KVS0, fJ, RBC), TRC), CK[:300]
                    kb = kasm.apply(p, c4, "kctvb", HK, CK, dict(fk0, **{ZHO: zhO}))
                    rb0 = c4.st("simpld", [xtsh_l(p, c4, BDC, L(bJK, "%s e. KEx" % BDC), fJ, L(fO, om(fJ)), L(kpbJ, KPS(BDC, fJ)), RB_, xtb, R="Z", Rl=L(sZ, "Z e. %s" % D2), s_="S", t="U")],
                                "%s e. %s" % (RB_, D2))
                    LBT = tinst("%s e. %s" % (k98e.LBX, k98e.LBE), mK)
                    assert LBT == LBh, (LBT[:200], LBh[:200])
                    HT, CT = tinst(k98e.KCTVBT_H, mK), tinst(k98e.KCTVBT_C, mK)
                    TVK = tinst(k98e.TV, mK)
                    assert CT == "%s = %s" % (TRC, TVK) and TVK == KV, (TVK[:300], KV[:300])
                    kv2 = kasm.apply(p, c4, "kctvbt", HT, CT, {"%s e. %s" % (RB_, D2): rb0, ZHO: zhO, LBT: lbh, "%s e. %s" % (QQA, D2): L(qd, "%s e. %s" % (QQA, D2)), "J e. _V": L(jV, "J e. _V")})
                    kc = c4.st("eqtrd", [kb, kv2], "%s = %s" % (AW(KVS0, fJ, RBC), KV))
                # the rebased conversion is a valuation
                xs = xtsh_l(p, c4, BO, L(boK, "%s e. KEx" % BO), fOr, L(foO, om(fOr)), L(boP, KPS(BO, fOr)), RBC, zhO, R=QQA, Rl=L(qd, "%s e. %s" % (QQA, D2)), s_=LJ, t="U")
                rbD = c4.st("simpld", [xs], "%s e. %s" % (RBC, D2))
                # the converted fields
                b4 = c4.get("%s e. %s" % (BV, D2))
                FVb = lambda b, e: k98f.FVCb(b, e)
                f1 = rsp_at(p, c4, "b", BV, D2, lambda b: "A. a e. %s A. e e. %s %s" % (D2, XTW("a"), FVb(b, "e")), L(kfv, k98f.KFVC_C), b4)
                f2 = rsp_at(p, c4, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), FVb(BV, "e")), f1, a4)
                f3 = rsp_at(p, c4, "e", EV, XTW(AV), lambda e: FVb(BV, e), f2, eX)
                FVc = FVC(BV, EV)
                CVR0 = k98f.CVR(EV)
                cvq, CVQ_ = eq_sub(p, c4, rbeq, RB0, RB_, CVR0)
                assert CVQ_ == CVR
                AGc = "A. o e. %s ( %s ` o ) = ( %s ` o )" % (fJ, FVc, CVR0)
                fvD = c4.st("simpld", [f3], "%s e. %s" % (FVc, D2))
                ag0 = c4.st("simprd", [f3], AGc)
                IFR = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, CVR, u, QQA, u, fJ)
                assert RBC == "( u e. _om |-> %s )" % IFR("u")
                CVQ_S = "%s = %s" % (CVR0, CVR)
                AGb = lambda o: "( %s ` %s ) = ( %s ` %s )" % (FVc, o, RBC, o)

                def po(c5):
                    oF = c5.get("%s e. %s" % (OV, fJ))
                    oO = c5.st("syl2anc", [oF, up(p, fO, om(fJ), ch + [c5.H]), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (OV, fJ, fJ, OV))], om(OV))
                    ifx = p.st("ifex", [p.st("fvex", [], "( %s ` %s ) e. _V" % (CVR, OV)), p.st("fvex", [], "( %s ` ( KSb ` <. %s , %s >. ) ) e. _V" % (QQA, OV, fJ))], "%s e. _V" % IFR(OV))
                    r1 = c5.st("syl", [oO, p.st("fvmpt", [p.st("!cong", [], "( u = %s -> %s = %s )" % (OV, IFR("u"), IFR(OV))), p.st("eqid", [], "%s = %s" % (RBC, RBC)), ifx],
                                                        "( %s e. _om -> ( %s ` %s ) = %s )" % (OV, RBC, OV, IFR(OV)))], "( %s ` %s ) = %s" % (RBC, OV, IFR(OV)))
                    r2 = c5.st("iftrued", [oF], "%s = ( %s ` %s )" % (IFR(OV), CVR, OV))
                    a0 = rsp_at(p, c5, "o", OV, fJ, lambda o: "( %s ` %s ) = ( %s ` %s )" % (FVc, o, CVR0, o), up(p, ag0, AGc, [c4.H, c5.H]), oF)
                    a1 = c5.st("eqtrd", [a0, c5.st("fveq1d", [up(p, cvq, CVQ_S, [c4.H, c5.H])], "( %s ` %s ) = ( %s ` %s )" % (CVR0, OV, CVR, OV))], "( %s ` %s ) = ( %s ` %s )" % (FVc, OV, CVR, OV))
                    return c5.st("eqtr4d", [a1, c5.st("eqtrd", [r1, r2], "( %s ` %s ) = ( %s ` %s )" % (RBC, OV, CVR, OV))], AGb(OV))
                ag = ral_intro(p, c4, "o", OV, fJ, AGb, po)
                BA = lambda a: "A. b e. %s ( A. o e. %s ( b ` o ) = ( %s ` o ) -> ( KAw ` <. %s , <. %s , b >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (D2, fJ, RBC, a, fJ, a, fJ, RBC)
                BBf = lambda b: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> ( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (fJ, b, RBC, KVS0, fJ, b, KVS0, fJ, RBC)
                KX = "( %s -> ( %s e. %s -> A. a e. _V %s ) )" % (om(fJ), RBC, D2, BA("a"))
                kx = c4.st("sylc", [L(fO, om(fJ)), rbD, p.st("kawext", [], KX)], "A. a e. _V %s" % BA("a"))
                k1 = rsp_at(p, c4, "a", KVS0, "_V", BA, kx, c4.st("a1i", [p.st("fvex", [], "%s e. _V" % KVS0)], "%s e. _V" % KVS0))
                k2 = rsp_at(p, c4, "b", FVc, D2, BBf, k1, fvD)
                kw = c4.st("mpd", [ag, k2], "%s = %s" % (AW(KVS0, fJ, FVc), AW(KVS0, fJ, RBC)))
                t1, T1 = eq_sub(p, c4, kaw, AW(KUS, fJ, FV(EV)), FCB, X_(EV))
                assert T1 == KTW(FCB)
                fin = c4.st("eqtr4d", [c4.st("eqtrd", [c4.st("eqtrd", [t1, kto], "%s = %s" % (X_(EV), KV)), c4.st("eqcomd", [kc], "%s = %s" % (KV, AW(KVS0, fJ, RBC)))], "%s = %s" % (X_(EV), AW(KVS0, fJ, RBC))), kw],
                               HB(BV, EV))
                return fin
            return ral_intro(p, c3, "e", EV, XTW(AV), lambda e: HB(BV, e), pe)
        return ral_intro(p, c2, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), HB(BV, "e")), pa)
    ral_intro(p, c, "b", BV, D2, lambda b: "A. a e. %s A. e e. %s %s" % (D2, XTW("a"), HB(b, "e")), pb)
    p.done()


def trep_once(s, old, new):
    """s with its only occurrence of the term old replaced by new"""
    a, o = s.split(), old.split()
    hits = [i for i in range(len(a) - len(o) + 1) if a[i:i + len(o)] == o]
    assert len(hits) == 1, len(hits)
    i = hits[0]
    return " ".join(a[:i] + new.split() + a[i + len(o):])


if __name__ == "__main__":
    gen_khcii("a")
    gen_khcii("b")
    open("k98g.msrc", "w").write("\n".join(kh.L) + "\n")
