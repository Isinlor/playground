#!/usr/bin/env python3
"""v2 (k92, thirteenth part): ktwinj1, ` KTw ` 's injectivity at one
constructor.  Two trees ( X LWm F ) and ( P LWm H ) of the same auxiliary
constructor ` J ` whose fields converted by ` GW ` (k92c: the fields that
target ` J ` 's own former sent to ` (/) ` ) give the same tuple, whose
children at the auxiliary fields are determined by their images under ` Q ` ,
and whose children at the fields targeting ` J ` 's own former agree, have
the same label and the same children at every recursive field (k67b's
` ktoinj1 ` with ` GW ` : at a field targeting the own former the children
agree by hypothesis; elsewhere ` GW ` is ` GQ ` ).  Writes k92m.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import up
from k13c import rsp_at, ral_intro
from k40a import TGK
from k40c import G3, KVQXT_H, g3_at
from k42c import KVQXT_CX, X1, cg
from k42d import KZL_CTX, RPJ, fJ, VQX, PRs, CLn, XTh, Mm
from k63a import D1, D2, D3
import k64a
from k92a import SELF
from k92c import KZLCV_H, CVG as CVW, GG as GW, GGb as GWb, SC, KF, IL, IFC, COND, OJ
from k92f import ZN, ZT, QF, shfacts
from k92h import gw_at
from k66b import fresh
from k67a import KZLFV_H, KZLFV_C, KVQREC_H, KVQREC_C, KMLBOP_H, KMLBOP_C, VQt, FB, ZIF
del kh.L[:]

TW = {"X": "P", "F": "H", "G": "V"}
ZN2 = tinst(ZN, TW)
VQX2 = tinst(VQX, TW)
FB2 = lambda t: tinst(FB(t), TW)
SELFJ = SELF("D", "J")
TUEQ = "( %s KTu %s ) = ( %s KTu %s )" % (CVW(fJ, ZN), fJ, CVW(fJ, ZN2), fJ)
IHC = "A. k e. %s ( -. %s e. N -> ( %s = %s -> %s = %s ) )" % (RPJ, TGK("D", "J", "k"), QF(FB("k")), QF(FB2("k")), FB("k"), FB2("k"))
SV = [v for v in ("j", "b", "n") if v not in set(SELFJ.split())][0]
IHS = "A. %s e. %s %s = %s" % (SV, SELFJ, FB(SV), FB2(SV))
KTWINJ1_H = ((KZLCV_H, tinst(KZLCV_H, TW)), (TUEQ, IHC, "-. %s" % PRs), IHS)
KTWINJ1_C = "( X = P /\\ A. k e. %s %s = %s )" % (RPJ, FB("k"), FB2("k"))
GKTO = "LamL x e. %s %s" % (k64a.BRX, k64a.KTO("( F \" { x } )"))
assert k64a.GDEF == "G = %s" % GKTO and k64a.KZLCV_H[0] == KZLCV_H[0]
for _v in TW.values():
    assert _v not in set(tstr(KZLCV_H).split())


def cv_at(p, c, zn, t, fO, KS, ksF, ksq):
    """( c.H -> ( CVW ( fJ , zn ) ` KS ) = ( ( GW ` t ) ` ( zn ` KS ) ) )"""
    CVz = CVW(fJ, zn)
    IFi = lambda i: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) ) , ( %s ` %s ) )" % (i, fJ, GW, fJ, i, zn, i, zn, i)
    assert CVz == "( i e. _om |-> %s )" % IFi("i")
    GA = "( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) )" % (GW, fJ, KS, zn, KS)
    GT = "( ( %s ` %s ) ` ( %s ` %s ) )" % (GW, t, zn, KS)
    ksO = c.st("syl2anc", [ksF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KS, fJ, fJ, KS))], "%s e. _om" % KS)
    ifV = p.st("ifex", [p.st("fvex", [], "%s e. _V" % GA), p.st("fvex", [], "( %s ` %s ) e. _V" % (zn, KS))], "%s e. _V" % IFi(KS))
    f1 = c.st("syl2anc", [ksO, c.st("a1i", [ifV], "%s e. _V" % IFi(KS)),
                          p.st("fvmptg", [p.st("!cong", [], "( i = %s -> %s = %s )" % (KS, IFi("i"), IFi(KS))), p.st("eqid", [], "%s = %s" % (CVz, CVz))],
                               "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (KS, IFi(KS), CVz, KS, IFi(KS)))], "( %s ` %s ) = %s" % (CVz, KS, IFi(KS)))
    f2 = c.st("iftrued", [ksF], "%s = %s" % (IFi(KS), GA))
    f3 = c.st("syl", [ksq, p.st("!cong", [], "( ( KSb ` <. %s , suc %s >. ) = %s -> %s = %s )" % (fJ, KS, t, GA, GT))], "%s = %s" % (GA, GT))
    return c.st("eqtrd", [c.st("eqtrd", [f1, f2], "( %s ` %s ) = %s" % (CVz, KS, GA)), f3], "( %s ` %s ) = %s" % (CVz, KS, GT))


def gw_ifc(p, c, x, xO, nsc):
    """( c.H -> ( GW ` x ) = IFC ( x ) ) from -. SC ( x )"""
    return c.st("eqtrd", [gw_at(p, c, x, xO), c.st("iffalsed", [nsc], "%s = %s" % (GWb(x), IFC(x)))], "( %s ` %s ) = %s" % (GW, x, IFC(x)))


def kzlfv_at(p, c, m, TT):
    """k67a's kzlfv in the context of kfldcw: its G , N , M occur only in KTo's GDEF and the sethood of N , M , which kzlfv does not use; G is
    instantiated by KTo's lambda and N , M by (/)"""
    mNM = dict(m, N="(/)", M="(/)")
    mG = dict(mNM, G=tinst(GKTO, mNM))
    H = tinst(tinst(KZLFV_H, mG), TT)
    gd = tinst(tinst(k64a.GDEF, mG), TT)
    assert tinst(tinst(KZLFV_C, mG), TT) == tinst(tinst(KZLFV_C, m), TT)
    z0 = c.st("a1i", [p.st("0ex", [], "(/) e. _V")], "(/) e. _V")
    return kasm.apply(p, c, "kzlfv", H, tinst(tinst(KZLFV_C, m), TT), {gd: c.st("a1i", [p.st("eqid", [], gd)], gd), "(/) e. _V": z0})


def gen_ktwinj1():
    p = P("ktwinj1", "v2: two trees of one auxiliary constructor whose fields converted with the fields targeting its own former sent to ` (/) ` give the same tuple, whose children at the auxiliary fields are determined by their images under ` Q ` and whose children at the fields targeting its own former agree, have the same label and the same children at the recursive fields.")
    c = Ctx(p, KTWINJ1_H)
    g = c.get
    sS, sU, sZ, sD, jM, g3 = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2), g("D e. _V"), g("J e. %s" % Mm), g(G3)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    CVa, CVb = CVW(fJ, ZN), CVW(fJ, ZN2)
    ALLK = "A. k e. %s ( %s ` k ) = ( %s ` k )" % (fJ, CVa, CVb)
    VV = "( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om )" % (CVa, CVb, fJ)
    vv = c.st("jca", [c.st("jca", [c.st("a1i", [kh.mptex(p, CVa)], "%s e. _V" % CVa), c.st("a1i", [kh.mptex(p, CVb)], "%s e. _V" % CVb)],
                           "( %s e. _V /\\ %s e. _V )" % (CVa, CVb)), fO], VV)
    tu = c.st("mpd", [g(TUEQ), c.st("syl", [vv, p.st("ktuinj", [], "( %s -> ( %s -> %s ) )" % (VV, TUEQ, ALLK))], "( %s -> %s )" % (TUEQ, ALLK))], ALLK)
    zm = []
    for m in ({}, TW):
        zl = kasm.apply(p, c, "kmzlxt", tinst(KZL_CTX, m), tinst(CLn(fJ), m), {})
        zX = c.st("simpld", [zl], "%s e. %s" % (tinst(ZN, m), XTh(fJ, "U")))
        zD = c.st("simpld", [shfacts(p, c, sS, sU, sZ, bK, fJ, fO, kpb, tinst(ZN, m), zX)], "%s e. %s" % (tinst(ZN, m), D2))
        zm.append(c.st("syl", [zD, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (tinst(ZN, m), D2, tinst(ZN, m)))], "%s : _om --> LW" % tinst(ZN, m)))
    t, t2 = fresh(c.H)[:2]
    TT = {"t": t}
    VQa, VQb = tinst(VQt("t"), TT), tinst(tinst(VQt("t"), TW), TT)
    FBa, FBb = FB(t), FB2(t)
    BODY = lambda x: "( %s = %s /\\ ( %s e. %s -> %s = %s ) )" % (tinst(VQt("t"), {"t": x}), tinst(tinst(VQt("t"), TW), {"t": x}), x, RPJ, FB(x), FB2(x))
    KS = "( KSb ` <. %s , suc %s >. )" % (fJ, t)
    GTa, GTb = "( ( %s ` %s ) ` ( %s ` %s ) )" % (GW, t, ZN, KS), "( ( %s ` %s ) ` ( %s ` %s ) )" % (GW, t, ZN2, KS)
    ZTa, ZTb = "( %s ` %s )" % (ZN, KS), "( %s ` %s )" % (ZN2, KS)
    assert ZTa == tinst(ZT("t"), TT) and ZTb == tinst(tinst(ZT("t"), TW), TT)
    SCb = lambda k: "%s = %s" % (TGK("D", "J", k), OJ)
    assert SC(t) == "( %s e. %s /\\ %s )" % (t, RPJ, SCb(t))
    assert SELFJ == "{ k e. %s | %s }" % (RPJ, SCb("k"))

    def pt(ct):
        ch = [c.H, ct.H]
        L = lambda lab, st: up(p, lab, st, ch)
        tF = ct.get("%s e. %s" % (t, fJ))
        fOt = L(fO, "%s e. _om" % fJ)
        tO = ct.st("syl2anc", [tF, fOt, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (t, fJ, fJ, t))], "%s e. _om" % t)
        ksr = ct.st("syl2anc", [fOt, tF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fJ, t, fJ, KS, fJ, fJ, KS, t))],
                    "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (KS, fJ, fJ, KS, t))
        ksF, ksq = ct.st("simpld", [ksr], "%s e. %s" % (KS, fJ)), ct.st("simprd", [ksr], "( KSb ` <. %s , suc %s >. ) = %s" % (fJ, KS, t))
        e0 = rsp_at(p, ct, "k", KS, fJ, lambda k: "( %s ` %s ) = ( %s ` %s )" % (CVa, k, CVb, k), L(tu, ALLK), ksF)
        ca_ = cv_at(p, ct, ZN, t, fOt, KS, ksF, ksq)
        cb_ = cv_at(p, ct, ZN2, t, fOt, KS, ksF, ksq)
        E0 = ct.st("eqtr3d", [ca_, ct.st("eqtrd", [e0, cb_], "( %s ` %s ) = %s" % (CVa, KS, GTb))], "%s = %s" % (GTa, GTb))
        za = kzlfv_at(p, ct, {}, TT)
        zb = kzlfv_at(p, ct, TW, TT)
        ZIa, ZIb = tinst(ZIF("t"), TT), tinst(tinst(ZIF("t"), TW), TT)
        # a recursive field
        cr = Ctx(p, (ct.t, "%s e. %s" % (t, RPJ)))
        chr_ = [ct.H, cr.H]
        Lr = lambda lab, st: up(p, lab, st, chr_)
        tR = cr.get("%s e. %s" % (t, RPJ))
        zaR = cr.st("eqtrd", [Lr(za, "%s = %s" % (ZTa, ZIa)), cr.st("iftrued", [tR], "%s = %s" % (ZIa, FBa))], "%s = %s" % (ZTa, FBa))
        zbR = cr.st("eqtrd", [Lr(zb, "%s = %s" % (ZTb, ZIb)), cr.st("iftrued", [tR], "%s = %s" % (ZIb, FBb))], "%s = %s" % (ZTb, FBb))
        GFa, GFb = "( ( %s ` %s ) ` %s )" % (GW, t, FBa), "( ( %s ` %s ) ` %s )" % (GW, t, FBb)
        E1 = cr.st("eqtr3d", [cr.st("fveq2d", [zaR], "%s = %s" % (GTa, GFa)), cr.st("eqtrd", [Lr(E0, "%s = %s" % (GTa, GTb)), cr.st("fveq2d", [zbR], "%s = %s" % (GTb, GFb))], "%s = %s" % (GTa, GFb))],
                     "%s = %s" % (GFa, GFb))
        fl = [cr.st("syl", [up(p, g(x), x, [c.H, ct.H, cr.H]), p.st("kuima", [], "( %s -> %s e. LW )" % (x, y))], "%s e. LW" % y) for x, y in (("F e. LW", FBa), ("H e. LW", FBb))]
        TG = TGK("D", "J", t)
        trO = Lr(tO, "%s e. _om" % t)
        el = p.st("elrab", [p.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (t, SCb("k"), SCb(t)))], "( %s e. %s <-> %s )" % (t, SELFJ, SC(t)))
        # a field targeting J's own former
        cs = Ctx(p, (cr.t, SC(t)))
        tS = cs.st("mpbird", [cs.get(SC(t)), cs.st("a1i", [el], "( %s e. %s <-> %s )" % (t, SELFJ, SC(t)))], "%s e. %s" % (t, SELFJ))
        fbS = rsp_at(p, cs, SV, t, SELFJ, lambda k: "%s = %s" % (FB(k), FB2(k)), up(p, g(IHS), IHS, [c.H, ct.H, cr.H, cs.H]), tS)
        # another recursive field: GW is GQ there
        co = Ctx(p, (cr.t, "-. %s" % SC(t)))
        cho = [cr.H, co.H]
        Lo = lambda lab, st: up(p, lab, st, cho)
        nsc = co.get("-. %s" % SC(t))
        gq = gw_ifc(p, co, t, Lo(trO, "%s e. _om" % t), nsc)
        E1o = Lo(E1, "%s = %s" % (GFa, GFb))
        # an auxiliary target
        ca = Ctx(p, (co.t, "-. %s e. N" % TG))
        Lca = lambda lab, st: up(p, lab, st, [co.H, ca.H])
        cnd = ca.st("jca", [up(p, tR, "%s e. %s" % (t, RPJ), [cr.H, co.H, ca.H]), ca.st("jca", [up(p, g("-. %s" % PRs), "-. %s" % PRs, [c.H, ct.H, cr.H, co.H, ca.H]), ca.get("-. %s e. N" % TG)], "( -. %s /\\ -. %s e. N )" % (PRs, TG))], COND(t))
        gk = ca.st("eqtrd", [Lca(gq, "( %s ` %s ) = %s" % (GW, t, IFC(t))), ca.st("iftrued", [cnd], "%s = %s" % (IFC(t), KF))], "( %s ` %s ) = %s" % (GW, t, KF))
        kfv = []
        for y, fy in ((FBa, fl[0]), (FBb, fl[1])):
            kv = ca.st("syl2anc", [up(p, fy, "%s e. LW" % y, [cr.H, co.H, ca.H]), ca.st("a1i", [p.st("fvex", [], "%s e. _V" % QF(y))], "%s e. _V" % QF(y)),
                                   p.st("fvmptg", [p.st("!cong", [], "( w' = %s -> %s = %s )" % (y, QF("w'"), QF(y))), p.st("eqid", [], "%s = %s" % (KF, KF))],
                                        "( ( %s e. LW /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (y, QF(y), KF, y, QF(y)))], "( %s ` %s ) = %s" % (KF, y, QF(y)))
            kfv.append(ca.st("eqtrd", [ca.st("fveq1d", [gk], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GW, t, y, KF, y)), kv], "( ( %s ` %s ) ` %s ) = %s" % (GW, t, y, QF(y))))
        kt = ca.st("eqtr3d", [kfv[0], ca.st("eqtrd", [Lca(E1o, "%s = %s" % (GFa, GFb)), kfv[1]], "%s = %s" % (GFa, QF(FBb)))], "%s = %s" % (QF(FBa), QF(FBb)))
        IHb = lambda k: "( -. %s e. N -> ( %s = %s -> %s = %s ) )" % (TGK("D", "J", k), QF(FB(k)), QF(FB2(k)), FB(k), FB2(k))
        ih = rsp_at(p, ca, "k", t, RPJ, IHb, up(p, g(IHC), IHC, [c.H, ct.H, cr.H, co.H, ca.H]), up(p, tR, "%s e. %s" % (t, RPJ), [cr.H, co.H, ca.H]))
        fbA = ca.st("mpd", [kt, ca.st("mpd", [ca.get("-. %s e. N" % TG), ih], "( %s = %s -> %s = %s )" % (QF(FBa), QF(FBb), FBa, FBb))], "%s = %s" % (FBa, FBb))
        # an original target
        ci = Ctx(p, (co.t, "%s e. N" % TG))
        Lci = lambda lab, st: up(p, lab, st, [co.H, ci.H])
        ncd = ci.st("syl", [ci.get("%s e. N" % TG), p.st("con2i", [p.st("simprr", [], "( %s -> -. %s e. N )" % (COND(t), TG))], "( %s e. N -> -. %s )" % (TG, COND(t)))], "-. %s" % COND(t))
        gi = ci.st("eqtrd", [Lci(gq, "( %s ` %s ) = %s" % (GW, t, IFC(t))), ci.st("iffalsed", [ncd], "%s = %s" % (IFC(t), IL))], "( %s ` %s ) = %s" % (GW, t, IL))
        iv = [ci.st("eqtrd", [ci.st("fveq1d", [gi], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GW, t, y, IL, y)),
                               ci.st("syl", [up(p, fy, "%s e. LW" % y, [cr.H, co.H, ci.H]), p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (y, IL, y, y))], "( %s ` %s ) = %s" % (IL, y, y))],
                      "( ( %s ` %s ) ` %s ) = %s" % (GW, t, y, y)) for y, fy in ((FBa, fl[0]), (FBb, fl[1]))]
        fbI = ci.st("eqtr3d", [iv[0], ci.st("eqtrd", [Lci(E1o, "%s = %s" % (GFa, GFb)), iv[1]], "%s = %s" % (GFa, FBb))], "%s = %s" % (FBa, FBb))
        fbO = p.st("pm2.61dan", [fbI, fbA], "( %s -> %s = %s )" % (co.H, FBa, FBb))
        fbR = p.st("pm2.61dan", [fbS, fbO], "( %s -> %s = %s )" % (cr.H, FBa, FBb))
        vq = [kasm.apply(p, cr, "kvqrec", tinst(tinst(KVQREC_H, m), TT), tinst(tinst(KVQREC_C, m), TT), {}) for m in ({}, TW)]
        vqR = cr.st("eqtr4d", [vq[0], vq[1]], "%s = %s" % (VQa, VQb))
        rR = cr.st("jca", [vqR, cr.st("a1d", [fbR], "( %s e. %s -> %s = %s )" % (t, RPJ, FBa, FBb))], BODY(t))
        # another field
        cn = Ctx(p, (ct.t, "-. %s e. %s" % (t, RPJ)))
        Ln = lambda lab, st: up(p, lab, st, [ct.H, cn.H])
        nR = cn.get("-. %s e. %s" % (t, RPJ))
        nscn = cn.st("intnanrd", [nR], "-. %s" % SC(t))
        ncdn = cn.st("intnanrd", [nR], "-. %s" % COND(t))
        gin = cn.st("eqtrd", [gw_ifc(p, cn, t, Ln(tO, "%s e. _om" % t), nscn), cn.st("iffalsed", [ncdn], "%s = %s" % (IFC(t), IL))], "( %s ` %s ) = %s" % (GW, t, IL))
        ksOn = cn.st("syl2anc", [Ln(ksF, "%s e. %s" % (KS, fJ)), up(p, fO, "%s e. _om" % fJ, [c.H, ct.H, cn.H]), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KS, fJ, fJ, KS))], "%s e. _om" % KS)
        ivn = []
        for zt_, zmf, zn in ((ZTa, zm[0], ZN), (ZTb, zm[1], ZN2)):
            zl_ = cn.st("ffvelcdmd", [up(p, zmf, "%s : _om --> LW" % zn, [c.H, ct.H, cn.H]), ksOn], "%s e. LW" % zt_)
            ivn.append(cn.st("eqtrd", [cn.st("fveq1d", [gin], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GW, t, zt_, IL, zt_)),
                                       cn.st("syl", [zl_, p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (zt_, IL, zt_, zt_))], "( %s ` %s ) = %s" % (IL, zt_, zt_))],
                               "( ( %s ` %s ) ` %s ) = %s" % (GW, t, zt_, zt_)))
        zz = cn.st("eqtr3d", [ivn[0], cn.st("eqtrd", [Ln(E0, "%s = %s" % (GTa, GTb)), ivn[1]], "%s = %s" % (GTa, ZTb))], "%s = %s" % (ZTa, ZTb))
        vn = [cn.st("eqtrd", [Ln(z_, "%s = %s" % (zt_, zi_)), cn.st("iffalsed", [nR], "%s = %s" % (zi_, vq_))], "%s = %s" % (zt_, vq_))
              for z_, zt_, zi_, vq_ in ((za, ZTa, ZIa, VQa), (zb, ZTb, ZIb, VQb))]
        vqN = cn.st("eqtr3d", [vn[0], cn.st("eqtrd", [zz, vn[1]], "%s = %s" % (ZTa, VQb))], "%s = %s" % (VQa, VQb))
        rN = cn.st("jca", [vqN, cn.st("pm2.21d", [nR], "( %s e. %s -> %s = %s )" % (t, RPJ, FBa, FBb))], BODY(t))
        return p.st("pm2.61dan", [rR, rN], "( %s -> %s )" % (ct.H, BODY(t)))
    allt = ral_intro(p, c, "t", t, fJ, BODY, pt)
    ALLT = "A. t e. %s %s" % (fJ, BODY("t"))
    jV = c.st("elexd", [jM], "J e. _V")
    rps = c.st("syl2anc", [sD, jV, p.st("kmrpss", [], "( ( D e. _V /\\ J e. _V ) -> %s C_ %s )" % (RPJ, fJ))], "%s C_ %s" % (RPJ, fJ))

    def pk(ck):
        kR = ck.get("%s e. %s" % (t2, RPJ))
        kF = ck.st("sseldd", [up(p, rps, "%s C_ %s" % (RPJ, fJ), [c.H, ck.H]), kR], "%s e. %s" % (t2, fJ))
        bt = rsp_at(p, ck, "t", t2, fJ, BODY, up(p, allt, ALLT, [c.H, ck.H]), kF)
        return ck.st("mpd", [kR, ck.st("simprd", [bt], "( %s e. %s -> %s = %s )" % (t2, RPJ, FB(t2), FB2(t2)))], "%s = %s" % (FB(t2), FB2(t2)))
    fball = ral_intro(p, c, "k", t2, RPJ, lambda k: "%s = %s" % (FB(k), FB2(k)), pk)
    VQK = lambda k: "( %s ` %s ) = ( %s ` %s )" % (VQX, k, VQX2, k)

    def pv(cv):
        iF = cv.get("%s e. %s" % (t2, fJ))
        fOv = up(p, fO, "%s e. _om" % fJ, [c.H, cv.H])
        KI_ = "( KSb ` <. %s , suc %s >. )" % (fJ, t2)
        ksr = cv.st("syl2anc", [fOv, iF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fJ, t2, fJ, KI_, fJ, fJ, KI_, t2))],
                    "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (KI_, fJ, fJ, KI_, t2))
        bt = rsp_at(p, cv, "t", KI_, fJ, BODY, up(p, allt, ALLT, [c.H, cv.H]), cv.st("simpld", [ksr], "%s e. %s" % (KI_, fJ)))
        v0 = cv.st("simpld", [bt], "%s = %s" % (tinst(VQt("t"), {"t": KI_}), tinst(tinst(VQt("t"), TW), {"t": KI_})))
        PS = "( KSb ` <. %s , suc %s >. )" % (fJ, KI_)
        return cv.st("mpbid", [v0, cv.st("syl", [cv.st("simprd", [ksr], "%s = %s" % (PS, t2)), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (PS, t2, VQK(PS), VQK(t2)))], "( %s <-> %s )" % (VQK(PS), VQK(t2)))], VQK(t2))
    vall = ral_intro(p, c, "k", t2, fJ, VQK, pv)
    VA = "A. k e. %s %s" % (fJ, VQK("k"))
    TQ = "( %s KTu %s ) = ( %s KTu %s )" % (VQX, fJ, VQX2, fJ)
    VH = "( ( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om ) /\\ %s )" % (VQX, VQX2, fJ, VA)
    tq = c.st("syl", [c.st("jca", [c.st("jca", [c.st("jca", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % VQX)], "%s e. _V" % VQX), c.st("a1i", [p.st("fvex", [], "%s e. _V" % VQX2)], "%s e. _V" % VQX2)],
                                                         "( %s e. _V /\\ %s e. _V )" % (VQX, VQX2)), fO], "( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om )" % (VQX, VQX2, fJ)), vall], VH),
                      p.st("ktueq", [], "( %s -> %s )" % (VH, TQ))], TQ)
    sn = []
    for m in ({}, TW):
        vq = kasm.apply(p, c, "kmvqxt", tinst(KVQXT_H, m), tinst(KVQXT_CX, m), {})
        S2 = tinst(KVQXT_CX, m)
        X1m = tinst(X1, m)
        S2b = S2[S2.index(" /\\ ( 2nd ` ") + 4:-2]
        assert S2 == "( %s /\\ %s )" % (S2[2:S2.index(" /\\ ( 2nd ` ")], S2b)
        s2 = c.st("simprd", [vq], S2b)
        sn.append(cg(p, c, s2, g("%s = J" % X1m), X1m, "J", S2b))
    two = c.st("eqtr4d", [c.st("eqtrd", [sn[0], tq], "( 2nd ` X ) = ( %s KTu %s )" % (VQX2, fJ)), sn[1]], "( 2nd ` X ) = ( 2nd ` P )")
    one = c.st("eqtr4d", [g("%s = J" % X1), g("( 1st ` P ) = J")], "( 1st ` X ) = ( 1st ` P )")
    ops = [kasm.apply(p, c, "kmlbop", tinst(KMLBOP_H, m), tinst(KMLBOP_C, m), {}) for m in ({}, TW)]
    xq = c.st("eqtr4d", [c.st("eqtrd", [ops[0], c.st("opeq12d", [one, two], "<. ( 1st ` X ) , ( 2nd ` X ) >. = <. ( 1st ` P ) , ( 2nd ` P ) >.")], "X = <. ( 1st ` P ) , ( 2nd ` P ) >."), ops[1]], "X = P")
    c.st("jca", [xq, fball], KTWINJ1_C)
    p.done()


if __name__ == "__main__":
    gen_ktwinj1()
    open("k92m.msrc", "w").write("\n".join(kh.L) + "\n")
