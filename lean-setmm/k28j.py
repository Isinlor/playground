#!/usr/bin/env python3
"""Step 4b (k28, tenth part): the value of an induction hypothesis's body
in a minor premise.  A valuation ` Q ` reached through the binders of the
induction hypothesis of recursive field ` K ` (the field's domain lifted
over the later fields and the earlier induction hypotheses) on top of a
valuation ` H ` of the earlier induction hypotheses, itself on top of the
valuation ` W ` of the minor premise's field binders, is read back as a
valuation ` V ` of the field's domain at the type's levels on top of the
fields' valuation ` ZLn ( K ) ` ( ` kihbase ` for the base, with
` kxtbk ` ).  Writes k28j.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, KPS, KI, up, trep, rw
from k13c import ral_intro, rsp_at
from k24a import KXT, KSB
from k28c import fJ
from k28d import ZLn
from karith import Arith

SBK = KSB(fJ, "K")
LL = "( %s +o R )" % SBK
YL = "( w e. _om |-> ( H ` ( %s +o w ) ) )" % LL
IFK = lambda v: "if ( %s e. K , %s , ( suc J +o %s ) )" % (v, v, v)
Y2 = "( v e. _om |-> ( %s ` %s ) )" % (YL, IFK("v"))
HSH = "A. y e. _om ( H ` ( R +o y ) ) = ( W ` y )"
W1b = lambda y: "( W ` if ( %s e. %s , %s , ( suc J +o %s ) ) ) = ( %s ` %s )" % (y, fJ, y, y, ZLn(fJ), y)
W1 = "A. y e. _om %s" % W1b("y")
KIHB_H = (("J e. _om", "%s e. _om" % fJ, "K e. %s" % fJ), ("R e. _om", HSH, W1))
KIHB_C = "%s = ( v e. _om |-> ( %s ` v ) )" % (Y2, ZLn("K"))


def gen_kihbase():
    p = P("kihbase", "The base of the valuation of a recursive field's domain read back from an "
          "induction hypothesis's binders: the valuation ` H ` of the earlier induction hypotheses, "
          "shifted past them and the later fields and reindexed around the minor premises and "
          "the motive, is the fields' valuation after ` K ` fields.")
    c = Ctx(p, KIHB_H)
    g = c.get
    sJ, sF, kF, sR, hsh, w1 = g("J e. _om"), g("%s e. _om" % fJ), g("K e. %s" % fJ), g("R e. _om"), g(HSH), g(W1)
    sK = c.st("syl2anc", [kF, sF, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    kb = c.st("syl2anc", [sF, kF, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (fJ, fJ, SBK, SBK, fJ))],
              "( %s e. _om /\\ ( K +o %s ) = %s )" % (SBK, SBK, fJ))
    sB, kbf = c.st("simpld", [kb], "%s e. _om" % SBK), c.st("simprd", [kb], "( K +o %s ) = %s" % (SBK, fJ))
    cv = Ctx(p, (c.t, "v e. _om"))
    ch = [c.H, cv.H]
    L = lambda lab, s: up(p, lab, s, ch)
    sv = cv.get("v e. _om")
    A = Arith(p, cv, {SBK: L(sB, "%s e. _om" % SBK), "R": L(sR, "R e. _om"), "J": L(sJ, "J e. _om"), "v": sv, "K": L(sK, "K e. _om")})
    SV = "( %s +o v )" % SBK
    # ZLn ( fJ ) at SBK + v is ZLn ( K ) at v
    zs = c.st("syl2anc", [sK, sB, p.st("kzlsh", [], "( ( K e. _om /\\ %s e. _om ) -> A. w e. _om ( %s ` ( w +o %s ) ) = ( %s ` w ) )" % (SBK, ZLn("( K +o %s )" % SBK), SBK, ZLn("K")))],
              "A. w e. _om ( %s ` ( w +o %s ) ) = ( %s ` w )" % (ZLn("( K +o %s )" % SBK), SBK, ZLn("K")))
    zv = rsp_at(p, cv, "w", "v", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (ZLn("( K +o %s )" % SBK), w, SBK, ZLn("K"), w), L(zs, "A. w e. _om ( %s ` ( w +o %s ) ) = ( %s ` w )" % (ZLn("( K +o %s )" % SBK), SBK, ZLn("K"))), sv)
    z1, Z1 = rw(p, cv, zv, "( %s ` ( v +o %s ) ) = ( %s ` v )" % (ZLn("( K +o %s )" % SBK), SBK, ZLn("K")), L(kbf, "( K +o %s ) = %s" % (SBK, fJ)), "( K +o %s )" % SBK, fJ)
    z2, Z2 = rw(p, cv, z1, Z1, A.eq("( v +o %s )" % SBK, SV), "( v +o %s )" % SBK, SV)
    assert Z2 == "( %s ` %s ) = ( %s ` v )" % (ZLn(fJ), SV, ZLn("K"))
    svO = A.mem(SV)
    w1v = rsp_at(p, cv, "y", SV, "_om", W1b, L(w1, W1), svO)
    # v e. K <-> SBK + v e. fJ
    ob = cv.st("syl3anc", [sv, L(sK, "K e. _om"), L(sB, "%s e. _om" % SBK), p.st("nnaord", [], "( ( v e. _om /\\ K e. _om /\\ %s e. _om ) -> ( v e. K <-> %s e. ( %s +o K ) ) )" % (SBK, SV, SBK))],
               "( v e. K <-> %s e. ( %s +o K ) )" % (SV, SBK))
    ob2, OB2 = rw(p, cv, ob, "( v e. K <-> %s e. ( %s +o K ) )" % (SV, SBK), cv.st("eqtrd", [A.eq("( %s +o K )" % SBK, "( K +o %s )" % SBK), L(kbf, "( K +o %s ) = %s" % (SBK, fJ))], "( %s +o K ) = %s" % (SBK, fJ)), "( %s +o K )" % SBK, fJ)
    assert OB2 == "( v e. K <-> %s e. %s )" % (SV, fJ)
    YLv = lambda x: "( %s ` %s )" % (YL, x)
    fvYL = lambda cc, x, xl: cc.st("syl", [xl, p.st("fvmpt", [p.st("!cong", [], "( w = %s -> ( H ` ( %s +o w ) ) = ( H ` ( %s +o %s ) ) )" % (x, LL, LL, x)), p.st("eqid", [], "%s = %s" % (YL, YL)),
                                                         p.st("fvex", [], "( H ` ( %s +o %s ) ) e. _V" % (LL, x))], "( %s e. _om -> %s = ( H ` ( %s +o %s ) ) )" % (x, YLv(x), LL, x))],
                                  "%s = ( H ` ( %s +o %s ) )" % (YLv(x), LL, x))
    TGT = "( %s ` %s ) = ( %s ` v )" % (YL, IFK("v"), ZLn("K"))
    # v e. K
    c1 = Ctx(p, (cv.t, "v e. K"))
    ch1 = [c.H, cv.H, c1.H]
    L1 = lambda lab, s: up(p, lab, s, [cv.H, c1.H])
    vK = c1.get("v e. K")
    A1 = Arith(p, c1, {SBK: up(p, sB, "%s e. _om" % SBK, ch1), "R": up(p, sR, "R e. _om", ch1), "v": L1(sv, "v e. _om")})
    i1 = c1.st("iftrued", [vK], "%s = v" % IFK("v"))
    f1 = c1.st("eqtrd", [c1.st("fveq2d", [i1], "%s = %s" % (YLv(IFK("v")), YLv("v"))), fvYL(c1, "v", L1(sv, "v e. _om"))], "%s = ( H ` ( %s +o v ) )" % (YLv(IFK("v")), LL))
    RV = "( R +o %s )" % SV
    a1 = c1.st("fveq2d", [A1.eq("( %s +o v )" % LL, RV)], "( H ` ( %s +o v ) ) = ( H ` %s )" % (LL, RV))
    h1 = rsp_at(p, c1, "y", SV, "_om", lambda y: "( H ` ( R +o %s ) ) = ( W ` %s )" % (y, y), up(p, hsh, HSH, ch1), A1.mem(SV))
    inF = c1.st("mpbid", [vK, L1(ob2, OB2)], "%s e. %s" % (SV, fJ))
    IFS = "if ( %s e. %s , %s , ( suc J +o %s ) )" % (SV, fJ, SV, SV)
    ws1 = c1.st("fveq2d", [c1.st("iftrued", [inF], "%s = %s" % (IFS, SV))], "( W ` %s ) = ( W ` %s )" % (IFS, SV))
    w1s = c1.st("eqtr3d", [ws1, L1(w1v, W1b(SV))], "( W ` %s ) = ( %s ` %s )" % (SV, ZLn(fJ), SV))
    g1 = c1.st("eqtrd", [c1.st("eqtrd", [c1.st("eqtrd", [c1.st("eqtrd", [f1, a1], "%s = ( H ` %s )" % (YLv(IFK("v")), RV)), h1], "%s = ( W ` %s )" % (YLv(IFK("v")), SV)), w1s],
                                         "%s = ( %s ` %s )" % (YLv(IFK("v")), ZLn(fJ), SV)), L1(z2, Z2)], TGT)
    # -. v e. K
    c2 = Ctx(p, (cv.t, "-. v e. K"))
    ch2 = [c.H, cv.H, c2.H]
    L2 = lambda lab, s: up(p, lab, s, [cv.H, c2.H])
    nvK = c2.get("-. v e. K")
    A2 = Arith(p, c2, {SBK: up(p, sB, "%s e. _om" % SBK, ch2), "R": up(p, sR, "R e. _om", ch2), "J": up(p, sJ, "J e. _om", ch2), "v": L2(sv, "v e. _om")})
    JV = "( suc J +o v )"
    i2 = c2.st("iffalsed", [nvK], "%s = %s" % (IFK("v"), JV))
    f2 = c2.st("eqtrd", [c2.st("fveq2d", [i2], "%s = %s" % (YLv(IFK("v")), YLv(JV))), fvYL(c2, JV, A2.mem(JV))], "%s = ( H ` ( %s +o %s ) )" % (YLv(IFK("v")), LL, JV))
    JS = "( suc J +o %s )" % SV
    RJ = "( R +o %s )" % JS
    a2 = c2.st("fveq2d", [A2.eq("( %s +o %s )" % (LL, JV), RJ)], "( H ` ( %s +o %s ) ) = ( H ` %s )" % (LL, JV, RJ))
    h2 = rsp_at(p, c2, "y", JS, "_om", lambda y: "( H ` ( R +o %s ) ) = ( W ` %s )" % (y, y), up(p, hsh, HSH, ch2), A2.mem(JS))
    nF = c2.st("mtbid", [nvK, L2(ob2, OB2)], "-. %s e. %s" % (SV, fJ))
    ws2 = c2.st("fveq2d", [c2.st("iffalsed", [nF], "%s = %s" % (IFS, JS))], "( W ` %s ) = ( W ` %s )" % (IFS, JS))
    w2s = c2.st("eqtr3d", [ws2, L2(w1v, W1b(SV))], "( W ` %s ) = ( %s ` %s )" % (JS, ZLn(fJ), SV))
    g2 = c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [f2, a2], "%s = ( H ` %s )" % (YLv(IFK("v")), RJ)), h2], "%s = ( W ` %s )" % (YLv(IFK("v")), JS)), w2s],
                                         "%s = ( %s ` %s )" % (YLv(IFK("v")), ZLn(fJ), SV)), L2(z2, Z2)], TGT)
    gv = p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (cv.H, TGT))
    p.st("mpteq2dva", [gv], "( %s -> %s )" % (c.H, KIHB_C))
    p.done()


# ------------------------------------------------------------------ the induction hypothesis's domain
from k16a import BD, DM, LIFT, INSL
from k16b import Cs, Pp, USp, KLO, Lj
from k24n import dmK, NYK, BK as B1f
import k27h as H
CJ = Cs("J")
NJ = "( %s +o %s )" % (Pp, fJ)
BCP = BD(CJ, Pp)
DMK, NYKK, B1 = dmK("K"), NYK("K"), B1f("K")
assert DMK == DM(BCP, "K")
INSD = INSL(DMK, USp)
DMLK = H.DML("J", "K")
LIFTD = LIFT(INSD, "suc J", "K")
BKK = H.BK("J", "K", "R")
assert BKK == LIFT(DMLK, LL, "(/)")
NYm = H.NY("J", "K", "R", "m'")
NPIn = lambda x: "|^| { n e. _om | -. ( 1st ` ( ( KBd ` %s ) ` n ) ) = 5o }" % x
BDBK = LIFT(LIFT(INSL(B1, USp), "suc J", "( K +o %s )" % NYKK), LL, NYKK)
KBKD_H = (("%s e. _om" % Pp, "J e. _om", "%s e. KEx" % CJ), ("%s e. _om" % fJ, KPS(CJ, NJ), "K e. %s" % fJ), ("R e. _om", ("%s e. KEx" % DMK, "%s e. _om" % NYKK, KPS(DMK, NYKK))))
LJJ = Lj("J")
BDL = LIFT(INSL(B1, USp), "suc J", "( K +o %s )" % NYKK)
KBKD_C3 = "( ( %s e. KEx /\\ %s ) /\\ ( %s /\\ %s = %s ) /\\ -. ( 1st ` %s ) = 5o )" % (LJJ, KPS(LJJ, fJ), KPS(DMLK, NYKK), BD(DMLK, NYKK), BDL, B1)
KBKD_C = "( ( %s = %s /\\ %s = %s ) /\\ ( %s = %s /\\ %s e. KEx /\\ %s ) /\\ %s )" % (DMLK, LIFTD, NYm, NYKK, BD(BKK, NYKK), BDBK, BKK, KPS(BKK, NYKK), KBKD_C3)


def gen_kbkdom():
    p = P("kbkdom", "The domain of a recursive field among a minor premise's binders is the "
          "field's domain at the recursor's levels lifted over the minor premises and the motive "
          "above the earlier fields; the induction hypothesis's binder count is the field "
          "domain's, and its body after them is the domain's body lifted twice.")
    c = Ctx(p, KBKD_H)
    g = c.get
    sP, sJ, cK, sF, kpC, kF = g("%s e. _om" % Pp), g("J e. _om"), g("%s e. KEx" % CJ), g("%s e. _om" % fJ), g(KPS(CJ, NJ)), g("K e. %s" % fJ)
    sR, dK, nY, kpD = g("R e. _om"), g("%s e. KEx" % DMK), g("%s e. _om" % NYKK), g(KPS(DMK, NYKK))
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    sK = c.st("syl2anc", [kF, sF, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    sj = c.st("syl", [sJ, p.st("peano2", [], "( J e. _om -> suc J e. _om )")], "suc J e. _om")
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    ss = c.st("syl2anc", [sP, sF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, NJ))], "%s C_ %s" % (Pp, NJ))
    kpP = c.st("mpd", [kpC, c.st("syl", [ss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NJ, KPS(CJ, NJ), KPS(CJ, Pp)))], "( %s -> %s )" % (KPS(CJ, NJ), KPS(CJ, Pp)))], KPS(CJ, Pp))
    Cp = INSL(CJ, USp)
    bcp = c.st("syl2anc", [c.st("3jca", [cK, sP, kpP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, Pp, KPS(CJ, Pp))), us,
                           p.st("kbdinsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s = %s )" % (CJ, Pp, KPS(CJ, Pp), USp, KLO, BD(Cp, Pp), INSL(BCP, USp)))],
               "%s = %s" % (BD(Cp, Pp), INSL(BCP, USp)))
    bK = c.st("syl3anc", [cK, sP, kpP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CJ, Pp, KPS(CJ, Pp), BCP))], "%s e. KEx" % BCP)
    kpb = c.st("syl2anc", [c.st("jca", [cK, kpC], "( %s e. KEx /\\ %s )" % (CJ, KPS(CJ, NJ))), c.st("jca", [sP, sF], "( %s e. _om /\\ %s e. _om )" % (Pp, fJ)),
                           p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (CJ, KPS(CJ, NJ), Pp, fJ, KPS(BCP, fJ)))], KPS(BCP, fJ))
    IB = INSL(BCP, USp)
    KI1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (IB, KPS(IB, fJ), fJ, DM(IB, "k"), INSL(DM(BCP, "k"), USp), BD(IB, fJ), INSL(BD(BCP, fJ), USp))
    ki1 = c.st("syl2anc", [c.st("3jca", [bK, sF, kpb], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BCP, fJ, KPS(BCP, fJ))), us,
                           p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (BCP, fJ, KPS(BCP, fJ), USp, KLO, KI1))], KI1)
    ibK, kpIB = c.st("simp1d", [ki1], "%s e. KEx" % IB), c.st("simp2d", [ki1], KPS(IB, fJ))
    dmIB = c.st("simpld", [c.st("simp3d", [ki1], "( A. k e. %s %s = %s /\\ %s = %s )" % (fJ, DM(IB, "k"), INSL(DM(BCP, "k"), USp), BD(IB, fJ), INSL(BD(BCP, fJ), USp)))],
                "A. k e. %s %s = %s" % (fJ, DM(IB, "k"), INSL(DM(BCP, "k"), USp)))
    L0 = LIFT(IB, "suc J", "(/)")
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (L0, KPS(L0, fJ), fJ, DM(L0, "k"), LIFT(DM(IB, "k"), "suc J", "( (/) +o k )"), BD(L0, fJ), LIFT(BD(IB, fJ), "suc J", "( (/) +o %s )" % fJ))
    kl = c.st("syl2anc", [c.st("3jca", [ibK, sF, kpIB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (IB, fJ, KPS(IB, fJ))), c.st("jca", [sj, z0], "( suc J e. _om /\\ (/) e. _om )"),
                          p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( suc J e. _om /\\ (/) e. _om ) ) -> %s )" % (IB, fJ, KPS(IB, fJ), KL))], KL)
    dmL = c.st("simpld", [c.st("simp3d", [kl], "( A. k e. %s %s = %s /\\ %s = %s )" % (fJ, DM(L0, "k"), LIFT(DM(IB, "k"), "suc J", "( (/) +o k )"), BD(L0, fJ), LIFT(BD(IB, fJ), "suc J", "( (/) +o %s )" % fJ)))],
               "A. k e. %s %s = %s" % (fJ, DM(L0, "k"), LIFT(DM(IB, "k"), "suc J", "( (/) +o k )")))
    d1 = rsp_at(p, c, "k", "K", fJ, lambda k: "%s = %s" % (DM(L0, k), LIFT(DM(IB, k), "suc J", "( (/) +o %s )" % k)), dmL, kF)
    d2 = rsp_at(p, c, "k", "K", fJ, lambda k: "%s = %s" % (DM(IB, k), INSL(DM(BCP, k), USp)), dmIB, kF)
    k0 = c.st("syl", [sK, p.st("nna0r", [], "( K e. _om -> ( (/) +o K ) = K )")], "( (/) +o K ) = K")
    e1, E1 = rw(p, c, d1, "%s = %s" % (DM(L0, "K"), LIFT(DM(IB, "K"), "suc J", "( (/) +o K )")), d2, DM(IB, "K"), INSD)
    e2, E2 = rw(p, c, e1, E1, k0, "( (/) +o K )", "K")
    assert E2 == "%s = %s" % (DM(L0, "K"), LIFTD), E2
    lj = c.st("syl", [bcp, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BD(Cp, Pp), IB, DMLK, DM(L0, "K")))], "%s = %s" % (DMLK, DM(L0, "K")))
    assert Lj("J") == LIFT(BD(Cp, Pp), "suc J", "(/)")
    dml = c.st("eqtrd", [lj, e2], "%s = %s" % (DMLK, LIFTD))
    # the domain at the recursor's levels and its lift
    KI2 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (INSD, KPS(INSD, NYKK), NYKK, DM(INSD, "k"), INSL(DM(DMK, "k"), USp), BD(INSD, NYKK), INSL(B1, USp))
    ki2 = c.st("syl2anc", [c.st("3jca", [dK, nY, kpD], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DMK, NYKK, KPS(DMK, NYKK))), us,
                           p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (DMK, NYKK, KPS(DMK, NYKK), USp, KLO, KI2))], KI2)
    idK, kpID = c.st("simp1d", [ki2], "%s e. KEx" % INSD), c.st("simp2d", [ki2], KPS(INSD, NYKK))
    bdID = c.st("simprd", [c.st("simp3d", [ki2], "( A. k e. %s %s = %s /\\ %s = %s )" % (NYKK, DM(INSD, "k"), INSL(DM(DMK, "k"), USp), BD(INSD, NYKK), INSL(B1, USp)))], "%s = %s" % (BD(INSD, NYKK), INSL(B1, USp)))
    KL2 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LIFTD, KPS(LIFTD, NYKK), NYKK, DM(LIFTD, "k"), LIFT(DM(INSD, "k"), "suc J", "( K +o k )"), BD(LIFTD, NYKK), LIFT(BD(INSD, NYKK), "suc J", "( K +o %s )" % NYKK))
    kl2 = c.st("syl2anc", [c.st("3jca", [idK, nY, kpID], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (INSD, NYKK, KPS(INSD, NYKK))), c.st("jca", [sj, sK], "( suc J e. _om /\\ K e. _om )"),
                           p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( suc J e. _om /\\ K e. _om ) ) -> %s )" % (INSD, NYKK, KPS(INSD, NYKK), KL2))], KL2)
    ldK, kpLD = c.st("simp1d", [kl2], "%s e. KEx" % LIFTD), c.st("simp2d", [kl2], KPS(LIFTD, NYKK))
    bdLD = c.st("simprd", [c.st("simp3d", [kl2], "( A. k e. %s %s = %s /\\ %s = %s )" % (NYKK, DM(LIFTD, "k"), LIFT(DM(INSD, "k"), "suc J", "( K +o k )"), BD(LIFTD, NYKK), LIFT(BD(INSD, NYKK), "suc J", "( K +o %s )" % NYKK)))],
                "%s = %s" % (BD(LIFTD, NYKK), LIFT(BD(INSD, NYKK), "suc J", "( K +o %s )" % NYKK)))
    bdLD2, BL2 = rw(p, c, bdLD, "%s = %s" % (BD(LIFTD, NYKK), LIFT(BD(INSD, NYKK), "suc J", "( K +o %s )" % NYKK)), bdID, BD(INSD, NYKK), INSL(B1, USp))
    # the induction hypothesis's domain: BK = LIFT ( LIFTD , LL , (/) )
    sB = c.st("simpld", [c.st("syl2anc", [sF, kF, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (fJ, fJ, SBK, SBK, fJ))],
                              "( %s e. _om /\\ ( K +o %s ) = %s )" % (SBK, SBK, fJ))], "%s e. _om" % SBK)
    lO = c.st("syl2anc", [sB, sR, p.st("nnacl", [], "( ( %s e. _om /\\ R e. _om ) -> %s e. _om )" % (SBK, LL))], "%s e. _om" % LL)
    BKL = LIFT(LIFTD, LL, "(/)")
    bk = c.st("syl", [dml, p.st("!cong", [], "( %s = %s -> %s = %s )" % (DMLK, LIFTD, BKK, BKL))], "%s = %s" % (BKK, BKL))
    KB3 = "%s = %s" % (BD(BKL, NYKK), LIFT(BD(LIFTD, NYKK), LL, "( (/) +o %s )" % NYKK))
    kb3 = c.st("syl2anc", [c.st("3jca", [ldK, nY, kpLD], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (LIFTD, NYKK, KPS(LIFTD, NYKK))), c.st("jca", [lO, z0], "( %s e. _om /\\ (/) e. _om )" % LL),
                           p.st("kbdlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. _om /\\ (/) e. _om ) ) -> %s )" % (LIFTD, NYKK, KPS(LIFTD, NYKK), LL, KB3))], KB3)
    n0 = c.st("syl", [nY, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (NYKK, NYKK, NYKK))], "( (/) +o %s ) = %s" % (NYKK, NYKK))
    kb4, KB4 = rw(p, c, kb3, KB3, n0, "( (/) +o %s )" % NYKK, NYKK)
    kb5, KB5 = rw(p, c, kb4, KB4, bdLD2, BD(LIFTD, NYKK), LIFT(INSL(B1, USp), "suc J", "( K +o %s )" % NYKK))
    kb6, KB6 = rw(p, c, kb5, KB5, c.st("eqcomd", [bk], "%s = %s" % (BKL, BKK)), BKL, BKK)
    assert KB6 == "%s = %s" % (BD(BKK, NYKK), BDBK), KB6
    # the binder count
    NPm = "|^| { m' e. _om | -. ( 1st ` ( ( KBd ` %s ) ` m' ) ) = 5o }" % BKK
    assert NYm == NPm
    cb = c.st("a1i", [p.st("knpicbv", [], "%s = %s" % (NPm, NPIn(BKK)))], "%s = %s" % (NPm, NPIn(BKK)))
    cb2 = c.st("eqtrd", [cb, c.st("syl", [bk, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BKK, BKL, NPIn(BKK), NPIn(BKL)))], "%s = %s" % (NPIn(BKK), NPIn(BKL)))], "%s = %s" % (NPm, NPIn(BKL)))
    n1 = c.st("syl12anc", [ldK, lO, z0, p.st("knpilift", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ (/) e. _om ) ) -> %s = %s )" % (LIFTD, LL, NPIn(BKL), NPIn(LIFTD)))], "%s = %s" % (NPIn(BKL), NPIn(LIFTD)))
    n2 = c.st("syl12anc", [idK, sj, sK, p.st("knpilift", [], "( ( %s e. KEx /\\ ( suc J e. _om /\\ K e. _om ) ) -> %s = %s )" % (INSD, NPIn(LIFTD), NPIn(INSD)))], "%s = %s" % (NPIn(LIFTD), NPIn(INSD)))
    n3 = c.st("syl2anc", [dK, us, p.st("knpiinsl", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s = %s )" % (DMK, USp, KLO, NPIn(INSD), NPIn(DMK)))], "%s = %s" % (NPIn(INSD), NPIn(DMK)))
    nv = c.st("syl", [c.st("elexd", [dK], "%s e. _V" % DMK), p.st("knyval", [], "( %s e. _V -> %s = ( _om i^i %s ) )" % (DMK, NYKK, NPIn(DMK)))], "%s = ( _om i^i %s )" % (NYKK, NPIn(DMK)))
    pe = c.st("syl", [dK, p.st("knpiexn", [], "( %s e. KEx -> ( %s e. _om /\\ A. k e. %s ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o /\\ -. ( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o ) )" % (DMK, NPIn(DMK), NPIn(DMK), DMK, DMK, NPIn(DMK)))],
              "( %s e. _om /\\ A. k e. %s ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o /\\ -. ( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o )" % (NPIn(DMK), NPIn(DMK), DMK, DMK, NPIn(DMK)))
    po = c.st("simp1d", [pe], "%s e. _om" % NPIn(DMK))
    pss = c.st("syl2anc", [c.st("a1i", [p.st("ordom", [], "Ord _om")], "Ord _om"), po, p.st("ordelss", [], "( ( Ord _om /\\ %s e. _om ) -> %s C_ _om )" % (NPIn(DMK), NPIn(DMK)))], "%s C_ _om" % NPIn(DMK))
    pin = c.st("sylib", [pss, p.st("sseqin2", [], "( %s C_ _om <-> ( _om i^i %s ) = %s )" % (NPIn(DMK), NPIn(DMK), NPIn(DMK)))], "( _om i^i %s ) = %s" % (NPIn(DMK), NPIn(DMK)))
    ny = c.st("eqtr4d", [c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [cb2, n1], "%s = %s" % (NPm, NPIn(LIFTD))), n2], "%s = %s" % (NPm, NPIn(INSD))), n3], "%s = %s" % (NPm, NPIn(DMK))),
                         c.st("eqtrd", [nv, pin], "%s = %s" % (NYKK, NPIn(DMK)))], "%s = %s" % (NPm, NYKK))
    KL3 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (BKL, KPS(BKL, NYKK), NYKK, DM(BKL, "k"), LIFT(DM(LIFTD, "k"), LL, "( (/) +o k )"), BD(BKL, NYKK), LIFT(BD(LIFTD, NYKK), LL, "( (/) +o %s )" % NYKK))
    kl3 = c.st("syl2anc", [c.st("3jca", [ldK, nY, kpLD], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (LIFTD, NYKK, KPS(LIFTD, NYKK))), c.st("jca", [lO, z0], "( %s e. _om /\\ (/) e. _om )" % LL),
                           p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. _om /\\ (/) e. _om ) ) -> %s )" % (LIFTD, NYKK, KPS(LIFTD, NYKK), LL, KL3))], KL3)
    bkK, _ = rw(p, c, c.st("simp1d", [kl3], "%s e. KEx" % BKL), "%s e. KEx" % BKL, c.st("eqcomd", [bk], "%s = %s" % (BKL, BKK)), BKL, BKK)
    kpBK, _ = rw(p, c, c.st("simp2d", [kl3], KPS(BKL, NYKK)), KPS(BKL, NYKK), c.st("eqcomd", [bk], "%s = %s" % (BKL, BKK)), BKL, BKK)
    l0K, kpL0 = c.st("simp1d", [kl], "%s e. KEx" % L0), c.st("simp2d", [kl], KPS(L0, fJ))
    ljl = c.st("syl", [bcp, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BD(Cp, Pp), IB, LJJ, L0))], "%s = %s" % (LJJ, L0))
    ljK, _ = rw(p, c, l0K, "%s e. KEx" % L0, c.st("eqcomd", [ljl], "%s = %s" % (L0, LJJ)), L0, LJJ)
    kpLJ, _ = rw(p, c, kpL0, KPS(L0, fJ), c.st("eqcomd", [ljl], "%s = %s" % (L0, LJJ)), L0, LJJ)
    dmlr = c.st("eqcomd", [dml], "%s = %s" % (LIFTD, DMLK))
    kpDL, _ = rw(p, c, kpLD, KPS(LIFTD, NYKK), dmlr, LIFTD, DMLK)
    bdDL, BDDL = rw(p, c, bdLD2, BL2, dmlr, LIFTD, DMLK)
    assert BDDL == "%s = %s" % (BD(DMLK, NYKK), BDL), BDDL
    nyp = c.st("eqtrd", [nv, pin], "%s = %s" % (NYKK, NPIn(DMK)))
    np5, NP5 = rw(p, c, c.st("simp3d", [pe], "-. ( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (DMK, NPIn(DMK))), "-. ( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (DMK, NPIn(DMK)),
                  c.st("eqcomd", [nyp], "%s = %s" % (NPIn(DMK), NYKK)), NPIn(DMK), NYKK)
    assert NP5 == "-. ( 1st ` %s ) = 5o" % B1, NP5
    c3 = c.st("3jca", [c.st("jca", [ljK, kpLJ], "( %s e. KEx /\\ %s )" % (LJJ, KPS(LJJ, fJ))), c.st("jca", [kpDL, bdDL], "( %s /\\ %s = %s )" % (KPS(DMLK, NYKK), BD(DMLK, NYKK), BDL)), np5], KBKD_C3)
    c.st("3jca", [c.st("jca", [dml, ny], "( %s = %s /\\ %s = %s )" % (DMLK, LIFTD, NYm, NYKK)), c.st("3jca", [kb6, bkK, kpBK], "( %s = %s /\\ %s e. KEx /\\ %s )" % (BD(BKK, NYKK), BDBK, BKK, KPS(BKK, NYKK))), c3], KBKD_C)
    p.done()


KAWE = lambda n: "( R e. %s -> ( KAw ` <. (/) , <. %s , R >. >. ) = (/) )" % (D2, n)


def gen_kawe():
    p = P("kawe", "The empty set applied to any number of arguments is empty.")
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, KAWE("m"), KAWE(v))) for v in ("(/)", "n", "suc n", "N")]
    base = p.st("mpan", [p.st("0ex", [], "(/) e. _V"), p.st("kaw0", [], "( ( (/) e. _V /\\ R e. %s ) -> ( KAw ` <. (/) , <. (/) , R >. >. ) = (/) )" % D2)], KAWE("(/)"))
    c = Ctx(p, (("n e. _om", KAWE("n")), "R e. %s" % D2))
    sn, ih, sR = c.get("n e. _om"), c.get(KAWE("n")), c.get("R e. %s" % D2)
    IM = "( (/) \" { ( R ` n ) } )"
    ks = c.st("syl3anc", [c.st("a1i", [p.st("0ex", [], "(/) e. _V")], "(/) e. _V"), sn, sR,
                          p.st("kawsuc", [], "( ( (/) e. _V /\\ n e. _om /\\ R e. %s ) -> ( KAw ` <. (/) , <. suc n , R >. >. ) = ( KAw ` <. %s , <. n , R >. >. ) )" % (D2, IM))],
              "( KAw ` <. (/) , <. suc n , R >. >. ) = ( KAw ` <. %s , <. n , R >. >. )" % IM)
    im = p.st("0ima", [], "%s = (/)" % IM)
    k2 = c.st("a1i", [p.st("ax-mp", [im, p.st("!cong", [], "( %s = (/) -> ( KAw ` <. %s , <. n , R >. >. ) = ( KAw ` <. (/) , <. n , R >. >. ) )" % (IM, IM))],
                            "( KAw ` <. %s , <. n , R >. >. ) = ( KAw ` <. (/) , <. n , R >. >. )" % IM)], "( KAw ` <. %s , <. n , R >. >. ) = ( KAw ` <. (/) , <. n , R >. >. )" % IM)
    i2 = c.st("mpd", [sR, ih], "( KAw ` <. (/) , <. n , R >. >. ) = (/)")
    g = c.st("eqtrd", [c.st("eqtrd", [ks, k2], "( KAw ` <. (/) , <. suc n , R >. >. ) = ( KAw ` <. (/) , <. n , R >. >. )"), i2], "( KAw ` <. (/) , <. suc n , R >. >. ) = (/)")
    s1 = p.st("ex", [g], "( ( n e. _om /\\ %s ) -> %s )" % (KAWE("n"), KAWE("suc n")))
    stp = p.st("ex", [s1], "( n e. _om -> ( %s -> %s ) )" % (KAWE("n"), KAWE("suc n")))
    fin = p.st("finds", f + [base, stp], "( N e. _om -> %s )" % KAWE("N"))
    p.st("imp", [fin], "( ( N e. _om /\\ R e. %s ) -> ( KAw ` <. (/) , <. N , R >. >. ) = (/) )" % D2)
    p.done()


if __name__ == "__main__":
    gen_kihbase()
    gen_kawe()
    gen_kbkdom()
    open("k28j.msrc", "w").write("\n".join(kh.L) + "\n")
