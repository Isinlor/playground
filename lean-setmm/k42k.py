#!/usr/bin/env python3
"""Step 4c, M4 (k42, tenth part), ported from k28k: a field whose domain
mentions a former of the block is recursive ( kmnrrp ; the names of the
formers ` NMS ` of ` KMrp ` and the names ` NS ` of ` KMrt ` differ only in a
bound variable), the induction hypothesis of a recursive field as an
expression ( kmihk : k41c's ` kmihex ` , whose index count and motive offset
are those of the field's target, ` kmtgih ` ), its value at the children's
values ( kmihv , from ` kmihq ` ) and the valuation of the induction
hypotheses' binders ( kmihall , from k42f's ` kmias ` ).  Writes k42k.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, KI, up, trep, rw
from k13c import ral_intro, rsp_at
from k15d import KIg
from k16a import BD, DM, LIFT, INSL, RS
from k16b import KLO
from k24a import KXT, SH, KSB, ROOT, NY
from k40a import mpr, MRX as RX, MCX as CX, MRP as RP, MLB as LB, DM as DM3
from k40c import G3, G3R, g3_at
from k41h import Pp, Mm, NF, USp, MOFF
from k42h import dmK, NYK, BK as B1f, SPKb, TYKb, TGk, target_facts
from k24n import xtsh2
import k42c as k28c
from k42c import BL, RPJ, UTt, CJ, fJ, BJ, PF, KCHILD_H, KCHILD_C, Aa, Qq, NN, PAR
import k42d as k28d
from k42d import KZL_CTX, ZLn, XTh, XTy, RBy, HB1p, HCODp, SPKp, TYKp, HF, INV, KIAk, CHFb, PRs, BRX, CLn
import k41h as H
from k42g import (SBK, LL, YL, IFK, Y2, HSH, W1b, W1, KIHB_H, KIHB_C, KBKD_H, KBKD_C, DMK, NYKK, B1, INSD, LIFTD, BKK, NYm, BDBK, DMLK)
from k42i import TGIH, KMTG_H, KMTG_C
from k42j import SGGs, SGEQ, MOTVg, HG, W2, Q3, CODm, KIHQ_H, KIHQ_C, DDs, fd2, xtshr, TGK_, MOK
from karith import Arith
import k42f as k28i
from k42a import SQd, IHd, RRd as RRd_
from k41b import MK, XK

Dq = mpr("D")
NFJ = "( %s +o J )" % NF


FQb = lambda v: "( %s e. %s |-> ( G \" { <. K , ( %s KTu %s ) >. } ) )" % (v, D2, v, NYKK)


FQ = FQb("q")


IHMK = H.IHm("J", "K", "R")


H3 = "<. s , <. H , U >. >."


KCUV = lambda F: "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. H , U >. >. >. >. )" % (IHMK, NYm, F)


KIHV_H = (KZL_CTX, (("s e. %s" % D1, SGEQ, HG), ("W e. %s" % D2, W1, W2), ("K e. %s" % RPJ, "K e. %s" % fJ, "G e. LW")), (("R e. _om", "H e. %s" % D2, HSH), "%s e. _om" % NF))


KIHV_C = "%s e. ( %s i^i LW )" % (KCUV(FQ), KI(IHMK, H3))


KIHK_H = (KZL_CTX, ("K e. %s" % RPJ, "K e. %s" % fJ), ("R e. _om", "%s e. _om" % NF))


def gen_kmihk():
    from k41c import KIHEX_H, KIHEX_C
    from k42g import KBKD_C3, LJJ, BDL
    p = P("kmihk", "The induction hypothesis of a recursive field in the step of the recursor's value "
          "is an expression whose first binder types are those of the lifted field domain, with "
          "the motive at the codomain's arguments as its body ( ` kihex ` at the field's domain).")
    c = Ctx(p, KIHK_H)
    g = c.get
    sS, sT, sU, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("J e. %s" % Mm)
    g3, g3r, mO = g(G3), g(G3R), g("%s e. _om" % Mm)
    sP = g("%s e. _om" % Pp)
    spk = g(SPKp)
    kR, kF = g("K e. %s" % RPJ), g("K e. %s" % fJ)
    tf = target_facts(p, c, "K", kR)
    sQ, tgl = tf["%s e. _om" % Qq], tf["%s e. %s" % (TGK_, NF)]
    sR = g("R e. _om")
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    sJ = c.st("syl2anc", [jM, mO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    sK = c.st("syl2anc", [kF, fO, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    sj = c.st("syl2anc", [g("%s e. _om" % NF), sJ, p.st("nnacl", [], "( ( %s e. _om /\\ J e. _om ) -> %s e. _om )" % (NF, NFJ))], "%s e. _om" % NFJ)
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, k), NY(DM3("D", o, k)), KPS(DM3("D", o, k), NY(DM3("D", o, k)), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (RP("D", o), G3Rb(o, "k")), g3r, jM)
    gK = rsp_at(p, c, "k", "K", RPJ, lambda k: G3Rb("J", k), gJ, kR)
    dK, nY, kpd = c.st("simp1d", [gK], "%s e. KEx" % DMK), c.st("simp2d", [gK], "%s e. _om" % NYKK), c.st("simp3d", [gK], KPS(DMK, NYKK, "j"))
    kpdk = c.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DMK, DMK))],
                                    "( %s <-> %s )" % (KPS(DMK, NYKK, "j"), KPS(DMK, NYKK)))], KPS(DMK, NYKK))
    kb = kasm.apply(p, c, "kmbkdom", KBKD_H, KBKD_C, {"J e. _om": sJ, "%s e. _om" % fJ: fO, "%s e. KEx" % DMK: dK, "%s e. _om" % NYKK: nY, KPS(DMK, NYKK): kpdk})
    kb3 = c.st("simp3d", [kb], KBKD_C3)
    kb31 = c.st("simp1d", [kb3], "( %s e. KEx /\\ %s )" % (LJJ, KPS(LJJ, fJ)))
    kb32 = c.st("simp2d", [kb3], "( %s /\\ %s = %s )" % (KPS(DMLK, NYKK), BD(DMLK, NYKK), BDL))
    np5 = c.st("simp3d", [kb3], "-. ( 1st ` %s ) = 5o" % B1)
    ljK, kpLJ = c.st("simpld", [kb31], "%s e. KEx" % LJJ), c.st("simprd", [kb31], KPS(LJJ, fJ))
    kpDL, bdDL = c.st("simpld", [kb32], KPS(DMLK, NYKK)), c.st("simprd", [kb32], "%s = %s" % (BD(DMLK, NYKK), BDL))
    b1K = c.st("syl3anc", [dK, nY, kpdk, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (DMK, NYKK, KPS(DMK, NYKK), B1))], "%s e. KEx" % B1)
    X1 = INSL(B1, USp)
    KN = "( K +o %s )" % NYKK
    knO = c.st("syl2anc", [sK, nY, p.st("nnacl", [], "( ( K e. _om /\\ %s e. _om ) -> %s e. _om )" % (NYKK, KN))], "%s e. _om" % KN)
    x1K = c.st("syl2anc", [b1K, us, p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (B1, USp, KLO, X1))], "%s e. KEx" % X1)
    LWO = "( LW ^m _om )"
    ul = c.st("a1i", [p.st("sseli", [p.st("kulvmap", [], "%s C_ %s" % (KLO, LWO))], "( %s e. %s -> %s e. %s )" % (USp, KLO, USp, LWO))], "( %s e. %s -> %s e. %s )" % (USp, KLO, USp, LWO))
    usl = c.st("mpd", [us, ul], "%s e. %s" % (USp, LWO))
    f1 = c.st("syl2anc", [c.st("jca", [sj, knO], "( ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om )" % KN), x1K,
                          p.st("kliftfst", [], "( ( ( ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om ) /\\ %s e. KEx ) -> ( 1st ` %s ) = ( 1st ` %s ) )" % (KN, X1, BDL, X1))], "( 1st ` %s ) = ( 1st ` %s )" % (BDL, X1))
    f2 = c.st("syl2anc", [usl, b1K, p.st("kinslfst", [], "( ( %s e. %s /\\ %s e. KEx ) -> ( 1st ` %s ) = ( 1st ` %s ) )" % (USp, LWO, B1, X1, B1))], "( 1st ` %s ) = ( 1st ` %s )" % (X1, B1))
    f0 = c.st("fveq2d", [bdDL], "( 1st ` %s ) = ( 1st ` %s )" % (BD(DMLK, NYKK), BDL))
    fe = c.st("eqtrd", [c.st("eqtrd", [f0, f1], "( 1st ` %s ) = ( 1st ` %s )" % (BD(DMLK, NYKK), X1)), f2], "( 1st ` %s ) = ( 1st ` %s )" % (BD(DMLK, NYKK), B1))
    nf = c.st("mtbird", [np5, c.st("syl", [fe, p.st("!cong", [], "( ( 1st ` %s ) = ( 1st ` %s ) -> ( ( 1st ` %s ) = 5o <-> ( 1st ` %s ) = 5o ) )" % (BD(DMLK, NYKK), B1, BD(DMLK, NYKK), B1))],
                                      "( ( 1st ` %s ) = 5o <-> ( 1st ` %s ) = 5o )" % (BD(DMLK, NYKK), B1))], "-. ( 1st ` %s ) = 5o" % BD(DMLK, NYKK))
    # the spine of the domain's body
    spK = rsp_at(p, c, "k", "K", RPJ, lambda k: SPKb(k), spk, kR)
    SPH = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, B1)
    sph = c.st("simplld", [spK], SPH)
    qN = c.st("syl2anc", [sQ, sP, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))
    SPQ = lambda x: "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (Qq, x)
    spq = c.st("mpd", [sph, c.st("syl", [qN, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Qq, NN, SPH, SPQ(B1)))], "( %s -> %s )" % (SPH, SPQ(B1)))], SPQ(B1))

    def spstep(lemma, pre, X0, Xn, f, x0K, sp0):
        BOD = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (Xn, o, Xn, o, f("( %s KAg %s )" % (X0, o)))
        CON = "( A. o e. %s %s /\\ ( %s KSp %s ) = %s )" % (Qq, BOD("o"), Xn, Qq, f("( %s KSp %s )" % (X0, Qq)))
        HYP = "( %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (pre[0], X0, Qq, SPQ(X0))
        k = c.st("syl2anc", [pre[1], c.st("3jca", [x0K, sQ, sp0], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (X0, Qq, SPQ(X0))), p.st(lemma, [], "( %s -> %s )" % (HYP, CON))], CON)
        al = c.st("simpld", [k], "A. o e. %s %s" % (Qq, BOD("o")))
        r = c.st("sylib", [al, p.st("r19.26", [], "( A. o e. %s %s <-> ( %s /\\ A. o e. %s ( %s KAg o ) = %s ) )" % (Qq, BOD("o"), SPQ(Xn), Qq, Xn, f("( %s KAg o )" % X0)))],
                 "( %s /\\ A. o e. %s ( %s KAg o ) = %s )" % (SPQ(Xn), Qq, Xn, f("( %s KAg o )" % X0)))
        return c.st("simpld", [r], SPQ(Xn))
    sp1 = spstep("kspis", ("%s e. %s" % (USp, KLO), us), B1, X1, lambda x: INSL(x, USp), b1K, spq)
    sp2 = spstep("kspls", ("( ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om )" % KN, c.st("jca", [sj, knO], "( ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om )" % KN)), X1, BDL, lambda x: LIFT(x, "( dom ( 1st ` D ) +o J )", KN), x1K, sp1)
    spD, _ = rw(p, c, sp2, SPQ(BDL), c.st("eqcomd", [bdDL], "%s = %s" % (BDL, BD(DMLK, NYKK))), BDL, BD(DMLK, NYKK))
    # the induction hypothesis as an expression (kihex)
    mE = {"E": "K", "N": NYKK}
    KH = tinst(KIHEX_H, mE)
    KC = tsub(KIHEX_C, mE)
    import k41c as k27d
    # the target of the induction hypothesis (with its binder count NYKK) is the field's target
    tgih = kasm.apply(p, c, "kmtgih", KMTG_H, KMTG_C, {"J e. _om": sJ, "%s e. _om" % fJ: fO, "%s e. KEx" % DMK: dK, "%s e. _om" % NYKK: nY, KPS(DMK, NYKK): kpdk,
                                                       SPKb("K"): spK, "%s e. _om" % Qq: sQ})
    ny = c.st("simprd", [c.st("simp1d", [kb], "( %s = %s /\\ %s = %s )" % (DMLK, LIFTD, NYm, NYKK))], "%s = %s" % (NYm, NYKK))
    TGNK = TGIH.replace(NYm, NYKK)
    tga = c.st("syl", [ny, p.st("!cong", [], "( %s = %s -> %s = %s )" % (NYm, NYKK, TGIH, TGNK))], "%s = %s" % (TGIH, TGNK))
    tgr = c.st("eqtr3d", [tgih, tga], "%s = %s" % (TGK_, TGNK))
    smk = c.st("syl2anc", [g("%s e. _om" % NF), tgl, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (NF, TGK_, NF, MOK, NF, NF, MOK, TGK_))],
               "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (MOK, NF, NF, MOK, TGK_))
    mkO = c.st("syl2anc", [c.st("simpld", [smk], "%s e. %s" % (MOK, NF)), g("%s e. _om" % NF), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (MOK, NF, NF, MOK))], "%s e. _om" % MOK)
    sQn, SQN = rw(p, c, sQ, "%s e. _om" % Qq, tgr, TGK_, TGNK)
    mOn, MON = rw(p, c, mkO, "%s e. _om" % MOK, tgr, TGK_, TGNK)
    spDn, SPDN = rw(p, c, spD, k27d.SPA(BD(DMLK, NYKK), Qq), tgr, TGK_, TGNK)
    facts = {"J e. _om": sJ, "%s e. KEx" % LJJ: ljK, "%s e. _om" % fJ: fO, KPS(LJJ, fJ): kpLJ, "%s e. _om" % NYKK: nY, KPS(DMLK, NYKK): kpDL,
             "-. %s" % k27d.FIVE(DMLK, NYKK): nf, SPDN: spDn, SQN: sQn, MON: mOn}
    miss = kasm.missing(c, KH, facts)
    assert not miss, miss
    ke = kasm.apply(p, c, "kmihex", KH, KC, facts)
    p.done()


def gen_kmihv():
    from k41c import KIHEX_H, KIHEX_C
    p = P("kmihv", "The value of the induction hypothesis of a recursive field, the iterated lambda over "
          "its binders of the children's values at the branches, lies in the induction hypothesis's "
          "type.")
    c = Ctx(p, KIHV_H)
    g = c.get
    sS, sU, jM, g3r = g("S e. %s" % D1), g("U e. %s" % D3), g("J e. %s" % Mm), g(G3R)
    ss, kR, kF, gL = g("s e. %s" % D1), g("K e. %s" % RPJ), g("K e. %s" % fJ), g("G e. LW")
    sR, sH = g("R e. _om"), g("H e. %s" % D2)
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, k), NY(DM3("D", o, k)), KPS(DM3("D", o, k), NY(DM3("D", o, k)), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (RP("D", o), G3Rb(o, "k")), g3r, jM)
    gK = rsp_at(p, c, "k", "K", RPJ, lambda k: G3Rb("J", k), gJ, kR)
    nY = c.st("simp2d", [gK], "%s e. _om" % NYKK)
    KC = tsub(KIHEX_C, {"E": "K", "N": NYKK})
    ke = kasm.apply(p, c, "kmihk", KIHK_H, KC, {})
    COD = CODm
    e1 = c.st("simp1d", [ke], "( %s e. KEx /\\ %s e. KEx /\\ %s = %s )" % (IHMK, BKK, NYm, NYKK))
    e2 = c.st("simp2d", [ke], "( %s /\\ %s /\\ %s = %s )" % (KPS(BKK, NYm), KPS(IHMK, NYm), BD(IHMK, NYm), COD))
    dmI = c.st("simp3d", [ke], "A. k e. %s %s = %s" % (NYm, DM(IHMK, "k"), DM(BKK, "k")))
    ihK, bkK, nye = c.st("simp1d", [e1], "%s e. KEx" % IHMK), c.st("simp2d", [e1], "%s e. KEx" % BKK), c.st("simp3d", [e1], "%s = %s" % (NYm, NYKK))
    kpB, kpI, bdI = c.st("simp1d", [e2], KPS(BKK, NYm)), c.st("simp2d", [e2], KPS(IHMK, NYm)), c.st("simp3d", [e2], "%s = %s" % (BD(IHMK, NYm), COD))
    nmO = c.st("eqeltrrd", [c.st("eqcomd", [nye], "%s = %s" % (NYKK, NYm)), nY], "%s e. _om" % NYm)
    # the children's values as a function of the valuation
    FQn = FQb("n")
    cn = Ctx(p, (c.t, "n e. %s" % D2))
    cnl = cn.st("syl", [up(p, gL, "G e. LW", [c.H, cn.H]), p.st("kuima", [], "( G e. LW -> ( G \" { <. K , ( n KTu %s ) >. } ) e. LW )" % NYKK)], "( G \" { <. K , ( n KTu %s ) >. } ) e. LW" % NYKK)
    cnf = p.st("fmptd", [cnl, p.st("eqid", [], "%s = %s" % (FQn, FQn))], "( %s -> %s : %s --> LW )" % (c.H, FQn, D2))
    cnm = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                         p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FQn, FD, FQn, D2))], "( %s e. %s <-> %s : %s --> LW )" % (FQn, FD, FQn, D2))
    fqD = c.st("mpbird", [cnf, c.st("a1i", [cnm], "( %s e. %s <-> %s : %s --> LW )" % (FQn, FD, FQn, D2))], "%s e. %s" % (FQn, FD))
    # its values at the induction hypothesis's binders (kihq)
    XI = KXT(IHMK, NYm, "s", "H", "U")
    XB = KXT(BKK, NYm, "s", "H", "U")
    XE = "%s = %s" % (XI, XB)
    xe = c.st("syl3anc", [c.st("3jca", [ss, sH, sU], "( s e. %s /\\ H e. %s /\\ U e. %s )" % (D1, D2, D3)), c.st("3jca", [ihK, bkK, nmO], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (IHMK, BKK, NYm)),
                          c.st("3jca", [kpI, kpB, dmI], "( %s /\\ %s /\\ A. k e. %s %s = %s )" % (KPS(IHMK, NYm), KPS(BKK, NYm), NYm, DM(IHMK, "k"), DM(BKK, "k"))),
                          p.st("kxtdm", [], "( ( ( s e. %s /\\ H e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s /\\ A. k e. %s %s = %s ) ) -> %s )" % (
                              D1, D2, D3, IHMK, BKK, NYm, KPS(IHMK, NYm), KPS(BKK, NYm), NYm, DM(IHMK, "k"), DM(BKK, "k"), XE))], XE)
    BODY = lambda q: "( %s ` %s ) e. %s" % (FQn, q, KI(BD(IHMK, NYm), "<. s , <. %s , U >. >." % q))

    def pq(ca):
        ch = [c.H, ca.H]
        L = lambda lab, s_: up(p, lab, s_, ch)
        aI = ca.get("a e. %s" % XI)
        aB = ca.st("eleqtrd", [aI, L(xe, XE)], "a e. %s" % XB)
        mQ = {"Q": "a"}
        kq = kasm.apply(p, ca, "kmihq", tinst(KIHQ_H, mQ), tsub(KIHQ_C, mQ), {"a e. %s" % XB: aB})
        ash = xtshr(p, ca, "s", L(ss, "s e. %s" % D1), "H", L(sH, "H e. %s" % D2), "U", L(sU, "U e. %s" % D3), BKK, L(bkK, "%s e. KEx" % BKK), NYm, L(nmO, "%s e. _om" % NYm), L(kpB, KPS(BKK, NYm)), "a", aB)
        aD = ca.st("simpld", [ash], "a e. %s" % D2)
        GA = "( G \" { <. K , ( a KTu %s ) >. } )" % NYKK
        gV = ca.st("syl", [L(gL, "G e. LW"), p.st("imaexg", [], "( G e. LW -> %s e. _V )" % GA)], "%s e. _V" % GA)
        fv = ca.st("syl2anc", [aD, gV, p.st("fvmptg", [p.st("!cong", [], "( n = a -> ( G \" { <. K , ( n KTu %s ) >. } ) = %s )" % (NYKK, GA)), p.st("eqid", [], "%s = %s" % (FQn, FQn))],
                                                     "( ( a e. %s /\\ %s e. _V ) -> ( %s ` a ) = %s )" % (D2, GA, FQn, GA))], "( %s ` a ) = %s" % (FQn, GA))
        kq2 = ca.st("eqeltrd", [fv, kq], "( %s ` a ) e. %s" % (FQn, KI(CODm, "<. s , <. a , U >. >.")))
        return ca.st("eleqtrrd", [kq2, ca.st("fveq1d", [ca.st("fveq2d", [L(bdI, "%s = %s" % (BD(IHMK, NYm), COD))], "( KI ` %s ) = ( KI ` %s )" % (BD(IHMK, NYm), COD))],
                                                          "%s = %s" % (KI(BD(IHMK, NYm), "<. s , <. a , U >. >."), KI(COD, "<. s , <. a , U >. >.")))], BODY("a"))
    ral = ral_intro(p, c, "q", "a", XI, BODY, pq)
    CT = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> %s e. %s )" % (KPS(e, NYm), KXT(e, NYm, "s", r, "U"), FQn, KI(BD(e, NYm), "<. s , <. q , U >. >."),
                                                                               "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , U >. >. >. >. )" % (e, NYm, FQn, r), KI(e, "<. s , <. %s , U >. >." % r))
    sfd = c.st("jca", [c.st("jca", [ss, sU], "( s e. %s /\\ U e. %s )" % (D1, D3)), fqD], "( ( s e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FQn, FD))
    ct0 = c.st("sylc", [nmO, sfd, p.st("kcutyp", [], "( %s e. _om -> ( ( ( s e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NYm, D1, D3, FQn, FD, D2, CT("e", "r")))],
                "A. e e. KEx A. r e. %s %s" % (D2, CT("e", "r")))
    ct1 = rsp_at(p, c, "e", IHMK, "KEx", lambda e: "A. r e. %s %s" % (D2, CT(e, "r")), ct0, ihK)
    ct2 = rsp_at(p, c, "r", "H", D2, lambda r: CT(IHMK, r), ct1, sH)
    ty = c.st("mpd", [c.st("jca", [kpI, ral], "( %s /\\ A. q e. %s ( %s ` q ) e. %s )" % (KPS(IHMK, NYm), XI, FQn, KI(BD(IHMK, NYm), "<. s , <. q , U >. >."))), ct2], "%s e. %s" % (KCUV(FQn), KI(IHMK, H3)))
    CL = lambda e, r: "( %s -> ( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , U >. >. >. >. ) e. LW )" % (KPS(e, NYm), e, NYm, FQn, r)
    cl0 = c.st("sylc", [nmO, sfd, p.st("kculw", [], "( %s e. _om -> ( ( ( s e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NYm, D1, D3, FQn, FD, D2, CL("e", "r")))],
                "A. e e. KEx A. r e. %s %s" % (D2, CL("e", "r")))
    cl1 = rsp_at(p, c, "e", IHMK, "KEx", lambda e: "A. r e. %s %s" % (D2, CL(e, "r")), cl0, ihK)
    cl2 = rsp_at(p, c, "r", "H", D2, lambda r: CL(IHMK, r), cl1, sH)
    lw = c.st("mpd", [kpI, cl2], "%s e. LW" % KCUV(FQn))
    both = c.st("elind", [ty, lw], "%s e. ( %s i^i LW )" % (KCUV(FQn), KI(IHMK, H3)))
    cbq = p.st("cbvmptv", [p.st("!cong", [], "( n = q -> ( G \" { <. K , ( n KTu %s ) >. } ) = ( G \" { <. K , ( q KTu %s ) >. } ) )" % (NYKK, NYKK))], "%s = %s" % (FQn, FQ))
    rw(p, c, both, "%s e. ( %s i^i LW )" % (KCUV(FQn), KI(IHMK, H3)), c.st("a1i", [cbq], "%s = %s" % (FQn, FQ)), FQn, FQ)
    p.done()


NJ = "( %s +o %s )" % (Pp, fJ)


KNRRP_H = (("D e. _V", ("%s e. _om" % Pp, "%s e. _om" % NF), "J e. _om"), ("%s e. KEx" % CJ, "%s e. _om" % fJ, KPS(CJ, NJ)), "K e. %s" % fJ)


NSs = H.NS


KNRRP_C = "( -. %s -> K e. %s )" % (H.NOREC("J", "K"), RPJ)


def gen_kmnrrp():
    from k42d import dm_kex
    p = P("kmnrrp", "A field of a minor premise whose domain mentions the type former is a recursive field.")
    c = Ctx(p, KNRRP_H)
    g = c.get
    sD, sP, sJ, cK, sF, kpC, kF = g("D e. _V"), g("%s e. _om" % Pp), g("J e. _om"), g("%s e. KEx" % CJ), g("%s e. _om" % fJ), g(KPS(CJ, NJ)), g("K e. %s" % fJ)
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    sK = c.st("syl2anc", [kF, sF, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    sj = c.st("syl2anc", [g("%s e. _om" % NF), sJ, p.st("nnacl", [], "( ( %s e. _om /\\ J e. _om ) -> %s e. _om )" % (NF, NFJ))], "%s e. _om" % NFJ)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    ss = c.st("syl2anc", [sP, sF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, NJ))], "%s C_ %s" % (Pp, NJ))
    kpP = c.st("mpd", [kpC, c.st("syl", [ss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NJ, KPS(CJ, NJ), KPS(CJ, Pp)))], "( %s -> %s )" % (KPS(CJ, NJ), KPS(CJ, Pp)))], KPS(CJ, Pp))
    BCP = BD(CJ, Pp)
    Cp = INSL(CJ, USp)
    IB = INSL(BCP, USp)
    bcp = c.st("syl2anc", [c.st("3jca", [cK, sP, kpP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, Pp, KPS(CJ, Pp))), us,
                           p.st("kbdinsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s = %s )" % (CJ, Pp, KPS(CJ, Pp), USp, KLO, BD(Cp, Pp), IB))], "%s = %s" % (BD(Cp, Pp), IB))
    bK = c.st("syl3anc", [cK, sP, kpP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CJ, Pp, KPS(CJ, Pp), BCP))], "%s e. KEx" % BCP)
    kpb = c.st("syl2anc", [c.st("jca", [cK, kpC], "( %s e. KEx /\\ %s )" % (CJ, KPS(CJ, NJ))), c.st("jca", [sP, sF], "( %s e. _om /\\ %s e. _om )" % (Pp, fJ)),
                           p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (CJ, KPS(CJ, NJ), Pp, fJ, KPS(BCP, fJ)))], KPS(BCP, fJ))
    KI1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (IB, KPS(IB, fJ), fJ, DM(IB, "k"), INSL(DM(BCP, "k"), USp), BD(IB, fJ), INSL(BD(BCP, fJ), USp))
    ki1 = c.st("syl2anc", [c.st("3jca", [bK, sF, kpb], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BCP, fJ, KPS(BCP, fJ))), us,
                           p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (BCP, fJ, KPS(BCP, fJ), USp, KLO, KI1))], KI1)
    ibK, kpIB = c.st("simp1d", [ki1], "%s e. KEx" % IB), c.st("simp2d", [ki1], KPS(IB, fJ))
    dmIB = c.st("simpld", [c.st("simp3d", [ki1], "( A. k e. %s %s = %s /\\ %s = %s )" % (fJ, DM(IB, "k"), INSL(DM(BCP, "k"), USp), BD(IB, fJ), INSL(BD(BCP, fJ), USp)))],
                "A. k e. %s %s = %s" % (fJ, DM(IB, "k"), INSL(DM(BCP, "k"), USp)))
    L0 = LIFT(IB, "( dom ( 1st ` D ) +o J )", "(/)")
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (L0, KPS(L0, fJ), fJ, DM(L0, "k"), LIFT(DM(IB, "k"), "( dom ( 1st ` D ) +o J )", "( (/) +o k )"), BD(L0, fJ), LIFT(BD(IB, fJ), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % fJ))
    kl = c.st("syl2anc", [c.st("3jca", [ibK, sF, kpIB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (IB, fJ, KPS(IB, fJ))), c.st("jca", [sj, z0], "( ( dom ( 1st ` D ) +o J ) e. _om /\\ (/) e. _om )"),
                          p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( ( dom ( 1st ` D ) +o J ) e. _om /\\ (/) e. _om ) ) -> %s )" % (IB, fJ, KPS(IB, fJ), KL))], KL)
    dmL = c.st("simpld", [c.st("simp3d", [kl], "( A. k e. %s %s = %s /\\ %s = %s )" % (fJ, DM(L0, "k"), LIFT(DM(IB, "k"), "( dom ( 1st ` D ) +o J )", "( (/) +o k )"), BD(L0, fJ), LIFT(BD(IB, fJ), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % fJ)))],
               "A. k e. %s %s = %s" % (fJ, DM(L0, "k"), LIFT(DM(IB, "k"), "( dom ( 1st ` D ) +o J )", "( (/) +o k )")))
    d1 = rsp_at(p, c, "k", "K", fJ, lambda k: "%s = %s" % (DM(L0, k), LIFT(DM(IB, k), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % k)), dmL, kF)
    d2 = rsp_at(p, c, "k", "K", fJ, lambda k: "%s = %s" % (DM(IB, k), INSL(DM(BCP, k), USp)), dmIB, kF)
    k0 = c.st("syl", [sK, p.st("nna0r", [], "( K e. _om -> ( (/) +o K ) = K )")], "( (/) +o K ) = K")
    e1, E1 = rw(p, c, d1, "%s = %s" % (DM(L0, "K"), LIFT(DM(IB, "K"), "( dom ( 1st ` D ) +o J )", "( (/) +o K )")), d2, DM(IB, "K"), INSD)
    e2, E2 = rw(p, c, e1, E1, k0, "( (/) +o K )", "K")
    lj = c.st("syl", [bcp, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BD(Cp, Pp), IB, DMLK, DM(L0, "K")))], "%s = %s" % (DMLK, DM(L0, "K")))
    dml = c.st("eqtrd", [lj, e2], "%s = %s" % (DMLK, LIFTD))
    # the field's domain is an expression
    ordf = c.st("syl", [sF, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    kss = c.st("syl2anc", [ordf, kF, p.st("ordelss", [], "( ( Ord %s /\\ K e. %s ) -> K C_ %s )" % (fJ, fJ, fJ))], "K C_ %s" % fJ)
    sks = c.st("mpd", [kF, c.st("syl", [ordf, p.st("ordsucss", [], "( Ord %s -> ( K e. %s -> suc K C_ %s ) )" % (fJ, fJ, fJ))], "( K e. %s -> suc K C_ %s )" % (fJ, fJ))], "suc K C_ %s" % fJ)
    kp0 = c.st("mpd", [kpb, c.st("syl", [kss, p.st("ssralv", [], "( K C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BCP, fJ), KPS(BCP, "K")))], "( %s -> %s )" % (KPS(BCP, fJ), KPS(BCP, "K")))], KPS(BCP, "K"))
    kp1 = c.st("mpd", [kpb, c.st("syl", [sks, p.st("ssralv", [], "( suc K C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BCP, fJ), KPS(BCP, "suc K")))], "( %s -> %s )" % (KPS(BCP, fJ), KPS(BCP, "suc K")))], KPS(BCP, "suc K"))
    dK = dm_kex(p, c, BCP, bK, "K", sK, kp0, kp1)
    idK = c.st("syl2anc", [dK, us, p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (DMK, USp, KLO, INSD))], "%s e. KEx" % INSD)
    nsv = p.st("difexi", [p.st("omex", [], "_om e. _V")], "%s e. _V" % NSs)
    nsp = c.st("a1i", [p.st("mpbir", [p.st("difss", [], "%s C_ _om" % NSs), p.st("elpw", [nsv], "( %s e. ~P _om <-> %s C_ _om )" % (NSs, NSs))], "%s e. ~P _om" % NSs)], "%s e. ~P _om" % NSs)
    NM = lambda x: "( ( KNm ` %s ) ` %s )" % (x, NSs)
    n1 = c.st("syl2anc", [c.st("jca", [idK, sj], "( %s e. KEx /\\ ( dom ( 1st ` D ) +o J ) e. _om )" % INSD), c.st("jca", [nsp, sK], "( %s e. ~P _om /\\ K e. _om )" % NSs),
                          p.st("knmlift", [], "( ( ( %s e. KEx /\\ ( dom ( 1st ` D ) +o J ) e. _om ) /\\ ( %s e. ~P _om /\\ K e. _om ) ) -> %s = %s )" % (INSD, NSs, NM(LIFTD), NM(INSD)))], "%s = %s" % (NM(LIFTD), NM(INSD)))
    LWO = "( LW ^m _om )"
    usl = c.st("mpd", [us, c.st("a1i", [p.st("sseli", [p.st("kulvmap", [], "%s C_ %s" % (KLO, LWO))], "( %s e. %s -> %s e. %s )" % (USp, KLO, USp, LWO))], "( %s e. %s -> %s e. %s )" % (USp, KLO, USp, LWO))], "%s e. %s" % (USp, LWO))
    n2 = c.st("syl2anc", [c.st("jca", [usl, nsp], "( %s e. %s /\\ %s e. ~P _om )" % (USp, LWO, NSs)), dK,
                          p.st("knminsl", [], "( ( ( %s e. %s /\\ %s e. ~P _om ) /\\ %s e. KEx ) -> %s = %s )" % (USp, LWO, NSs, DMK, NM(INSD), NM(DMK)))], "%s = %s" % (NM(INSD), NM(DMK)))
    n0 = c.st("syl", [dml, p.st("!cong", [], "( %s = %s -> %s = %s )" % (DMLK, LIFTD, NM(DMLK), NM(LIFTD)))], "%s = %s" % (NM(DMLK), NM(LIFTD)))
    nn = c.st("eqtrd", [c.st("eqtrd", [n0, n1], "%s = %s" % (NM(DMLK), NM(INSD))), n2], "%s = %s" % (NM(DMLK), NM(DMK)))
    assert H.NOREC("J", "K") == "%s = 1o" % NM(DMLK)
    bi = c.st("syl", [nn, p.st("!cong", [], "( %s = %s -> ( %s = 1o <-> %s = 1o ) )" % (NM(DMLK), NM(DMK), NM(DMLK), NM(DMK)))], "( %s = 1o <-> %s = 1o )" % (NM(DMLK), NM(DMK)))
    RAB = "{ k e. %s | -. %s = 1o }" % (fJ, NM(DM3("D", "J", "k")))
    RAB2 = "{ k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ %s ) ) = 1o }" % (fJ, DM3("D", "J", "k"), Dq["NMS"])
    rp0 = c.st("syl2anc", [sD, c.st("elexd", [sJ], "J e. _V"), p.st("kmrpval", [], "( ( D e. _V /\\ J e. _V ) -> %s = %s )" % (RPJ, RAB2))], "%s = %s" % (RPJ, RAB2))
    MPo = "( o e. %s |-> %s )" % (NF, Dq["I"]("o"))
    MPp = "( p1 e. %s |-> %s )" % (NF, Dq["I"]("p1"))
    assert "( _om \\ ran %s )" % MPp == NSs and "ran %s" % MPo == Dq["NMS"]
    nsq = p.st("difeq2i", [p.st("rneqi", [p.st("cbvmptv", [p.st("!cong", [], "( o = p1 -> %s = %s )" % (Dq["I"]("o"), Dq["I"]("p1")))], "%s = %s" % (MPo, MPp))],
                                       "ran %s = ran %s" % (MPo, MPp))], "( _om \\ ran %s ) = ( _om \\ ran %s )" % (MPo, MPp))
    rab = c.st("a1i", [p.st("ax-mp", [nsq, p.st("!cong", [], "( ( _om \\ %s ) = %s -> %s = %s )" % (Dq["NMS"], NSs, RAB2, RAB))], "%s = %s" % (RAB2, RAB))], "%s = %s" % (RAB2, RAB))
    rp = c.st("eqtrd", [rp0, rab], "%s = %s" % (RPJ, RAB))
    er = p.st("elrab", [p.st("!cong", [], "( k = K -> ( -. %s = 1o <-> -. %s = 1o ) )" % (NM(DM3("D", "J", "k")), NM(DMK)))], "( K e. %s <-> ( K e. %s /\\ -. %s = 1o ) )" % (RAB, fJ, NM(DMK)))
    c2 = Ctx(p, (c.t, "-. %s" % H.NOREC("J", "K")))
    ch2 = [c.H, c2.H]
    nr = c2.st("mtbid", [c2.get("-. %s" % H.NOREC("J", "K")), up(p, bi, "( %s = 1o <-> %s = 1o )" % (NM(DMLK), NM(DMK)), ch2)], "-. %s = 1o" % NM(DMK))
    kr = c2.st("mpbird", [c2.st("jca", [up(p, kF, "K e. %s" % fJ, ch2), nr], "( K e. %s /\\ -. %s = 1o )" % (fJ, NM(DMK))), c2.st("a1i", [er], "( K e. %s <-> ( K e. %s /\\ -. %s = 1o ) )" % (RAB, fJ, NM(DMK)))], "K e. %s" % RAB)
    g2 = c2.st("eleqtrrd", [kr, up(p, rp, "%s = %s" % (RPJ, RAB), ch2)], "K e. %s" % RPJ)
    p.st("ex", [g2], "( %s -> %s )" % (c.H, KNRRP_C))
    p.done()


mSX = {"S": "s", "X": "W"}


KIHA_H = (KZL_CTX, (("s e. %s" % D1, SGEQ, HG), ("W e. %s" % D2, W1, W2), "G e. LW"), "%s e. _om" % NF)


KIHA_C = tsub(k28i.CL(fJ), mSX)


KIHA_C2 = "( %s /\\ %s )" % (MK(fJ), KIHA_C)


def gen_kmihall():
    from k41c import KIHEX_C
    p = P("kmihall", "The valuation of the induction hypotheses' binders in the step of the recursor's "
          "value is reached through the chain of induction hypotheses of the minor premise, from "
          "the valuation ` W ` of its field binders.")
    c = Ctx(p, KIHA_H)
    g = c.get
    sU, jM, g3, mO, ss, sW, gL, sD = g("U e. %s" % D3), g("J e. %s" % Mm), g(G3), g("%s e. _om" % Mm), g("s e. %s" % D1), g("W e. %s" % D2), g("G e. LW"), g("D e. _V")
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    sJ = c.st("syl2anc", [jM, mO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    ordf = c.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)

    def nrrp(cc, ch, aF):
        """( cc.H -> ( -. NOREC ( J , a ) -> a e. RPJ ) )"""
        L = lambda lab, s_: up(p, lab, s_, ch)
        return kasm.apply(p, cc, "kmnrrp", tinst(KNRRP_H, {"K": "a"}), tsub(KNRRP_C, {"K": "a"}), {"J e. _om": L(sJ, "J e. _om"), "%s e. _om" % fJ: L(fO, "%s e. _om" % fJ), "a e. %s" % fJ: aF})
    # every induction hypothesis is an expression
    MKB = lambda e: "A. r e. _om ( -. %s -> %s e. KEx )" % (H.NOREC("J", e), H.IHm("J", e, "r"))

    def pa(ca):
        aF = ca.get("a e. %s" % fJ)

        def pz(cz):
            ch = [c.H, ca.H, cz.H]
            cn = Ctx(p, (cz.t, "-. %s" % H.NOREC("J", "a")))
            chn = ch + [cn.H]
            nr = nrrp(cn, chn, up(p, aF, "a e. %s" % fJ, [ca.H, cz.H, cn.H]))
            aR = cn.st("mpd", [cn.get("-. %s" % H.NOREC("J", "a")), nr], "a e. %s" % RPJ)
            mA = {"K": "a", "R": "z"}
            KC = tsub(tsub(KIHEX_C, {"E": "K", "N": NYKK}), mA)
            ke = kasm.apply(p, cn, "kmihk", tinst(KIHK_H, mA), KC, {"a e. %s" % RPJ: aR, "a e. %s" % fJ: up(p, aF, "a e. %s" % fJ, [ca.H, cz.H, cn.H]), "z e. _om": up(p, cz.get("z e. _om"), "z e. _om", [cz.H, cn.H])})
            ihK = cn.st("simp1d", [cn.st("simp1d", [ke], "( %s e. KEx /\\ %s e. KEx /\\ %s = %s )" % (H.IHm("J", "a", "z"), tsub(BKK, mA), tsub(NYm, mA), tsub(NYKK, mA)))], "%s e. KEx" % H.IHm("J", "a", "z"))
            return p.st("ex", [ihK], "( %s -> ( -. %s -> %s e. KEx ) )" % (cz.H, H.NOREC("J", "a"), H.IHm("J", "a", "z")))
        return ral_intro(p, ca, "r", "z", "_om", lambda r: "( -. %s -> %s e. KEx )" % (H.NOREC("J", "a"), H.IHm("J", "a", r)), pz)
    mkf = ral_intro(p, c, "e", "a", fJ, MKB, pa)
    assert MK(fJ) == "A. e e. %s %s" % (fJ, MKB("e"))
    # the type of each induction hypothesis's value
    HIBs = lambda e: tsub(k28i.HIB(e), mSX)

    def pa2(ca):
        aF = ca.get("a e. %s" % fJ)
        RRa, CHa = H.RR("J", "a"), H.CHF("J", "a")
        XTa = KXT(CHa, RRa, "s", "W", "U")
        IHa = H.IHm("J", "a", RRa)
        BODYh = lambda h: "( -. %s -> %s e. ( %s i^i LW ) )" % (H.NOREC("J", "a"), k28i.IHV("a", h, "G", "s", "U"), KI(IHa, "<. s , <. %s , U >. >." % h))

        def pd(cd):
            ch = [c.H, ca.H, cd.H]
            cn = Ctx(p, (cd.t, "-. %s" % H.NOREC("J", "a")))
            chn = ch + [cn.H]
            L = lambda lab, s_: up(p, lab, s_, chn)
            aFn = up(p, aF, "a e. %s" % fJ, [ca.H, cd.H, cn.H])
            nr = nrrp(cn, chn, aFn)
            aR = cn.st("mpd", [cn.get("-. %s" % H.NOREC("J", "a")), nr], "a e. %s" % RPJ)
            aO = cn.st("syl2anc", [aFn, L(fO, "%s e. _om" % fJ), p.st("elnn", [], "( ( a e. %s /\\ %s e. _om ) -> a e. _om )" % (fJ, fJ))], "a e. _om")
            ass = cn.st("syl2anc", [L(ordf, "Ord %s" % fJ), aFn, p.st("ordelss", [], "( ( Ord %s /\\ a e. %s ) -> a C_ %s )" % (fJ, fJ, fJ))], "a C_ %s" % fJ)
            mka = cn.st("mpd", [L(mkf, MK(fJ)), cn.st("syl", [ass, p.st("ssralv", [], "( a C_ %s -> ( %s -> %s ) )" % (fJ, MK(fJ), MK("a")))], "( %s -> %s )" % (MK(fJ), MK("a")))], MK("a"))
            CLA = "( %s e. %s /\\ %s )" % (H.SQF("J", "a"), XK, KPS(CHa, RRa))
            kq = cn.st("syl2anc", [aO, mka, p.st("kmseqf", [], "( ( a e. _om /\\ %s ) -> %s )" % (MK("a"), CLA))], CLA)
            sx = cn.st("simpld", [kq], "%s e. %s" % (H.SQF("J", "a"), XK))
            kpc = cn.st("simprd", [kq], KPS(CHa, RRa))
            rrO = cn.st("syl", [sx, p.st("xp1st", [], "( %s e. %s -> %s e. _om )" % (H.SQF("J", "a"), XK, RRa))], "%s e. _om" % RRa)
            chK = cn.st("syl", [sx, p.st("xp2nd", [], "( %s e. %s -> %s e. KEx )" % (H.SQF("J", "a"), XK, CHa))], "%s e. KEx" % CHa)
            dX = up(p, cd.get("d e. %s" % XTa), "d e. %s" % XTa, [cd.H, cn.H])
            dsh = xtshr(p, cn, "s", L(ss, "s e. %s" % D1), "W", L(sW, "W e. %s" % D2), "U", L(sU, "U e. %s" % D3), CHa, chK, RRa, rrO, kpc, "d", dX, bv="r")
            dD = cn.st("simpld", [dsh], "d e. %s" % D2)
            hv = cn.st("sylib", [cn.st("simprd", [dsh], "A. r e. _om ( d ` ( %s +o r ) ) = ( W ` r )" % RRa),
                                 p.st("cbvralvw", [p.st("!cong", [], "( r = y -> ( ( d ` ( %s +o r ) ) = ( W ` r ) <-> ( d ` ( %s +o y ) ) = ( W ` y ) ) )" % (RRa, RRa))],
                                      "( A. r e. _om ( d ` ( %s +o r ) ) = ( W ` r ) <-> A. y e. _om ( d ` ( %s +o y ) ) = ( W ` y ) )" % (RRa, RRa))],
                        "A. y e. _om ( d ` ( %s +o y ) ) = ( W ` y )" % RRa)
            mV = {"K": "a", "R": RRa, "H": "d"}
            KVC = tsub(KIHV_C, mV)
            # kmihv at a variable count r1 (its statement keeps R apart from the bound q1 of the targets), then at RRa
            mV1 = {"K": "a", "R": "r1", "H": "d"}
            HSr = lambda r: "A. y e. _om ( d ` ( %s +o y ) ) = ( W ` y )" % r
            IMr = lambda r: "( %s -> %s )" % (HSr(r), tsub(KIHV_C, {"K": "a", "R": r, "H": "d"}))

            def pr1(cr):
                c3 = Ctx(p, (cr.t, HSr("r1")))
                ch3 = [cn.H, cr.H, c3.H]
                kv1 = kasm.apply(p, c3, "kmihv", tinst(KIHV_H, mV1), tsub(KIHV_C, mV1), {"a e. %s" % RPJ: up(p, aR, "a e. %s" % RPJ, ch3), "a e. %s" % fJ: up(p, aFn, "a e. %s" % fJ, ch3),
                                                                                 "r1 e. _om": up(p, cr.get("r1 e. _om"), "r1 e. _om", [cr.H, c3.H]),
                                                                                 "d e. %s" % D2: up(p, dD, "d e. %s" % D2, ch3), HSr("r1"): c3.get(HSr("r1"))})
                return p.st("ex", [kv1], "( %s -> %s )" % (cr.H, IMr("r1")))
            alr = ral_intro(p, cn, "r1", "r1", "_om", IMr, pr1)
            kv = cn.st("mpd", [hv, rsp_at(p, cn, "r1", RRa, "_om", IMr, alr, rrO)], KVC)
            # the induction hypothesis's value as written in the step
            RRd = RRd_("D", "J", "a")
            aV = cn.st("a1i", [p.st("vex", [], "a e. _V")], "a e. _V")
            jV = cn.st("elexd", [L(sJ, "J e. _om")], "J e. _V")
            sq = cn.st("syl3anc", [L(sD, "D e. _V"), jV, aV, p.st("kmsqval", [], "( ( D e. _V /\\ J e. _V /\\ a e. _V ) -> %s = %s )" % (SQd("D", "J", "a"), H.SQF("J", "a")))],
                       "%s = %s" % (SQd("D", "J", "a"), H.SQF("J", "a")))
            rr = cn.st("fveq2d", [sq], "%s = %s" % (RRd, RRa))
            ihd = cn.st("syl2anc", [cn.st("jca", [L(sD, "D e. _V"), jV], "( D e. _V /\\ J e. _V )"), cn.st("jca", [aV, cn.st("a1i", [p.st("fvex", [], "%s e. _V" % RRd)], "%s e. _V" % RRd)], "( a e. _V /\\ %s e. _V )" % RRd),
                                    p.st("kmihval", [], "( ( ( D e. _V /\\ J e. _V ) /\\ ( a e. _V /\\ %s e. _V ) ) -> %s = %s )" % (RRd, IHd("D", "J", "a", RRd), H.IHm("J", "a", RRd)))],
                        "%s = %s" % (IHd("D", "J", "a", RRd), H.IHm("J", "a", RRd)))
            IV0 = k28i.IHV("a", "d", "G", "s", "U")
            IV1 = trep(IV0, IHd("D", "J", "a", RRd), H.IHm("J", "a", RRd))
            e1 = cn.st("syl", [ihd, p.st("!cong", [], "( %s = %s -> %s = %s )" % (IHd("D", "J", "a", RRd), H.IHm("J", "a", RRd), IV0, IV1))], "%s = %s" % (IV0, IV1))
            IV2 = trep(IV1, RRd, RRa)
            e2 = cn.st("syl", [rr, p.st("!cong", [], "( %s = %s -> %s = %s )" % (RRd, RRa, IV1, IV2))], "%s = %s" % (IV1, IV2))
            KVL = tsub(KCUV(FQ), mV)
            assert IV2 == KVL, (IV2[:300], KVL[:300])
            ivt = cn.st("eqeltrd", [cn.st("eqtrd", [e1, e2], "%s = %s" % (IV0, IV2)), kv], "%s e. ( %s i^i LW )" % (IV0, KI(IHa, "<. s , <. d , U >. >.")))
            return p.st("ex", [ivt], "( %s -> %s )" % (cd.H, BODYh("d")))
        return ral_intro(p, ca, "h", "d", XTa, BODYh, pd)
    hif = ral_intro(p, c, "t", "a", fJ, HIBs, pa2)
    assert tsub(k28i.HI(fJ), mSX) == "A. t e. %s %s" % (fJ, HIBs("t"))
    mI = {"S": "s", "X": "W", "N": fJ}
    KIH = tinst((k28i.CTX_t, ("N e. _om", MK("N"), k28i.HI("N"))), mI)
    ia = kasm.apply(p, c, "kmias", KIH, KIHA_C, {"%s e. _om" % fJ: fO, MK(fJ): mkf, tsub(k28i.HI(fJ), mSX): hif})
    c.st("jca", [mkf, ia], KIHA_C2)
    p.done()


if __name__ == "__main__":
    gen_kmnrrp()
    gen_kmihk()
    gen_kmihv()
    gen_kmihall()
    open("k42k.msrc", "w").write("\n".join(kh.L) + "\n")
