#!/usr/bin/env python3
"""Step 4c, M4 (k42, ninth part), ported from k28k: ` kmihq ` , the value of
the body of the induction hypothesis of recursive field ` K ` at a valuation
` Q ` reached through its binders (and ` kmzlm ` , k42d's fields' valuation
after ` t <_ f ` fields).  As in 4b, ` Q ` is read back as a valuation of
the field's domain on top of the fields' valuation and ` kmchild ` gives the
branch and the child; the child's root is ` <. TGk ( K ) , idx >. ` .  The
induction hypothesis applies the motive of its target, which is
` TGk ( K ) ` ( ` kmtgih ` ); in the minor premise's context the motive of
former ` e ` is at ` ( ( f +o J ) +o KSb ` <. n , suc e >. ) ` with value
` MOm ( e ) = ( O ` ( m +o KSb ` <. n , suc e >. ) ) ` (hypothesis ` W2 ` ;
` O ` is the recursor's valuation after the major premise and the indices,
k42a's ` HH ` ).  The children's values ` G " { b } ` lie in the motive of
the root's former at the root's index values ( ` HG ` , ` MOTVg ` , k42a's
` MOTV ` ).  Writes k42j.msrc."""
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
from k41h import Pp, Mm, NF, USp
from k42h import dmK, NYK, BK as B1f, SPKb, TYKb, TGk, target_facts
from k24n import xtsh2
import k42c as k28c
from k42c import BL, RPJ, UTt, CJ, fJ, BJ, PF, KCHILD_H, KCHILD_C, Aa, Qq, NN, PAR
import k42d as k28d
from k42d import KZL_CTX, ZLn, XTh, XTy, RBy, HB1p, HCODp, SPKp, TYKp, HF, INV, KIAk, CHFb, PRs, BRX, CLn, gen_kmzlxt
from k42e import FLD
import k41h as H
import k28h
from k42g import (SBK, LL, YL, IFK, Y2, HSH, W1b, W1, KIHB_H, KIHB_C, KBKD_H, KBKD_C, DMK, NYKK, B1, INSD, LIFTD, BKK, NYm, BDBK, DMLK)
from k42i import TGIH, KMTG_H, KMTG_C
from karith import Arith

Dq = mpr("D")
TGK_ = TGk("K")
NFJ = "( %s +o J )" % NF
MOK = KSB(NF, "suc %s" % TGK_)
MOm = lambda e: "( O ` ( %s +o ( KSb ` <. %s , suc %s >. ) ) )" % (Mm, NF, e)
RXw = lambda w: RX("D", "S", "T", "Z", ROOT(w))
TAGw = lambda w: "( 1st ` %s )" % RXw(w)
W2b = lambda e: "( W ` ( ( %s +o J ) +o ( KSb ` <. %s , suc %s >. ) ) ) = %s" % (fJ, NF, e, MOm(e))
BKL = LIFT(LIFTD, LL, "(/)")


SGGs = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` s ) )" % USp


SGEQ = "%s = S" % SGGs


MOTVg = lambda w: "( ( KAw ` <. %s , <. %s , ( l' e. _om |-> ( ( 2nd ` %s ) ` l' ) ) >. >. ) \" { if ( %s , (/) , %s ) } )" % (MOm(TAGw(w)), Dq["Q"](TAGw(w)), RXw(w), PRs, w)


HG = "A. b e. %s ( G \" { b } ) e. %s" % (BRX, MOTVg("( F \" { b } )"))


W2 = "A. e1 e. %s %s" % (NF, W2b("e1"))


Q3 = "<. s , <. Q , U >. >."


CODm = H.CODIH("J", "K", "R", "m'")


KIHQ_H = (KZL_CTX, (("s e. %s" % D1, SGEQ, HG), ("W e. %s" % D2, W1, W2), ("K e. %s" % RPJ, "K e. %s" % fJ)),
          (("R e. _om", "H e. %s" % D2, HSH), "Q e. %s" % KXT(BKK, NYm, "s", "H", "U"), "%s e. _om" % NF))


KIHQ_C = "( G \" { <. K , ( Q KTu %s ) >. } ) e. %s" % (NYKK, KI(CODm, Q3))


DDs = "( %s X. ( %s X. %s ) )" % (D1, D2, D3)


def fd2(p, c, v, B, prove):
    """( c.H -> ( v e. _om |-> B ) e. D2 ) from prove(cv) giving ( cv.H -> B e. LW ) in cv = ( c.H /\\ v e. _om )"""
    cv = Ctx(p, (c.t, "%s e. _om" % v))
    F = "( %s e. _om |-> %s )" % (v, B)
    f = p.st("fmptd", [prove(cv), p.st("eqid", [], "%s = %s" % (F, F))], "( %s -> %s : _om --> LW )" % (c.H, F))
    m = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"),
                       p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (F, D2, F))], "( %s e. %s <-> %s : _om --> LW )" % (F, D2, F))
    return c.st("mpbird", [f, c.st("a1i", [m], "( %s e. %s <-> %s : _om --> LW )" % (F, D2, F))], "%s e. %s" % (F, D2))


def xtshr(p, c, S, Sl, R, Rl, T, Tl, E, El, N, Nl, kpl, X, Xl, bv="v"):
    """( c.H -> ( X e. D2 /\\ A. bv e. _om ( X ` ( N +o bv ) ) = ( R ` bv ) ) ) (kxtshr with its bound variable named bv)"""
    C = "( %s e. %s /\\ A. %s e. _om ( %s ` ( %s +o %s ) ) = ( %s ` %s ) )" % (X, D2, bv, X, N, bv, R, bv)
    return c.st("syl21anc", [c.st("3jca", [Sl, Rl, Tl], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (S, D1, R, D2, T, D3)), c.st("3jca", [El, Nl, kpl], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))), Xl,
                            p.st("kxtshr", [], "( ( ( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) /\\ %s e. %s ) -> %s )" % (
                                S, D1, R, D2, T, D3, E, N, KPS(E, N), X, KXT(E, N, S, R, T), C))], C)


def gen_kmihq():
    p = P("kmihq", "The body of the induction hypothesis of a recursive field, at a valuation reached "
          "through its binders, holds the children's value at the corresponding branch: it is "
          "the motive's value at the child.")
    c = Ctx(p, KIHQ_H)
    g = c.get
    sS, sT, sU, sD, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("J e. %s" % Mm)
    g3, g3r, mO = g(G3), g(G3R), g("%s e. _om" % Mm)
    sP, sN = g("%s e. _om" % Pp), g("%s e. _om" % NF)
    sZ, cK, kpc, fL, hf = g("Z e. %s" % D2), g("%s e. KEx" % CJ), g(KPS(CJ, PF)), g("F e. LW"), g(HF)
    hb1, hcd, spk, tyk = g(HB1p), g(HCODp), g(SPKp), g(TYKp)
    ss, sgeq, hg = g("s e. %s" % D1), g(SGEQ), g(HG)
    sW, w1, w2 = g("W e. %s" % D2), g(W1), g(W2)
    kR, kF = g("K e. %s" % RPJ), g("K e. %s" % fJ)
    tf = target_facts(p, c, "K", kR)
    sQ, tgl = tf["%s e. _om" % Qq], tf["%s e. %s" % (TGK_, NF)]
    sR, sH, hsh, qX0 = g("R e. _om"), g("H e. %s" % D2), g(HSH), g("Q e. %s" % KXT(BKK, NYm, "s", "H", "U"))
    yP = g("Y e. ~P _om")
    agr = g("A. o e. Y ( T ` o ) = ( U ` o )")
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    sJ = c.st("syl2anc", [jM, mO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    sK = c.st("syl2anc", [kF, fO, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    sj = c.st("syl2anc", [sN, sJ, p.st("nnacl", [], "( ( %s e. _om /\\ J e. _om ) -> %s e. _om )" % (NF, NFJ))], "%s e. _om" % NFJ)
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, k), NY(DM3("D", o, k)), KPS(DM3("D", o, k), NY(DM3("D", o, k)), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (RP("D", o), G3Rb(o, "k")), g3r, jM)
    gK = rsp_at(p, c, "k", "K", RPJ, lambda k: G3Rb("J", k), gJ, kR)
    dK, nY, kpd = c.st("simp1d", [gK], "%s e. KEx" % DMK), c.st("simp2d", [gK], "%s e. _om" % NYKK), c.st("simp3d", [gK], KPS(DMK, NYKK, "j"))
    kpdk = c.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DMK, DMK))],
                                    "( %s <-> %s )" % (KPS(DMK, NYKK, "j"), KPS(DMK, NYKK)))], KPS(DMK, NYKK))
    # ------------------------------------------------------------ syntax of the induction hypothesis's domain
    kb = kasm.apply(p, c, "kmbkdom", KBKD_H, KBKD_C, {"J e. _om": sJ, "%s e. _om" % fJ: fO, "%s e. KEx" % DMK: dK, "%s e. _om" % NYKK: nY, KPS(DMK, NYKK): kpdk})
    kb1 = c.st("simp1d", [kb], "( %s = %s /\\ %s = %s )" % (DMLK, LIFTD, NYm, NYKK))
    kb2 = c.st("simp2d", [kb], "( %s = %s /\\ %s e. KEx /\\ %s )" % (BD(BKK, NYKK), BDBK, BKK, KPS(BKK, NYKK)))
    dml, ny = c.st("simpld", [kb1], "%s = %s" % (DMLK, LIFTD)), c.st("simprd", [kb1], "%s = %s" % (NYm, NYKK))
    bdb, bkK, kpBK = c.st("simp1d", [kb2], "%s = %s" % (BD(BKK, NYKK), BDBK)), c.st("simp2d", [kb2], "%s e. KEx" % BKK), c.st("simp3d", [kb2], KPS(BKK, NYKK))
    qX, QX = rw(p, c, qX0, "Q e. %s" % KXT(BKK, NYm, "s", "H", "U"), ny, NYm, NYKK)
    bkl = c.st("syl", [dml, p.st("!cong", [], "( %s = %s -> %s = %s )" % (DMLK, LIFTD, BKK, BKL))], "%s = %s" % (BKK, BKL))
    qXL, QXL = rw(p, c, qX, QX, bkl, BKK, BKL)
    qsh = xtshr(p, c, "s", ss, "H", sH, "U", sU, BKK, bkK, NYKK, nY, kpBK, "Q", qX)
    qD = c.st("simpld", [qsh], "Q e. %s" % D2)
    QSH = "A. v e. _om ( Q ` ( %s +o v ) ) = ( H ` v )" % NYKK
    qs = c.st("simprd", [qsh], QSH)
    qf = c.st("syl", [qD, p.st("elmapi", [], "( Q e. %s -> Q : _om --> LW )" % D2)], "Q : _om --> LW")
    sB = c.st("simpld", [c.st("syl2anc", [fO, kF, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (fJ, fJ, SBK, SBK, fJ))],
                              "( %s e. _om /\\ ( K +o %s ) = %s )" % (SBK, SBK, fJ))], "%s e. _om" % SBK)
    A = Arith(p, c, {SBK: sB, "R": sR, "J": sJ, "K": sK, NYKK: nY, fJ: fO, NF: sN})
    smk = c.st("syl2anc", [sN, tgl, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (NF, TGK_, NF, MOK, NF, NF, MOK, TGK_))],
               "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (MOK, NF, NF, MOK, TGK_))
    A.labs[MOK] = c.st("syl2anc", [c.st("simpld", [smk], "%s e. %s" % (MOK, NF)), sN, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (MOK, NF, NF, MOK))], "%s e. _om" % MOK)
    lO = A.mem(LL)
    # ------------------------------------------------------------ Q read back as a valuation of the field's domain
    mB = {"E": DMK, "G": USp, "A": "( dom ( 1st ` D ) +o J )", "K": "K", "L": LL, "N": NYKK, "S": "s", "Y": "H", "T": "U", "X": "Q"}
    XBC = tsub(k28h.KXTBK_C, mB)
    XVm = tsub(k28h.XV, mB)
    Y2m = tsub(k28h.Y2, mB)
    assert Y2m == Y2, (Y2m, Y2)
    assert XBC == "%s e. %s" % (XVm, KXT(DMK, NYKK, SGGs, Y2, "U")), XBC
    xb = kasm.apply(p, c, "kxtbk", tinst(k28h.KXTBK_H, mB), XBC, {"%s e. KEx" % DMK: dK, "%s e. _om" % NYKK: nY, KPS(DMK, NYKK): kpdk, "%s e. %s" % (USp, KLO): us,
                                                                   "( dom ( 1st ` D ) +o J ) e. _om": sj, "K e. _om": sK, "%s e. _om" % LL: lO, QXL: qXL})
    ib = kasm.apply(p, c, "kmihbase", KIHB_H, KIHB_C, {"J e. _om": sJ, "%s e. _om" % fJ: fO})
    CTXs = tstr(KZL_CTX)
    zla = p.st("ralrimiva", [p.st("kmzlm", [], "( ( %s /\\ t e. suc %s ) -> %s )" % (CTXs, fJ, CLn("t")))], "( %s -> A. t e. suc %s %s )" % (CTXs, fJ, CLn("t")))
    zl = rsp_at(p, c, "t", "K", "suc %s" % fJ, CLn, c.st("syl", [g(CTXs), zla], "A. t e. suc %s %s" % (fJ, CLn("t"))),
                c.st("syl", [kF, p.st("elelsuc", [], "( K e. %s -> K e. suc %s )" % (fJ, fJ))], "K e. suc %s" % fJ))
    zlX, zlB = c.st("simpld", [zl], "%s e. %s" % (ZLn("K"), XTh("K", "U"))), c.st("simprd", [zl], "%s = %s" % (BL(ZLn("K"), "K"), k28c.SHQ("K")))
    ordf = c.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    kss = c.st("syl2anc", [ordf, kF, p.st("ordelss", [], "( ( Ord %s /\\ K e. %s ) -> K C_ %s )" % (fJ, fJ, fJ))], "K C_ %s" % fJ)
    kpbK = c.st("mpd", [kpb, c.st("syl", [kss, p.st("ssralv", [], "( K C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "K")))], "( %s -> %s )" % (KPS(BJ, fJ), KPS(BJ, "K")))], KPS(BJ, "K"))
    zsh = xtshr(p, c, "S", sS, "Z", sZ, "U", sU, BJ, bK, "K", sK, kpbK, ZLn("K"), zlX)
    zD = c.st("simpld", [zsh], "%s e. %s" % (ZLn("K"), D2))
    ZM = "( v e. _om |-> ( %s ` v ) )" % ZLn("K")
    zfn = c.st("syl", [c.st("syl", [zD, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (ZLn("K"), D2, ZLn("K")))], "%s : _om --> LW" % ZLn("K")),
                       p.st("ffn", [], "( %s : _om --> LW -> %s Fn _om )" % (ZLn("K"), ZLn("K")))], "%s Fn _om" % ZLn("K"))
    zm = c.st("sylib", [zfn, p.st("dffn5", [], "( %s Fn _om <-> %s = %s )" % (ZLn("K"), ZLn("K"), ZM))], "%s = %s" % (ZLn("K"), ZM))
    y2z = c.st("eqtr4d", [ib, zm], "%s = %s" % (Y2, ZLn("K")))
    xv1, XV1 = rw(p, c, xb, XBC, y2z, Y2, ZLn("K"))
    xv, XVX = rw(p, c, xv1, XV1, sgeq, SGGs, "S")
    assert XVX == "%s e. %s" % (XVm, XTy("K", ZLn("K"))), XVX
    xvsh = xtsh2(p, c, DMK, dK, ZLn("K"), zD, NYKK, nY, kpdk, "U", sU, XVm, xv)
    xvD = c.st("simpld", [xvsh], "%s e. %s" % (XVm, D2))
    # ------------------------------------------------------------ the child at the branch
    def at_K(lab, st, body):
        a1 = rsp_at(p, c, "k", "K", RPJ, lambda k: "A. h e. %s %s" % (XTh(k, "U"), body(k, "h")), lab, kR)
        return rsp_at(p, c, "h", ZLn("K"), XTh("K", "U"), lambda h: body("K", h), a1, zlX)
    b1K = at_K(hb1, HB1p, lambda k, h: "A. y' e. %s %s e. %s" % (XTy(k, h), RBy(k, "y'", h), KXT(dmK(k), NYK(k), "S", BL(h, k), UTt)))
    cdK = at_K(hcd, HCODp, lambda k, h: "A. y' e. %s A. x e. %s %s = %s" % (XTy(k, h), Dq["Q"](TGk(k)), KIAk(k, "x", "y'", "T"), KIAk(k, "x", RBy(k, "y'", h), UTt)))
    tyK = at_K(tyk, TYKp, lambda k, h: "A. y' e. %s %s" % (XTy(k, h), TYKb(k, "y'")))
    ZK = ZLn("K")
    f_b1 = rsp_at(p, c, "y'", XVm, XTy("K", ZK), lambda y: "%s e. %s" % (RBy("K", y, ZK), KXT(DMK, NYKK, "S", BL(ZK, "K"), UTt)), b1K, xv)
    f_cd = rsp_at(p, c, "y'", XVm, XTy("K", ZK), lambda y: "A. x e. %s %s = %s" % (Qq, KIAk("K", "x", y, "T"), KIAk("K", "x", RBy("K", y, ZK), UTt)), cdK, xv)
    f_ty = rsp_at(p, c, "y'", XVm, XTy("K", ZK), lambda y: TYKb("K", y), tyK, xv)
    spK = rsp_at(p, c, "k", "K", RPJ, lambda k: SPKb(k), spk, kR)
    mK = {"K": "K", "H": ZK, "V": XVm}
    KCH_H = tinst(KCHILD_H, mK)
    KCH_C = tsub(KCHILD_C, mK)
    facts = {"%s e. %s" % (ZK, XTh("K", "U")): zlX, "%s = %s" % (BL(ZK, "K"), k28c.SHQ("K")): zlB, SPKb("K"): spK, "%s e. %s" % (XVm, XTy("K", ZK)): xv,
             "%s e. %s" % (RBy("K", XVm, ZK), KXT(DMK, NYKK, "S", BL(ZK, "K"), UTt)): f_b1,
             "A. x e. %s %s = %s" % (Qq, KIAk("K", "x", XVm, "T"), KIAk("K", "x", RBy("K", XVm, ZK), UTt)): f_cd, TYKb("K", XVm): f_ty}
    facts.update(tf)
    miss = kasm.missing(c, KCH_H, facts)
    assert not miss, miss
    kc = kasm.apply(p, c, "kmchild", KCH_H, KCH_C, facts)
    BBm = "<. K , ( %s KTu %s ) >." % (XVm, NYKK)
    Wqm = tsub(k28c.Wq, mK)
    CXBm = CX("D", "S", "T", "Z", "<. X , %s >." % BBm)
    IXm = "<. %s , ( i e. %s |-> ( %s ` i ) ) >. = %s" % (TGK_, Qq, Wqm, CXBm)
    IXVm = tsub(k28c.IXV, mK)
    bb = c.st("simp1d", [kc], "%s e. %s" % (BBm, BRX))
    w3 = c.st("simp3d", [kc], "( %s = Z /\\ %s /\\ %s )" % (PAR("D", Wqm), IXm, IXVm))
    ixv = c.st("simp3d", [w3], IXVm)
    KIA = lambda x: KIg("( %s KAg %s )" % (B1, x), XVm, "T")
    assert IXVm == "<. %s , ( i e. %s |-> %s ) >. = %s" % (TGK_, Qq, KIA("i"), CXBm)
    FB = "( F \" { %s } )" % BBm
    hfb = rsp_at(p, c, "b", BBm, BRX, lambda b: INV("X", "F", b), hf, bb)
    RXF = RX("D", "S", "T", "Z", ROOT(FB))
    rxe = c.st("simprd", [hfb], "%s = %s" % (RXF, CXBm))
    rxm = c.st("eqtr4d", [rxe, ixv], "%s = <. %s , ( i e. %s |-> %s ) >." % (RXF, TGK_, Qq, KIA("i")))
    RXM = "( i e. %s |-> %s )" % (Qq, KIA("i"))
    RX2 = "( 2nd ` %s )" % RXF
    RXP = "<. %s , %s >." % (TGK_, RXM)
    rmV = p.st("mptex", [p.st("fvex", [], "%s e. _V" % Qq)], "%s e. _V" % RXM)
    tgV = p.st("fvex", [], "%s e. _V" % TGK_)
    r2x = c.st("eqtrd", [c.st("fveq2d", [rxm], "%s = ( 2nd ` %s )" % (RX2, RXP)), c.st("a1i", [p.st("op2nd", [tgV, rmV], "( 2nd ` %s ) = %s" % (RXP, RXM))], "( 2nd ` %s ) = %s" % (RXP, RXM))],
               "%s = %s" % (RX2, RXM))
    TAGF = "( 1st ` %s )" % RXF
    tgF = c.st("eqtrd", [c.st("fveq2d", [rxm], "%s = ( 1st ` %s )" % (TAGF, RXP)), c.st("a1i", [p.st("op1st", [tgV, rmV], "( 1st ` %s ) = %s" % (RXP, TGK_))], "( 1st ` %s ) = %s" % (RXP, TGK_))],
               "%s = %s" % (TAGF, TGK_))
    hgb = rsp_at(p, c, "b", BBm, BRX, lambda b: "( G \" { %s } ) e. %s" % (b, MOTVg("( F \" { %s } )" % b)), hg, bb)
    # ------------------------------------------------------------ the branch: ( Q KTu NY ) = ( V KTu NY )
    MAPLu = "( l e. _om |-> ( Q ` if ( l e. %s , l , ( %s +o l ) ) ) )" % (NYKK, LL)
    KN = "( K +o %s )" % NYKK
    assert XVm == "( m e. _om |-> ( %s ` if ( m e. %s , m , ( ( dom ( 1st ` D ) +o J ) +o m ) ) ) )" % (MAPLu, KN), XVm
    nkn = c.st("syl2anc", [nY, sK, p.st("nnaword2", [], "( ( %s e. _om /\\ K e. _om ) -> %s C_ %s )" % (NYKK, NYKK, KN))], "%s C_ %s" % (NYKK, KN))

    def xv_at(cc, ch, a, aN):
        """( cc.H -> ( XVm ` a ) = ( Q ` a ) ) for a e. NYKK"""
        L = lambda lab, s_: up(p, lab, s_, ch)
        aO = cc.st("syl2anc", [aN, L(nY, "%s e. _om" % NYKK), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (a, NYKK, NYKK, a))], "%s e. _om" % a)
        IF1 = lambda x: "if ( %s e. %s , %s , ( ( dom ( 1st ` D ) +o J ) +o %s ) )" % (x, KN, x, x)
        f1 = cc.st("syl", [aO, p.st("fvmpt", [p.st("!cong", [], "( m = %s -> ( %s ` %s ) = ( %s ` %s ) )" % (a, MAPLu, IF1("m"), MAPLu, IF1(a))), p.st("eqid", [], "%s = %s" % (XVm, XVm)),
                                              p.st("fvex", [], "( %s ` %s ) e. _V" % (MAPLu, IF1(a)))], "( %s e. _om -> ( %s ` %s ) = ( %s ` %s ) )" % (a, XVm, a, MAPLu, IF1(a)))],
                   "( %s ` %s ) = ( %s ` %s )" % (XVm, a, MAPLu, IF1(a)))
        aK = cc.st("sseldd", [L(nkn, "%s C_ %s" % (NYKK, KN)), aN], "%s e. %s" % (a, KN))
        f2 = cc.st("fveq2d", [cc.st("iftrued", [aK], "%s = %s" % (IF1(a), a))], "( %s ` %s ) = ( %s ` %s )" % (MAPLu, IF1(a), MAPLu, a))
        IF2 = lambda x: "if ( %s e. %s , %s , ( %s +o %s ) )" % (x, NYKK, x, LL, x)
        f3 = cc.st("syl", [aO, p.st("fvmpt", [p.st("!cong", [], "( l = %s -> ( Q ` %s ) = ( Q ` %s ) )" % (a, IF2("l"), IF2(a))), p.st("eqid", [], "%s = %s" % (MAPLu, MAPLu)),
                                              p.st("fvex", [], "( Q ` %s ) e. _V" % IF2(a))], "( %s e. _om -> ( %s ` %s ) = ( Q ` %s ) )" % (a, MAPLu, a, IF2(a)))],
                   "( %s ` %s ) = ( Q ` %s )" % (MAPLu, a, IF2(a)))
        f4 = cc.st("fveq2d", [cc.st("iftrued", [aN], "%s = %s" % (IF2(a), a))], "( Q ` %s ) = ( Q ` %s )" % (IF2(a), a))
        return cc.st("eqtrd", [cc.st("eqtrd", [cc.st("eqtrd", [f1, f2], "( %s ` %s ) = ( %s ` %s )" % (XVm, a, MAPLu, a)), f3], "( %s ` %s ) = ( Q ` %s )" % (XVm, a, IF2(a))), f4],
                       "( %s ` %s ) = ( Q ` %s )" % (XVm, a, a))
    agq = ral_intro(p, c, "k", "a", NYKK, lambda k: "( Q ` %s ) = ( %s ` %s )" % (k, XVm, k),
                    lambda ca: ca.st("eqcomd", [xv_at(ca, [c.H, ca.H], "a", ca.get("a e. %s" % NYKK))], "( Q ` a ) = ( %s ` a )" % XVm))
    qV = c.st("elexd", [qD], "Q e. _V")
    xvV = c.st("elexd", [xvD], "%s e. _V" % XVm)
    tue = c.st("syl2anc", [c.st("jca", [c.st("jca", [qV, xvV], "( Q e. _V /\\ %s e. _V )" % XVm), nY], "( ( Q e. _V /\\ %s e. _V ) /\\ %s e. _om )" % (XVm, NYKK)), agq,
                           p.st("ktueq", [], "( ( ( ( Q e. _V /\\ %s e. _V ) /\\ %s e. _om ) /\\ A. k e. %s ( Q ` k ) = ( %s ` k ) ) -> ( Q KTu %s ) = ( %s KTu %s ) )" % (XVm, NYKK, NYKK, XVm, NYKK, XVm, NYKK))],
               "( Q KTu %s ) = ( %s KTu %s )" % (NYKK, XVm, NYKK))
    BQ = "<. K , ( Q KTu %s ) >." % NYKK
    gbq = c.st("imaeq2d", [c.st("sneqd", [c.st("opeq2d", [tue], "%s = %s" % (BQ, BBm))], "{ %s } = { %s }" % (BQ, BBm))], "( G \" { %s } ) = ( G \" { %s } )" % (BQ, BBm))
    # ------------------------------------------------------------ the induction hypothesis's body at Q
    assert TGIH in CODm and TGK_ not in CODm
    CODT = CODm.replace(TGIH, TGK_)
    CODN = CODT.replace(NYm, NYKK)
    assert NYm not in CODN
    IDXh = "( ( ( ( %s +o R ) +o %s ) +o J ) +o %s )" % (NYKK, fJ, MOK)
    hdN = "<. (/) , %s >." % IDXh
    SBs = KSB(fJ, "suc K")
    IDXf = "( ( %s +o R ) +o %s )" % (NYKK, SBs)
    fldN = "<. (/) , %s >." % IDXf
    BDs = BD(BKK, NYKK)
    RSN = RS(BDs, Qq, hdN)
    BAN = H.BA(fldN, "(/)", NYKK)
    assert CODN == "<. 3o , <. %s , %s >. >." % (RSN, BAN), CODN
    tgih = kasm.apply(p, c, "kmtgih", KMTG_H, KMTG_C, {"J e. _om": sJ, "%s e. _om" % fJ: fO, "%s e. KEx" % DMK: dK, "%s e. _om" % NYKK: nY, KPS(DMK, NYKK): kpdk,
                                                       SPKb("K"): spK, "%s e. _om" % Qq: sQ})
    ce1 = c.st("syl", [tgih, p.st("!cong", [], "( %s = %s -> %s = %s )" % (TGIH, TGK_, KI(CODm, Q3), KI(CODT, Q3)))], "%s = %s" % (KI(CODm, Q3), KI(CODT, Q3)))
    ce2 = c.st("syl", [ny, p.st("!cong", [], "( %s = %s -> %s = %s )" % (NYm, NYKK, KI(CODT, Q3), KI(CODN, Q3)))], "%s = %s" % (KI(CODT, Q3), KI(CODN, Q3)))
    ce = c.st("eqtrd", [ce1, ce2], "%s = %s" % (KI(CODm, Q3), KI(CODN, Q3)))
    q3 = c.st("opelxpd", [ss, c.st("opelxpd", [qD, sU], "<. Q , U >. e. ( %s X. %s )" % (D2, D3))], "%s e. %s" % (Q3, DDs))
    kiav = c.st("syl", [q3, p.st("kiav", [p.st("fvex", [], "%s e. _V" % RSN), p.st("fvex", [], "%s e. _V" % BAN)],
                                 "( %s e. %s -> %s = ( %s \" { %s } ) )" % (Q3, DDs, KI(CODN, Q3), KI(RSN, Q3), KI(BAN, Q3)))],
                "%s = ( %s \" { %s } )" % (KI(CODN, Q3), KI(RSN, Q3), KI(BAN, Q3)))
    # 1st ` 2nd ` Q3 = Q
    sV, uV = c.st("elexd", [ss], "s e. _V"), c.st("elexd", [sU], "U e. _V")
    o2 = c.st("syl2anc", [sV, c.st("a1i", [p.st("opex", [], "<. Q , U >. e. _V")], "<. Q , U >. e. _V"), p.st("op2ndg", [], "( ( s e. _V /\\ <. Q , U >. e. _V ) -> ( 2nd ` %s ) = <. Q , U >. )" % Q3)], "( 2nd ` %s ) = <. Q , U >." % Q3)
    o1 = c.st("syl2anc", [qV, uV, p.st("op1stg", [], "( ( Q e. _V /\\ U e. _V ) -> ( 1st ` <. Q , U >. ) = Q )")], "( 1st ` <. Q , U >. ) = Q")
    o12 = c.st("eqtrd", [c.st("fveq2d", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. Q , U >. )" % Q3), o1], "( 1st ` ( 2nd ` %s ) ) = Q" % Q3)

    def kibv(idx):
        """( c.H -> ( ( KI ` <. (/) , idx >. ) ` Q3 ) = ( Q ` idx ) )"""
        k = c.st("syl", [q3, p.st("kibv", [p.st("ovex", [], "%s e. _V" % idx)], "( %s e. %s -> %s = ( ( 1st ` ( 2nd ` %s ) ) ` %s ) )" % (Q3, DDs, KI("<. (/) , %s >." % idx, Q3), Q3, idx))],
                 "%s = ( ( 1st ` ( 2nd ` %s ) ) ` %s )" % (KI("<. (/) , %s >." % idx, Q3), Q3, idx))
        return c.st("eqtrd", [k, c.st("fveq1d", [o12], "( ( 1st ` ( 2nd ` %s ) ) ` %s ) = ( Q ` %s )" % (Q3, idx, idx))], "%s = ( Q ` %s )" % (KI("<. (/) , %s >." % idx, Q3), idx))

    def q_to_w(idx, rest):
        """( c.H -> ( Q ` idx ) = ( W ` rest ) ) where idx = NYKK + ( R + rest ) as sums"""
        RR_ = "( R +o %s )" % rest
        NR = "( %s +o %s )" % (NYKK, RR_)
        e1 = c.st("fveq2d", [A.eq(idx, NR)], "( Q ` %s ) = ( Q ` %s )" % (idx, NR))
        e2 = rsp_at(p, c, "v", RR_, "_om", lambda v: "( Q ` ( %s +o %s ) ) = ( H ` %s )" % (NYKK, v, v), qs, A.mem(RR_))
        e3 = rsp_at(p, c, "y", rest, "_om", lambda y: "( H ` ( R +o %s ) ) = ( W ` %s )" % (y, y), hsh, A.mem(rest))
        return c.st("eqtrd", [c.st("eqtrd", [e1, e2], "( Q ` %s ) = ( H ` %s )" % (idx, RR_)), e3], "( Q ` %s ) = ( W ` %s )" % (idx, rest))
    FJ = "( ( %s +o J ) +o %s )" % (fJ, MOK)
    w2t = rsp_at(p, c, "e1", TGK_, NF, W2b, w2, tgl)
    khd = c.st("eqtrd", [c.st("eqtrd", [kibv(IDXh), q_to_w(IDXh, FJ)], "%s = ( W ` %s )" % (KI(hdN, Q3), FJ)), w2t], "%s = %s" % (KI(hdN, Q3), MOm(TGK_)))
    # the spine of the body's index arguments
    b1K = c.st("syl3anc", [dK, nY, kpdk, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (DMK, NYKK, KPS(DMK, NYKK), B1))], "%s e. KEx" % B1)
    SPH = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, B1)
    sph = c.st("simplld", [spK], SPH)
    NMB = "A. o e. %s ( ( KNm ` ( %s KAg o ) ) ` Y ) = 1o" % (NN, B1)
    nmb = c.st("simprrd", [spK], NMB)
    qN = c.st("syl2anc", [sQ, sP, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))
    SPQ = lambda x: "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (Qq, x)
    spq = c.st("mpd", [sph, c.st("syl", [qN, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Qq, NN, SPH, SPQ(B1)))], "( %s -> %s )" % (SPH, SPQ(B1)))], SPQ(B1))
    X1 = INSL(B1, USp)
    X2 = LIFT(X1, "( dom ( 1st ` D ) +o J )", KN)
    X3 = LIFT(X2, LL, NYKK)
    assert X3 == BDBK

    def spstep(lemma, pre, X0, Xn, f, x0K, sp0):
        """kspis / kspls: from X0 e. KEx and its spine over Qq, the spine of Xn and Xn KAg o = f ( X0 KAg o )"""
        BOD = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (Xn, o, Xn, o, f("( %s KAg %s )" % (X0, o)))
        CON = "( A. o e. %s %s /\\ ( %s KSp %s ) = %s )" % (Qq, BOD("o"), Xn, Qq, f("( %s KSp %s )" % (X0, Qq)))
        HYP = "( %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (pre[0], X0, Qq, SPQ(X0))
        k = c.st("syl2anc", [pre[1], c.st("3jca", [x0K, sQ, sp0], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (X0, Qq, SPQ(X0))), p.st(lemma, [], "( %s -> %s )" % (HYP, CON))], CON)
        al = c.st("simpld", [k], "A. o e. %s %s" % (Qq, BOD("o")))
        r = c.st("sylib", [al, p.st("r19.26", [], "( A. o e. %s %s <-> ( %s /\\ A. o e. %s ( %s KAg o ) = %s ) )" % (Qq, BOD("o"), SPQ(Xn), Qq, Xn, f("( %s KAg o )" % X0)))],
                 "( %s /\\ A. o e. %s ( %s KAg o ) = %s )" % (SPQ(Xn), Qq, Xn, f("( %s KAg o )" % X0)))
        return c.st("simpld", [r], SPQ(Xn)), c.st("simprd", [r], "A. o e. %s ( %s KAg o ) = %s" % (Qq, Xn, f("( %s KAg o )" % X0)))
    fI = lambda x: INSL(x, USp)
    fL1 = lambda x: LIFT(x, "( dom ( 1st ` D ) +o J )", KN)
    fL2 = lambda x: LIFT(x, LL, NYKK)
    knO = A.mem(KN)
    sp1, ag1 = spstep("kspis", ("%s e. %s" % (USp, KLO), us), B1, X1, fI, b1K, spq)
    x1K = c.st("syl2anc", [b1K, us, p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (B1, USp, KLO, X1))], "%s e. KEx" % X1)
    sp2, ag2 = spstep("kspls", ("( ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om )" % KN, c.st("jca", [sj, knO], "( ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om )" % KN)), X1, X2, fL1, x1K, sp1)
    x2K = c.st("syl3anc", [x1K, sj, knO, p.st("kliftex", [], "( ( %s e. KEx /\\ ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om ) -> %s e. KEx )" % (X1, KN, X2))], "%s e. KEx" % X2)
    sp3, ag3 = spstep("kspls", ("( %s e. _om /\\ %s e. _om )" % (LL, NYKK), c.st("jca", [lO, nY], "( %s e. _om /\\ %s e. _om )" % (LL, NYKK))), X2, X3, fL2, x2K, sp2)
    x3K = c.st("syl3anc", [x2K, lO, nY, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (X2, LL, NYKK, X3))], "%s e. KEx" % X3)
    bdK, _ = rw(p, c, x3K, "%s e. KEx" % X3, c.st("eqcomd", [bdb], "%s = %s" % (BDBK, BDs)), BDBK, BDs)
    spB, _ = rw(p, c, sp3, SPQ(X3), c.st("eqcomd", [bdb], "%s = %s" % (BDBK, BDs)), BDBK, BDs)
    hdK = c.st("syl", [A.mem(IDXh), p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (IDXh, hdN))], "%s e. KEx" % hdN)
    IDXF = "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (BDs, KI("( %s KAg w )" % BDs, Q3))
    KRS = "( %s e. KEx /\\ %s = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (RSN, KI(RSN, Q3), KI(hdN, Q3), Qq, IDXF)
    krs = c.st("syl2anc", [c.st("jca", [c.st("3jca", [ss, qD, sU], "( s e. %s /\\ Q e. %s /\\ U e. %s )" % (D1, D2, D3)), hdK], "( ( s e. %s /\\ Q e. %s /\\ U e. %s ) /\\ %s e. KEx )" % (D1, D2, D3, hdN)),
                           c.st("3jca", [bdK, sQ, spB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BDs, Qq, SPQ(BDs))),
                           p.st("kirs", [], "( ( ( ( s e. %s /\\ Q e. %s /\\ U e. %s ) /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (D1, D2, D3, hdN, BDs, Qq, SPQ(BDs), KRS))], KRS)
    krs2 = c.st("simprd", [krs], "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(RSN, Q3), KI(hdN, Q3), Qq, IDXF))
    krs3, KRS3 = rw(p, c, krs2, "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(RSN, Q3), KI(hdN, Q3), Qq, IDXF), khd, KI(hdN, Q3), MOm(TGK_))
    # ------------------------------------------------------------ the index arguments' values: the child's root index values
    exB1 = c.st("simprd", [c.st("syl3anc", [b1K, c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN), sph,
                                            p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (B1, NN, SPH, B1, NN, NN, B1))],
                                "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (B1, NN, NN, B1))], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, B1))
    exBD = c.st("simprd", [c.st("syl3anc", [bdK, sQ, spB, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (BDs, Qq, SPQ(BDs), BDs, Qq, Qq, BDs))],
                                "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (BDs, Qq, Qq, BDs))], "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, BDs))
    LRX = "( l' e. _om |-> ( %s ` l' ) )" % RX2
    RXM = "( i e. %s |-> %s )" % (Qq, KIA("i"))

    def rx_lw(cv):
        ch = [c.H, cv.H]
        L = lambda lab, s_: up(p, lab, s_, ch)
        lO = cv.get("n e. _om")
        e1 = cv.st("fveq1d", [L(r2x, "%s = %s" % (RX2, RXM))], "( %s ` n ) = ( %s ` n )" % (RX2, RXM))
        c1 = Ctx(p, (cv.t, "n e. %s" % Qq))
        ch1 = ch + [c1.H]
        lQ = c1.get("n e. %s" % Qq)
        f1 = c1.st("syl", [lQ, p.st("fvmpt", [p.st("!cong", [], "( i = n -> %s = %s )" % (KIA("i"), KIA("n"))), p.st("eqid", [], "%s = %s" % (RXM, RXM)), p.st("fvex", [], "%s e. _V" % KIA("n"))],
                                    "( n e. %s -> ( %s ` n ) = %s )" % (Qq, RXM, KIA("n")))], "( %s ` n ) = %s" % (RXM, KIA("n")))
        lN = c1.st("sseldd", [up(p, qN, "%s C_ %s" % (Qq, NN), ch1), lQ], "n e. %s" % NN)
        aK = rsp_at(p, c1, "o", "n", NN, lambda o: "( %s KAg %s ) e. KEx" % (B1, o), up(p, exB1, "A. o e. %s ( %s KAg o ) e. KEx" % (NN, B1), ch1), lN)
        kl = c1.st("syl2anc", [aK, c1.st("3jca", [up(p, sS, "S e. %s" % D1, ch1), up(p, xvD, "%s e. %s" % (XVm, D2), ch1), up(p, sT, "T e. %s" % D3, ch1)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, XVm, D2, D3)),
                               p.st("kilw", [], "( ( ( %s KAg n ) e. KEx /\\ ( S e. %s /\\ %s e. %s /\\ T e. %s ) ) -> %s e. LW )" % (B1, D1, XVm, D2, D3, KIA("n")))], "%s e. LW" % KIA("n"))
        g1 = c1.st("eqeltrd", [f1, kl], "( %s ` n ) e. LW" % RXM)
        c2 = Ctx(p, (cv.t, "-. n e. %s" % Qq))
        ch2 = ch + [c2.H]
        dm = c2.st("a1i", [p.st("dmmptss", [p.st("eqid", [], "%s = %s" % (RXM, RXM))], "dom %s C_ %s" % (RXM, Qq))], "dom %s C_ %s" % (RXM, Qq))
        nd = c2.st("ssneldd", [dm, c2.get("-. n e. %s" % Qq)], "-. n e. dom %s" % RXM)
        f2 = c2.st("syl", [nd, p.st("ndmfv", [], "( -. n e. dom %s -> ( %s ` n ) = (/) )" % (RXM, RXM))], "( %s ` n ) = (/)" % RXM)
        g2 = c2.st("eqeltrd", [f2, c2.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( %s ` n ) e. LW" % RXM)
        gg = p.st("pm2.61dan", [g1, g2], "( %s -> ( %s ` n ) e. LW )" % (cv.H, RXM))
        return cv.st("eqeltrd", [e1, gg], "( %s ` n ) e. LW" % RX2)
    lrxn = fd2(p, c, "n", "( %s ` n )" % RX2, rx_lw)
    cbn = p.st("cbvmptv", [p.st("!cong", [], "( n = l' -> ( %s ` n ) = ( %s ` l' ) )" % (RX2, RX2))], "( n e. _om |-> ( %s ` n ) ) = %s" % (RX2, LRX))
    lrxD = c.st("eqeltrrid", [cbn, lrxn], "%s e. %s" % (LRX, D2))
    bdV = c.st("elexd", [bdK], "%s e. _V" % BDs)
    idD = c.st("syl2anc", [c.st("3jca", [ss, qD, sU], "( s e. %s /\\ Q e. %s /\\ U e. %s )" % (D1, D2, D3)), bdV,
                           p.st("kargsd2", [], "( ( ( s e. %s /\\ Q e. %s /\\ U e. %s ) /\\ %s e. _V ) -> %s e. %s )" % (D1, D2, D3, BDs, IDXF, D2))], "%s e. %s" % (IDXF, D2))
    MAPLv = "( v e. _om |-> ( Q ` if ( v e. %s , v , ( %s +o v ) ) ) )" % (NYKK, LL)
    cbl = p.st("cbvmptv", [p.st("!cong", [], "( v = l -> ( Q ` if ( v e. %s , v , ( %s +o v ) ) ) = ( Q ` if ( l e. %s , l , ( %s +o l ) ) ) )" % (NYKK, LL, NYKK, LL))], "%s = %s" % (MAPLv, MAPLu))
    XVv = "( v e. _om |-> ( %s ` if ( v e. %s , v , ( ( dom ( 1st ` D ) +o J ) +o v ) ) ) )" % (MAPLu, KN)
    cbm = p.st("cbvmptv", [p.st("!cong", [], "( v = m -> ( %s ` if ( v e. %s , v , ( ( dom ( 1st ` D ) +o J ) +o v ) ) ) = ( %s ` if ( m e. %s , m , ( ( dom ( 1st ` D ) +o J ) +o m ) ) ) )" % (MAPLu, KN, MAPLu, KN))], "%s = %s" % (XVv, XVm))

    def ml_lw(cv):
        lv = cv.get("l e. _om")
        A2 = Arith(p, cv, {SBK: up(p, sB, "%s e. _om" % SBK, [c.H, cv.H]), "R": up(p, sR, "R e. _om", [c.H, cv.H]), "l": lv})
        IFl = "if ( l e. %s , l , ( %s +o l ) )" % (NYKK, LL)
        ic = cv.st("ifcld", [lv, A2.mem("( %s +o l )" % LL)], "%s e. _om" % IFl)
        return cv.st("ffvelcdmd", [up(p, qf, "Q : _om --> LW", [c.H, cv.H]), ic], "( Q ` %s ) e. LW" % IFl)
    mlD = fd2(p, c, "l", "( Q ` if ( l e. %s , l , ( %s +o l ) ) )" % (NYKK, LL), ml_lw)

    def idx_at(ca):
        ch = [c.H, ca.H]
        L = lambda lab, s_: up(p, lab, s_, ch)
        aQ = ca.get("a e. %s" % Qq)
        aO = ca.st("syl2anc", [aQ, L(sQ, "%s e. _om" % Qq), p.st("elnn", [], "( ( a e. %s /\\ %s e. _om ) -> a e. _om )" % (Qq, Qq))], "a e. _om")
        IFa = lambda w: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (BDs, w, KI("( %s KAg %s )" % (BDs, w), Q3))
        f1 = ca.st("syl", [aO, p.st("fvmpt", [p.st("!cong", [], "( w = a -> %s = %s )" % (IFa("w"), IFa("a"))), p.st("eqid", [], "%s = %s" % (IDXF, IDXF)),
                                              p.st("ifex", [p.st("fvex", [], "%s e. _V" % KI("( %s KAg a )" % BDs, Q3)), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % IFa("a"))],
                                   "( a e. _om -> ( %s ` a ) = %s )" % (IDXF, IFa("a")))], "( %s ` a ) = %s" % (IDXF, IFa("a")))
        aKb = rsp_at(p, ca, "o", "a", Qq, lambda o: "( %s KAg %s ) e. KEx" % (BDs, o), L(exBD, "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, BDs)), aQ)
        f2 = ca.st("iftrued", [aKb], "%s = %s" % (IFa("a"), KI("( %s KAg a )" % BDs, Q3)))
        # the argument through the lifts and the instantiation
        a3 = rsp_at(p, ca, "o", "a", Qq, lambda o: "( %s KAg %s ) = %s" % (X3, o, fL2("( %s KAg %s )" % (X2, o))), L(ag3, "A. o e. %s ( %s KAg o ) = %s" % (Qq, X3, fL2("( %s KAg o )" % X2))), aQ)
        a2 = rsp_at(p, ca, "o", "a", Qq, lambda o: "( %s KAg %s ) = %s" % (X2, o, fL1("( %s KAg %s )" % (X1, o))), L(ag2, "A. o e. %s ( %s KAg o ) = %s" % (Qq, X2, fL1("( %s KAg o )" % X1))), aQ)
        a1 = rsp_at(p, ca, "o", "a", Qq, lambda o: "( %s KAg %s ) = %s" % (X1, o, fI("( %s KAg %s )" % (B1, o))), L(ag1, "A. o e. %s ( %s KAg o ) = %s" % (Qq, X1, fI("( %s KAg o )" % B1))), aQ)
        BA_ = "( %s KAg a )" % B1
        EA = fL2(fL1(fI(BA_)))
        e0 = ca.st("syl", [L(bdb, "%s = %s" % (BDs, BDBK)), p.st("!cong", [], "( %s = %s -> ( %s KAg a ) = ( %s KAg a ) )" % (BDs, BDBK, BDs, BDBK))], "( %s KAg a ) = ( %s KAg a )" % (BDs, BDBK))
        e2 = ca.st("syl", [a2, p.st("!cong", [], "( ( %s KAg a ) = %s -> %s = %s )" % (X2, fL1("( %s KAg a )" % X1), fL2("( %s KAg a )" % X2), fL2(fL1("( %s KAg a )" % X1))))], "%s = %s" % (fL2("( %s KAg a )" % X2), fL2(fL1("( %s KAg a )" % X1))))
        e1 = ca.st("syl", [a1, p.st("!cong", [], "( ( %s KAg a ) = %s -> %s = %s )" % (X1, fI(BA_), fL2(fL1("( %s KAg a )" % X1)), EA))], "%s = %s" % (fL2(fL1("( %s KAg a )" % X1)), EA))
        eA = ca.st("eqtrd", [ca.st("eqtrd", [ca.st("eqtrd", [e0, a3], "( %s KAg a ) = %s" % (BDs, fL2("( %s KAg a )" % X2))), e2], "( %s KAg a ) = %s" % (BDs, fL2(fL1("( %s KAg a )" % X1)))), e1], "( %s KAg a ) = %s" % (BDs, EA))
        kA = ca.st("fveq1d", [ca.st("fveq2d", [eA], "( KI ` ( %s KAg a ) ) = ( KI ` %s )" % (BDs, EA))], "%s = %s" % (KI("( %s KAg a )" % BDs, Q3), KI(EA, Q3)))
        aN = ca.st("sseldd", [L(qN, "%s C_ %s" % (Qq, NN)), aQ], "a e. %s" % NN)
        bK_ = rsp_at(p, ca, "o", "a", NN, lambda o: "( %s KAg %s ) e. KEx" % (B1, o), L(exB1, "A. o e. %s ( %s KAg o ) e. KEx" % (NN, B1)), aN)
        A1 = fI(BA_)
        A2_ = fL1(A1)
        a1K = ca.st("syl2anc", [bK_, L(us, "%s e. %s" % (USp, KLO)), p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (BA_, USp, KLO, A1))], "%s e. KEx" % A1)
        a2K = ca.st("syl3anc", [a1K, L(sj, "( dom ( 1st ` D ) +o J ) e. _om"), L(knO, "%s e. _om" % KN), p.st("kliftex", [], "( ( %s e. KEx /\\ ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om ) -> %s e. KEx )" % (A1, KN, A2_))], "%s e. KEx" % A2_)
        sQU = ca.st("3jca", [L(ss, "s e. %s" % D1), L(qD, "Q e. %s" % D2), L(sU, "U e. %s" % D3)], "( s e. %s /\\ Q e. %s /\\ U e. %s )" % (D1, D2, D3))
        l2 = ca.st("syl3anc", [a2K, ca.st("jca", [L(lO, "%s e. _om" % LL), L(nY, "%s e. _om" % NYKK)], "( %s e. _om /\\ %s e. _om )" % (LL, NYKK)), sQU,
                               p.st("kilift", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ %s e. _om ) /\\ ( s e. %s /\\ Q e. %s /\\ U e. %s ) ) -> %s = %s )" % (A2_, LL, NYKK, D1, D2, D3, KI(EA, Q3), KI(A2_, "<. s , <. %s , U >. >." % MAPLv)))],
                    "%s = %s" % (KI(EA, Q3), KI(A2_, "<. s , <. %s , U >. >." % MAPLv)))
        l2b, L2B = rw(p, ca, l2, "%s = %s" % (KI(EA, Q3), KI(A2_, "<. s , <. %s , U >. >." % MAPLv)), ca.st("a1i", [cbl], "%s = %s" % (MAPLv, MAPLu)), MAPLv, MAPLu)
        sMU = ca.st("3jca", [L(ss, "s e. %s" % D1), L(mlD, "%s e. %s" % (MAPLu, D2)), L(sU, "U e. %s" % D3)], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, MAPLu, D2, D3))
        l1 = ca.st("syl3anc", [a1K, ca.st("jca", [L(sj, "( dom ( 1st ` D ) +o J ) e. _om"), L(knO, "%s e. _om" % KN)], "( ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om )" % KN), sMU,
                               p.st("kilift", [], "( ( %s e. KEx /\\ ( ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om ) /\\ ( s e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s = %s )" % (A1, KN, D1, MAPLu, D2, D3, KI(A2_, "<. s , <. %s , U >. >." % MAPLu), KI(A1, "<. s , <. %s , U >. >." % XVv)))],
                    "%s = %s" % (KI(A2_, "<. s , <. %s , U >. >." % MAPLu), KI(A1, "<. s , <. %s , U >. >." % XVv)))
        l1b, L1B = rw(p, ca, l1, "%s = %s" % (KI(A2_, "<. s , <. %s , U >. >." % MAPLu), KI(A1, "<. s , <. %s , U >. >." % XVv)), ca.st("a1i", [cbm], "%s = %s" % (XVv, XVm)), XVv, XVm)
        sXU = ca.st("3jca", [L(ss, "s e. %s" % D1), L(xvD, "%s e. %s" % (XVm, D2)), L(sU, "U e. %s" % D3)], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, XVm, D2, D3))
        KIS = lambda lev, t: KI(BA_, "<. %s , <. %s , %s >. >." % (lev, XVm, t))
        l0 = ca.st("syl3anc", [bK_, L(us, "%s e. %s" % (USp, KLO)), sXU,
                               p.st("kiinsl", [], "( ( %s e. KEx /\\ %s e. %s /\\ ( s e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s = %s )" % (BA_, USp, KLO, D1, XVm, D2, D3, KI(A1, "<. s , <. %s , U >. >." % XVm), KIS(SGGs, "U")))],
                    "%s = %s" % (KI(A1, "<. s , <. %s , U >. >." % XVm), KIS(SGGs, "U")))
        l0b, L0B = rw(p, ca, l0, "%s = %s" % (KI(A1, "<. s , <. %s , U >. >." % XVm), KIS(SGGs, "U")), L(sgeq, SGEQ), SGGs, "S")
        nm = rsp_at(p, ca, "o", "a", NN, lambda o: "( ( KNm ` ( %s KAg %s ) ) ` Y ) = 1o" % (B1, o), L(nmb, NMB), aN)
        tu = ca.st("syl3anc", [ca.st("3jca", [bK_, L(yP, "Y e. ~P _om"), nm], "( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o )" % (BA_, BA_)),
                               ca.st("jca", [L(sS, "S e. %s" % D1), L(xvD, "%s e. %s" % (XVm, D2))], "( S e. %s /\\ %s e. %s )" % (D1, XVm, D2)),
                               ca.st("jca", [ca.st("jca", [L(sT, "T e. %s" % D3), L(sU, "U e. %s" % D3)], "( T e. %s /\\ U e. %s )" % (D3, D3)), L(agr, "A. o e. Y ( T ` o ) = ( U ` o )")],
                                     "( ( T e. %s /\\ U e. %s ) /\\ A. o e. Y ( T ` o ) = ( U ` o ) )" % (D3, D3)),
                               p.st("kinmo", [], "( ( ( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o ) /\\ ( S e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ A. o e. Y ( T ` o ) = ( U ` o ) ) ) -> %s = %s )" % (
                                   BA_, BA_, D1, XVm, D2, D3, D3, KIS("S", "T"), KIS("S", "U")))], "%s = %s" % (KIS("S", "T"), KIS("S", "U")))
        assert KIS("S", "T") == KIA("a")
        ch_ = ca.st("eqtr4d", [ca.st("eqtrd", [ca.st("eqtrd", [ca.st("eqtrd", [ca.st("eqtrd", [ca.st("eqtrd", [f1, f2], "( %s ` a ) = %s" % (IDXF, KI("( %s KAg a )" % BDs, Q3))), kA], "( %s ` a ) = %s" % (IDXF, KI(EA, Q3))),
                                                                          l2b], "( %s ` a ) = %s" % (IDXF, KI(A2_, "<. s , <. %s , U >. >." % MAPLu))), l1b], "( %s ` a ) = %s" % (IDXF, KI(A1, "<. s , <. %s , U >. >." % XVm))),
                                          l0b], "( %s ` a ) = %s" % (IDXF, KIS("S", "U"))), tu], "( %s ` a ) = %s" % (IDXF, KIA("a")))
        g1 = ca.st("syl", [aO, p.st("fvmpt", [p.st("!cong", [], "( l' = a -> ( %s ` l' ) = ( %s ` a ) )" % (RX2, RX2)), p.st("eqid", [], "%s = %s" % (LRX, LRX)), p.st("fvex", [], "( %s ` a ) e. _V" % RX2)],
                                   "( a e. _om -> ( %s ` a ) = ( %s ` a ) )" % (LRX, RX2))], "( %s ` a ) = ( %s ` a )" % (LRX, RX2))
        g2 = ca.st("fveq1d", [L(r2x, "%s = %s" % (RX2, RXM))], "( %s ` a ) = ( %s ` a )" % (RX2, RXM))
        g3_ = ca.st("syl", [aQ, p.st("fvmpt", [p.st("!cong", [], "( i = a -> %s = %s )" % (KIA("i"), KIA("a"))), p.st("eqid", [], "%s = %s" % (RXM, RXM)), p.st("fvex", [], "%s e. _V" % KIA("a"))],
                                     "( a e. %s -> ( %s ` a ) = %s )" % (Qq, RXM, KIA("a")))], "( %s ` a ) = %s" % (RXM, KIA("a")))
        gl = ca.st("eqtrd", [ca.st("eqtrd", [g1, g2], "( %s ` a ) = ( %s ` a )" % (LRX, RXM)), g3_], "( %s ` a ) = %s" % (LRX, KIA("a")))
        return ca.st("eqtr4d", [ch_, gl], "( %s ` a ) = ( %s ` a )" % (IDXF, LRX))
    agi = ral_intro(p, c, "o", "a", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (IDXF, o, LRX, o), idx_at)
    oV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % MOm(TGK_))], "%s e. _V" % MOm(TGK_))

    def kawext(cc, N, Nl, Y, Yl, a, al, b, bl, agl):
        BODY = lambda a_, b_: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> ( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (N, b_, Y, a_, N, b_, a_, N, Y)
        k = cc.st("sylc", [Nl, Yl, p.st("kawext", [], "( %s e. _om -> ( %s e. %s -> A. a e. _V A. b e. %s %s ) )" % (N, Y, D2, D2, BODY("a", "b")))], "A. a e. _V A. b e. %s %s" % (D2, BODY("a", "b")))
        k1 = rsp_at(p, cc, "a", a, "_V", lambda a_: "A. b e. %s %s" % (D2, BODY(a_, "b")), k, al)
        k2 = rsp_at(p, cc, "b", b, D2, lambda b_: BODY(a, b_), k1, bl)
        return cc.st("mpd", [agl, k2], "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. )" % (a, N, b, a, N, Y))
    kx = kawext(c, Qq, sQ, LRX, lrxD, MOm(TGK_), oV, IDXF, idD, agi)
    # ------------------------------------------------------------ the field applied to its binders: the child (Type) or (/) (Prop)
    SQ0 = "( w e. _om |-> ( Q ` ( (/) +o w ) ) )"
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KBA = lambda i, r: "%s = ( KAw ` <. %s , <. %s , ( w e. _om |-> ( %s ` ( %s +o w ) ) ) >. >. )" % (KI(H.BA(fldN, i, NYKK), "<. s , <. %s , U >. >." % r), KI(fldN, "<. s , <. %s , U >. >." % r), NYKK, r, i)
    kba0 = c.st("sylc", [nY, c.st("jca", [ss, sU], "( s e. %s /\\ U e. %s )" % (D1, D3)),
                         p.st("kiba", [p.st("opex", [], "%s e. _V" % fldN)], "( %s e. _om -> ( ( s e. %s /\\ U e. %s ) -> A. i e. _om A. r e. %s %s ) )" % (NYKK, D1, D3, D2, KBA("i", "r")))],
                "A. i e. _om A. r e. %s %s" % (D2, KBA("i", "r")))
    kba1 = rsp_at(p, c, "i", "(/)", "_om", lambda i: "A. r e. %s %s" % (D2, KBA(i, "r")), kba0, z0)
    kba = rsp_at(p, c, "r", "Q", D2, lambda r: KBA("(/)", r), kba1, qD)
    sre = c.st("syl2anc", [fO, kF, p.st("ksbreg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = K ) )" % (fJ, fJ, SBs, fJ, fJ, SBs))],
               "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = K )" % (SBs, fJ, fJ, SBs))
    sbF = c.st("simpld", [sre], "%s e. %s" % (SBs, fJ))
    sbO = c.st("syl2anc", [sbF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (SBs, fJ, fJ, SBs))], "%s e. _om" % SBs)
    A.labs[SBs] = sbO
    kf1 = c.st("eqtrd", [kibv(IDXf), q_to_w(IDXf, SBs)], "%s = ( W ` %s )" % (KI(fldN, Q3), SBs))
    w1s = rsp_at(p, c, "y", SBs, "_om", W1b, w1, sbO)
    IFS = "if ( %s e. %s , %s , ( ( dom ( 1st ` D ) +o J ) +o %s ) )" % (SBs, fJ, SBs, SBs)
    w1t = c.st("eqtr3d", [c.st("fveq2d", [c.st("iftrued", [sbF], "%s = %s" % (IFS, SBs))], "( W ` %s ) = ( W ` %s )" % (IFS, SBs)), w1s], "( W ` %s ) = ( %s ` %s )" % (SBs, ZLn(fJ), SBs))
    sK1 = c.st("syl", [sK, p.st("peano2", [], "( K e. _om -> suc K e. _om )")], "suc K e. _om")
    ZS = ZLn("( suc K +o %s )" % SBs)
    zs = c.st("syl2anc", [sK1, sbO, p.st("kmzlsh", [], "( ( suc K e. _om /\\ %s e. _om ) -> A. w e. _om ( %s ` ( w +o %s ) ) = ( %s ` w ) )" % (SBs, ZS, SBs, ZLn("suc K")))],
              "A. w e. _om ( %s ` ( w +o %s ) ) = ( %s ` w )" % (ZS, SBs, ZLn("suc K")))
    zs0 = rsp_at(p, c, "w", "(/)", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (ZS, w, SBs, ZLn("suc K"), w), zs, z0)
    inv = c.st("syl2anc", [fO, kF, p.st("ksbinvg", [], "( ( %s e. _om /\\ K e. %s ) -> ( suc K +o %s ) = %s )" % (fJ, fJ, SBs, fJ))], "( suc K +o %s ) = %s" % (SBs, fJ))
    zs1, ZS1 = rw(p, c, zs0, "( %s ` ( (/) +o %s ) ) = ( %s ` (/) )" % (ZS, SBs, ZLn("suc K")), inv, "( suc K +o %s )" % SBs, fJ)
    zs2, ZS2 = rw(p, c, zs1, ZS1, c.st("syl", [sbO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (SBs, SBs, SBs))], "( (/) +o %s ) = %s" % (SBs, SBs)), "( (/) +o %s )" % SBs, SBs)
    FK = FLD("K")
    ZC = "( %s KCons %s )" % (ZLn("K"), FK)
    zsu = c.st("syl", [sK, p.st("kmzlsuc", [], "( K e. _om -> %s = %s )" % (ZLn("suc K"), ZC))], "%s = %s" % (ZLn("suc K"), ZC))
    from k42e import fld_ex
    fkV = fld_ex(p, "K")
    CV = "( j e. _om |-> if ( j = (/) , %s , ( %s ` U. j ) ) )" % (FK, ZLn("K"))
    kcv = p.st("mp2an", [p.st("fvex", [], "%s e. _V" % ZLn("K")), fkV, p.st("kconsval", [], "( ( %s e. _V /\\ %s e. _V ) -> %s = %s )" % (ZLn("K"), FK, ZC, CV))], "%s = %s" % (ZC, CV))
    IF0 = lambda j: "if ( %s = (/) , %s , ( %s ` U. %s ) )" % (j, FK, ZLn("K"), j)
    fv0 = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("fvmpt", [p.st("!cong", [], "( j = (/) -> %s = %s )" % (IF0("j"), IF0("(/)"))), p.st("eqid", [], "%s = %s" % (CV, CV)),
                                                                        p.st("ifex", [fkV, p.st("fvex", [], "( %s ` U. (/) ) e. _V" % ZLn("K"))], "%s e. _V" % IF0("(/)"))],
                                                             "( (/) e. _om -> ( %s ` (/) ) = %s )" % (CV, IF0("(/)")))], "( %s ` (/) ) = %s" % (CV, IF0("(/)")))
    if0 = p.st("ax-mp", [p.st("eqid", [], "(/) = (/)"), p.st("iftrue", [], "( (/) = (/) -> %s = %s )" % (IF0("(/)"), FK))], "%s = %s" % (IF0("(/)"), FK))
    zc0 = p.st("eqtri", [p.st("eqtri", [p.st("fveq1i", [kcv], "( %s ` (/) ) = ( %s ` (/) )" % (ZC, CV)), fv0], "( %s ` (/) ) = %s" % (ZC, IF0("(/)"))), if0], "( %s ` (/) ) = %s" % (ZC, FK))
    zf = c.st("eqtrd", [c.st("fveq1d", [zsu], "( %s ` (/) ) = ( %s ` (/) )" % (ZLn("suc K"), ZC)), c.st("a1i", [zc0], "( %s ` (/) ) = %s" % (ZC, FK))], "( %s ` (/) ) = %s" % (ZLn("suc K"), FK))
    KCUq = k28d.KCU(DMK, NYKK, CHFb("K", "q'"), "S", ZLn("K"), "U")
    IN1 = "if ( %s , (/) , %s )" % (PRs, KCUq)
    assert FK.startswith("if ( K e. %s , %s , " % (RPJ, IN1)), FK[:300]
    VQs = FK[len("if ( K e. %s , %s , " % (RPJ, IN1)):-2]
    fk1 = c.st("iftrued", [kR], "%s = %s" % (FK, IN1))
    kfv = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [kf1, w1t], "%s = ( %s ` %s )" % (KI(fldN, Q3), ZLn(fJ), SBs)), zs2], "%s = ( %s ` (/) )" % (KI(fldN, Q3), ZLn("suc K"))), zf],
                                   "%s = %s" % (KI(fldN, Q3), FK)), fk1], "%s = %s" % (KI(fldN, Q3), IN1))
    KBQ = KBA("(/)", "Q")
    kb2_, KB2 = rw(p, c, kba, KBQ, kfv, KI(fldN, Q3), IN1)
    assert KB2 == "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(BAN, Q3), IN1, NYKK, SQ0), KB2

    def sq_lw(cv):
        wO = cv.get("n e. _om")
        a0 = cv.st("syl2anc", [up(p, z0, "(/) e. _om", [c.H, cv.H]), wO, p.st("nnacl", [], "( ( (/) e. _om /\\ n e. _om ) -> ( (/) +o n ) e. _om )")], "( (/) +o n ) e. _om")
        return cv.st("ffvelcdmd", [up(p, qf, "Q : _om --> LW", [c.H, cv.H]), a0], "( Q ` ( (/) +o n ) ) e. LW")
    sqn = fd2(p, c, "n", "( Q ` ( (/) +o n ) )", sq_lw)
    cbw = p.st("cbvmptv", [p.st("!cong", [], "( n = w -> ( Q ` ( (/) +o n ) ) = ( Q ` ( (/) +o w ) ) )")], "( n e. _om |-> ( Q ` ( (/) +o n ) ) ) = %s" % SQ0)
    sqD = c.st("eqeltrrid", [cbw, sqn], "%s e. %s" % (SQ0, D2))
    FA = "if ( %s , (/) , %s )" % (PRs, FB)
    TG = "( KAw ` <. %s , <. %s , %s >. >. ) = %s" % (IN1, NYKK, SQ0, FA)
    # Prop
    cp = Ctx(p, (c.t, PRs))
    pr = cp.get(PRs)
    i1 = cp.st("iftrued", [pr], "%s = (/)" % IN1)
    ka0 = cp.st("syl2anc", [up(p, nY, "%s e. _om" % NYKK, [c.H, cp.H]), up(p, sqD, "%s e. %s" % (SQ0, D2), [c.H, cp.H]),
                            p.st("kawe", [], "( ( %s e. _om /\\ %s e. %s ) -> ( KAw ` <. (/) , <. %s , %s >. >. ) = (/) )" % (NYKK, SQ0, D2, NYKK, SQ0))], "( KAw ` <. (/) , <. %s , %s >. >. ) = (/)" % (NYKK, SQ0))
    kp1 = cp.st("eqtrd", [cp.st("syl", [i1, p.st("!cong", [], "( %s = (/) -> ( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. (/) , <. %s , %s >. >. ) )" % (IN1, IN1, NYKK, SQ0, NYKK, SQ0))],
                                        "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. (/) , <. %s , %s >. >. )" % (IN1, NYKK, SQ0, NYKK, SQ0)), ka0], "( KAw ` <. %s , <. %s , %s >. >. ) = (/)" % (IN1, NYKK, SQ0))
    gp = cp.st("eqtr4d", [kp1, cp.st("iftrued", [pr], "%s = (/)" % FA)], TG)
    # Type
    cn = Ctx(p, (c.t, "-. %s" % PRs))
    chn = [c.H, cn.H]
    Ln = lambda lab, s_: up(p, lab, s_, chn)
    npr = cn.get("-. %s" % PRs)
    i2 = cn.st("iffalsed", [npr], "%s = %s" % (IN1, KCUq))
    kn1 = cn.st("syl", [i2, p.st("!cong", [], "( %s = %s -> ( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (IN1, KCUq, IN1, NYKK, SQ0, KCUq, NYKK, SQ0))],
                "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. )" % (IN1, NYKK, SQ0, KCUq, NYKK, SQ0))

    def sq_at(ca):
        ch = chn + [ca.H]
        aN = ca.get("a e. %s" % NYKK)
        aO = ca.st("syl2anc", [aN, up(p, nY, "%s e. _om" % NYKK, ch), p.st("elnn", [], "( ( a e. %s /\\ %s e. _om ) -> a e. _om )" % (NYKK, NYKK))], "a e. _om")
        f1 = ca.st("syl", [aO, p.st("fvmpt", [p.st("!cong", [], "( w = a -> ( Q ` ( (/) +o w ) ) = ( Q ` ( (/) +o a ) ) )"), p.st("eqid", [], "%s = %s" % (SQ0, SQ0)), p.st("fvex", [], "( Q ` ( (/) +o a ) ) e. _V")],
                                   "( a e. _om -> ( %s ` a ) = ( Q ` ( (/) +o a ) ) )" % SQ0)], "( %s ` a ) = ( Q ` ( (/) +o a ) )" % SQ0)
        f2 = ca.st("fveq2d", [ca.st("syl", [aO, p.st("nna0r", [], "( a e. _om -> ( (/) +o a ) = a )")], "( (/) +o a ) = a")], "( Q ` ( (/) +o a ) ) = ( Q ` a )")
        f3 = xv_at(ca, ch, "a", aN)
        return ca.st("eqtr4d", [ca.st("eqtrd", [f1, f2], "( %s ` a ) = ( Q ` a )" % SQ0), f3], "( %s ` a ) = ( %s ` a )" % (SQ0, XVm))
    agn = ral_intro(p, cn, "o", "a", NYKK, lambda o: "( %s ` %s ) = ( %s ` %s )" % (SQ0, o, XVm, o), sq_at)
    kcV = cn.st("a1i", [p.st("fvex", [], "%s e. _V" % KCUq)], "%s e. _V" % KCUq)
    kn2 = kawext(cn, NYKK, Ln(nY, "%s e. _om" % NYKK), XVm, Ln(xvD, "%s e. %s" % (XVm, D2)), KCUq, kcV, SQ0, Ln(sqD, "%s e. %s" % (SQ0, D2)), agn)
    CHq = CHFb("K", "q'")
    CHn = CHFb("K", "n")
    cfq = Ctx(p, (cn.t, "n e. %s" % D2))
    cfl = cfq.st("syl", [up(p, fL, "F e. LW", chn + [cfq.H]), p.st("kuima", [], "( F e. LW -> ( F \" { <. K , ( n KTu %s ) >. } ) e. LW )" % NYKK)], "( F \" { <. K , ( n KTu %s ) >. } ) e. LW" % NYKK)
    cff = p.st("fmptd", [cfl, p.st("eqid", [], "%s = %s" % (CHn, CHn))], "( %s -> %s : %s --> LW )" % (cn.H, CHn, D2))
    cfm = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                         p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, CHn, FD, CHn, D2))], "( %s e. %s <-> %s : %s --> LW )" % (CHn, FD, CHn, D2))
    cfDn = cn.st("mpbird", [cff, cn.st("a1i", [cfm], "( %s e. %s <-> %s : %s --> LW )" % (CHn, FD, CHn, D2))], "%s e. %s" % (CHn, FD))
    cbq = p.st("cbvmptv", [p.st("!cong", [], "( n = q' -> ( F \" { <. K , ( n KTu %s ) >. } ) = ( F \" { <. K , ( q' KTu %s ) >. } ) )" % (NYKK, NYKK))], "%s = %s" % (CHn, CHq))
    cfD = cn.st("eqeltrrid", [cbq, cfDn], "%s e. %s" % (CHq, FD))
    CUB = lambda e, r: "( %s -> A. q e. %s ( KAw ` <. %s , <. %s , q >. >. ) = ( %s ` q ) )" % (KPS(e, NYKK), KXT(e, NYKK, "S", r, "U"), k28d.KCU(e, NYKK, CHq, "S", r, "U"), NYKK, CHq)
    cu0 = cn.st("sylc", [Ln(nY, "%s e. _om" % NYKK), cn.st("jca", [cn.st("jca", [Ln(sS, "S e. %s" % D1), Ln(sU, "U e. %s" % D3)], "( S e. %s /\\ U e. %s )" % (D1, D3)), cfD], "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, CHq, FD)),
                         p.st("kcuapp", [], "( %s e. _om -> ( ( ( S e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NYKK, D1, D3, CHq, FD, D2, CUB("e", "r")))],
                 "A. e e. KEx A. r e. %s %s" % (D2, CUB("e", "r")))
    cu1 = rsp_at(p, cn, "e", DMK, "KEx", lambda e: "A. r e. %s %s" % (D2, CUB(e, "r")), cu0, Ln(dK, "%s e. KEx" % DMK))
    cu2 = rsp_at(p, cn, "r", ZLn("K"), D2, lambda r: CUB(DMK, r), cu1, Ln(zD, "%s e. %s" % (ZLn("K"), D2)))
    cu3 = cn.st("mpd", [Ln(kpdk, KPS(DMK, NYKK)), cu2], "A. q e. %s ( KAw ` <. %s , <. %s , q >. >. ) = ( %s ` q )" % (KXT(DMK, NYKK, "S", ZLn("K"), "U"), KCUq, NYKK, CHq))
    cu4 = rsp_at(p, cn, "q", XVm, KXT(DMK, NYKK, "S", ZLn("K"), "U"), lambda q: "( KAw ` <. %s , <. %s , %s >. >. ) = ( %s ` %s )" % (KCUq, NYKK, q, CHq, q), cu3, Ln(xv, XVX))
    fbV = cn.st("syl", [Ln(fL, "F e. LW"), p.st("imaexg", [], "( F e. LW -> %s e. _V )" % FB)], "%s e. _V" % FB)
    cq = cn.st("syl2anc", [Ln(xvD, "%s e. %s" % (XVm, D2)), fbV, p.st("fvmptg", [p.st("!cong", [], "( q' = %s -> ( F \" { <. K , ( q' KTu %s ) >. } ) = %s )" % (XVm, NYKK, FB)), p.st("eqid", [], "%s = %s" % (CHq, CHq))],
                                                                  "( ( %s e. %s /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (XVm, D2, FB, CHq, XVm, FB))], "( %s ` %s ) = %s" % (CHq, XVm, FB))
    gn = cn.st("eqtr4d", [cn.st("eqtrd", [cn.st("eqtrd", [cn.st("eqtrd", [kn1, kn2], "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. )" % (IN1, NYKK, SQ0, KCUq, NYKK, XVm)), cu4],
                                                    "( KAw ` <. %s , <. %s , %s >. >. ) = ( %s ` %s )" % (IN1, NYKK, SQ0, CHq, XVm)), cq], "( KAw ` <. %s , <. %s , %s >. >. ) = %s" % (IN1, NYKK, SQ0, FB)),
                          cn.st("iffalsed", [npr], "%s = %s" % (FA, FB))], TG)
    fa = p.st("pm2.61dan", [gp, gn], "( %s -> %s )" % (c.H, TG))
    kban = c.st("eqtrd", [kb2_, fa], "%s = %s" % (KI(BAN, Q3), FA))
    # ------------------------------------------------------------ assembly
    MV = MOTVg(FB)
    MV0 = "( ( KAw ` <. %s , <. %s , %s >. >. ) \" { %s } )" % (MOm(TGK_), Qq, LRX, FA)
    assert TGK_ not in LRX and TGK_ not in FA and MV0.replace(TGK_, TAGF) == MV, MV
    mv = c.st("syl", [c.st("eqcomd", [tgF], "%s = %s" % (TGK_, TAGF)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (TGK_, TAGF, MV0, MV))], "%s = %s" % (MV0, MV))
    k1 = c.st("eqtrd", [kiav, c.st("imaeq12d", [c.st("eqtrd", [krs3, kx], "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(RSN, Q3), MOm(TGK_), Qq, LRX)), c.st("sneqd", [kban], "{ %s } = { %s }" % (KI(BAN, Q3), FA))],
                                   "( %s \" { %s } ) = %s" % (KI(RSN, Q3), KI(BAN, Q3), MV0))], "%s = %s" % (KI(CODN, Q3), MV0))
    k1 = c.st("eqtrd", [k1, mv], "%s = %s" % (KI(CODN, Q3), MV))
    gin = c.st("eleqtrrd", [hgb, k1], "( G \" { %s } ) e. %s" % (BBm, KI(CODN, Q3)))
    gin2 = c.st("eqeltrd", [gbq, gin], "( G \" { %s } ) e. %s" % (BQ, KI(CODN, Q3)))
    c.st("eleqtrrd", [gin2, ce], KIHQ_C)
    p.done()


if __name__ == "__main__":
    gen_kmzlxt(upto=True)
    gen_kmihq()
    open("k42j.msrc", "w").write("\n".join(kh.L) + "\n")
