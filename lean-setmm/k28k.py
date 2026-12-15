#!/usr/bin/env python3
"""Step 4b (k28, eleventh part): ` kihq ` , the value of the body of the
induction hypothesis of recursive field ` K ` at a valuation ` Q ` reached
through its binders.  ` Q ` is read back ( ` kxtbk ` , ` kihbase ` ) as a
valuation ` V ` of the field's domain at the type's levels on top of the
fields' valuation ` ZLn ( K ) ` ; ` kchild ` gives the branch
` <. K , ( V KTu NY ) >. ` of the label, its codomain's index values and the
child ` F " { branch } ` .  The body of the induction hypothesis is the
motive applied to the index arguments and to the field applied to its
binders; at ` Q ` the motive variable has the value ` O ` , the index
arguments the child's root index values, and the field applied to its
binders the child (Type) or ` (/) ` (Prop).  So the body's value is the
motive's value at the child, which holds the children's value
` G " { branch } ` ( hypothesis ` HG ` ).  Writes k28k.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, KI, up, trep, rw
from k13c import ral_intro, rsp_at
from k15d import KIg
from k16a import BD, DM, LIFT, INSL, RS
from k16b import USp, KLO
from k24a import KXT, SH, KSB, RX, CX, ROOT, RP, NY, LB, PAR, DM as DM3
from k24b import Aa, Pp, Qq, Mm, NN, G3, G3R, g3_at
from k24n import dmK, NYK, BK as B1f, SPKb, TYKb, xtsh2
import k28c
from k28c import BL, RPJ, UTt, CJ, fJ, BJ, PF, KCHILD_H, KCHILD_C
import k28d
from k28d import KZL_CTX, ZLn, XTh, XTy, RBy, HB1p, HCODp, SPKp, TYKp, HF, INV, KIAk, CHFb, PRs, BRX, CLn
from k28f import FLD
import k27h as H
import k28h
from k28j import (SBK, LL, YL, IFK, Y2, HSH, W1b, W1, KIHB_H, KIHB_C, KBKD_H, KBKD_C, DMK, NYKK, B1, INSD, LIFTD, BKK, NYm, BDBK, DMLK)
from karith import Arith

BKL = LIFT(LIFTD, LL, "(/)")
SGGs = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` s ) )" % USp
SGEQ = "%s = S" % SGGs
MOTVg = lambda w: "( ( KAw ` <. O , <. %s , ( l' e. _om |-> ( %s ` l' ) ) >. >. ) \" { if ( %s , (/) , %s ) } )" % (Qq, RX("D", "S", "T", "Z", ROOT(w)), PRs, w)
HG = "A. b e. %s ( G \" { b } ) e. %s" % (BRX, MOTVg("( F \" { b } )"))
W2 = "( W ` ( %s +o J ) ) = O" % fJ
Q3 = "<. s , <. Q , U >. >."
CODm = H.CODIH("J", "K", "R", "m'")
KIHQ_H = (KZL_CTX, (("s e. %s" % D1, SGEQ, HG), ("W e. %s" % D2, W1, W2), ("K e. %s" % RPJ, "K e. %s" % fJ)),
          (("R e. _om", "H e. %s" % D2, HSH), "Q e. %s" % KXT(BKK, NYm, "s", "H", "U")))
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


def gen_kihq():
    p = P("kihq", "The body of the induction hypothesis of a recursive field, at a valuation reached "
          "through its binders, holds the children's value at the corresponding branch: it is "
          "the motive's value at the child.")
    c = Ctx(p, KIHQ_H)
    g = c.get
    sS, sT, sU, sD, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("J e. %s" % Mm)
    g3, g3r, mO = g(G3), g(G3R), g("%s e. _om" % Mm)
    sP, sQ = g("%s e. _om" % Pp), g("%s e. _om" % Qq)
    sZ, cK, kpc, fL, hf = g("Z e. %s" % D2), g("%s e. KEx" % CJ), g(KPS(CJ, PF)), g("F e. LW"), g(HF)
    hb1, hcd, spk, tyk = g(HB1p), g(HCODp), g(SPKp), g(TYKp)
    ss, sgeq, hg = g("s e. %s" % D1), g(SGEQ), g(HG)
    sW, w1, w2 = g("W e. %s" % D2), g(W1), g(W2)
    kR, kF = g("K e. %s" % RPJ), g("K e. %s" % fJ)
    sR, sH, hsh, qX0 = g("R e. _om"), g("H e. %s" % D2), g(HSH), g("Q e. %s" % KXT(BKK, NYm, "s", "H", "U"))
    yP = g("Y e. ~P _om")
    agr = g("A. o e. Y ( T ` o ) = ( U ` o )")
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    sJ = c.st("syl2anc", [jM, mO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    sK = c.st("syl2anc", [kF, fO, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    sj = c.st("syl", [sJ, p.st("peano2", [], "( J e. _om -> suc J e. _om )")], "suc J e. _om")
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, k), NY(DM3("D", o, k)), KPS(DM3("D", o, k), NY(DM3("D", o, k)), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (RP("D", o), G3Rb(o, "k")), g3r, jM)
    gK = rsp_at(p, c, "k", "K", RPJ, lambda k: G3Rb("J", k), gJ, kR)
    dK, nY, kpd = c.st("simp1d", [gK], "%s e. KEx" % DMK), c.st("simp2d", [gK], "%s e. _om" % NYKK), c.st("simp3d", [gK], KPS(DMK, NYKK, "j"))
    kpdk = c.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DMK, DMK))],
                                    "( %s <-> %s )" % (KPS(DMK, NYKK, "j"), KPS(DMK, NYKK)))], KPS(DMK, NYKK))
    # ------------------------------------------------------------ syntax of the induction hypothesis's domain
    kb = kasm.apply(p, c, "kbkdom", KBKD_H, KBKD_C, {"J e. _om": sJ, "%s e. _om" % fJ: fO, "%s e. KEx" % DMK: dK, "%s e. _om" % NYKK: nY, KPS(DMK, NYKK): kpdk})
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
    A = Arith(p, c, {SBK: sB, "R": sR, "J": sJ, "K": sK, NYKK: nY, fJ: fO})
    lO = A.mem(LL)
    # ------------------------------------------------------------ Q read back as a valuation of the field's domain
    mB = {"E": DMK, "G": USp, "A": "suc J", "K": "K", "L": LL, "N": NYKK, "S": "s", "Y": "H", "T": "U", "X": "Q"}
    XBC = tsub(k28h.KXTBK_C, mB)
    XVm = tsub(k28h.XV, mB)
    Y2m = tsub(k28h.Y2, mB)
    assert Y2m == Y2, (Y2m, Y2)
    assert XBC == "%s e. %s" % (XVm, KXT(DMK, NYKK, SGGs, Y2, "U")), XBC
    xb = kasm.apply(p, c, "kxtbk", tinst(k28h.KXTBK_H, mB), XBC, {"%s e. KEx" % DMK: dK, "%s e. _om" % NYKK: nY, KPS(DMK, NYKK): kpdk, "%s e. %s" % (USp, KLO): us,
                                                                   "suc J e. _om": sj, "K e. _om": sK, "%s e. _om" % LL: lO, QXL: qXL})
    ib = kasm.apply(p, c, "kihbase", KIHB_H, KIHB_C, {"J e. _om": sJ, "%s e. _om" % fJ: fO})
    CTXs = tstr(KZL_CTX)
    zla = p.st("ralrimiva", [p.st("kzlm", [], "( ( %s /\\ t e. suc %s ) -> %s )" % (CTXs, fJ, CLn("t")))], "( %s -> A. t e. suc %s %s )" % (CTXs, fJ, CLn("t")))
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
    cdK = at_K(hcd, HCODp, lambda k, h: "A. y' e. %s A. x e. %s %s = %s" % (XTy(k, h), Qq, KIAk(k, "x", "y'", "T"), KIAk(k, "x", RBy(k, "y'", h), UTt)))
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
    miss = kasm.missing(c, KCH_H, facts)
    assert not miss, miss
    kc = kasm.apply(p, c, "kchild", KCH_H, KCH_C, facts)
    BBm = "<. K , ( %s KTu %s ) >." % (XVm, NYKK)
    Wqm = tsub(k28c.Wq, mK)
    CXBm = CX("D", "S", "T", "Z", "<. X , %s >." % BBm)
    IXm = "( i e. %s |-> ( %s ` i ) ) = %s" % (Qq, Wqm, CXBm)
    IXVm = tsub(k28c.IXV, mK)
    bb = c.st("simp1d", [kc], "%s e. %s" % (BBm, BRX))
    w3 = c.st("simp3d", [kc], "( %s = Z /\\ %s /\\ %s )" % (PAR("D", Wqm), IXm, IXVm))
    ixv = c.st("simp3d", [w3], IXVm)
    KIA = lambda x: KIg("( %s KAg %s )" % (B1, x), XVm, "T")
    assert IXVm == "( i e. %s |-> %s ) = %s" % (Qq, KIA("i"), CXBm)
    FB = "( F \" { %s } )" % BBm
    hfb = rsp_at(p, c, "b", BBm, BRX, lambda b: INV("X", "F", b), hf, bb)
    RXF = RX("D", "S", "T", "Z", ROOT(FB))
    rxe = c.st("simprd", [hfb], "%s = %s" % (RXF, CXBm))
    rxm = c.st("eqtr4d", [rxe, ixv], "%s = ( i e. %s |-> %s )" % (RXF, Qq, KIA("i")))
    hgb = rsp_at(p, c, "b", BBm, BRX, lambda b: "( G \" { %s } ) e. %s" % (b, MOTVg("( F \" { %s } )" % b)), hg, bb)
    # ------------------------------------------------------------ the branch: ( Q KTu NY ) = ( V KTu NY )
    MAPLu = "( l e. _om |-> ( Q ` if ( l e. %s , l , ( %s +o l ) ) ) )" % (NYKK, LL)
    KN = "( K +o %s )" % NYKK
    assert XVm == "( m e. _om |-> ( %s ` if ( m e. %s , m , ( suc J +o m ) ) ) )" % (MAPLu, KN), XVm
    nkn = c.st("syl2anc", [nY, sK, p.st("nnaword2", [], "( ( %s e. _om /\\ K e. _om ) -> %s C_ %s )" % (NYKK, NYKK, KN))], "%s C_ %s" % (NYKK, KN))

    def xv_at(cc, ch, a, aN):
        """( cc.H -> ( XVm ` a ) = ( Q ` a ) ) for a e. NYKK"""
        L = lambda lab, s_: up(p, lab, s_, ch)
        aO = cc.st("syl2anc", [aN, L(nY, "%s e. _om" % NYKK), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (a, NYKK, NYKK, a))], "%s e. _om" % a)
        IF1 = lambda x: "if ( %s e. %s , %s , ( suc J +o %s ) )" % (x, KN, x, x)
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
    CODN = CODm.replace(NYm, NYKK)
    assert NYm not in CODN
    IDXh = "( ( ( %s +o R ) +o %s ) +o J )" % (NYKK, fJ)
    hdN = "<. (/) , %s >." % IDXh
    SBs = KSB(fJ, "suc K")
    IDXf = "( ( %s +o R ) +o %s )" % (NYKK, SBs)
    fldN = "<. (/) , %s >." % IDXf
    BDs = BD(BKK, NYKK)
    RSN = RS(BDs, Qq, hdN)
    BAN = H.BA(fldN, "(/)", NYKK)
    assert CODN == "<. 3o , <. %s , %s >. >." % (RSN, BAN), CODN
    ce = c.st("syl", [ny, p.st("!cong", [], "( %s = %s -> %s = %s )" % (NYm, NYKK, KI(CODm, Q3), KI(CODN, Q3)))], "%s = %s" % (KI(CODm, Q3), KI(CODN, Q3)))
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
    FJ = "( %s +o J )" % fJ
    khd = c.st("eqtrd", [c.st("eqtrd", [kibv(IDXh), q_to_w(IDXh, FJ)], "%s = ( W ` %s )" % (KI(hdN, Q3), FJ)), w2], "%s = O" % KI(hdN, Q3))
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
    X2 = LIFT(X1, "suc J", KN)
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
    fL1 = lambda x: LIFT(x, "suc J", KN)
    fL2 = lambda x: LIFT(x, LL, NYKK)
    knO = A.mem(KN)
    sp1, ag1 = spstep("kspis", ("%s e. %s" % (USp, KLO), us), B1, X1, fI, b1K, spq)
    x1K = c.st("syl2anc", [b1K, us, p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (B1, USp, KLO, X1))], "%s e. KEx" % X1)
    sp2, ag2 = spstep("kspls", ("( suc J e. _om /\\ %s e. _om )" % KN, c.st("jca", [sj, knO], "( suc J e. _om /\\ %s e. _om )" % KN)), X1, X2, fL1, x1K, sp1)
    x2K = c.st("syl3anc", [x1K, sj, knO, p.st("kliftex", [], "( ( %s e. KEx /\\ suc J e. _om /\\ %s e. _om ) -> %s e. KEx )" % (X1, KN, X2))], "%s e. KEx" % X2)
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
    krs3, KRS3 = rw(p, c, krs2, "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(RSN, Q3), KI(hdN, Q3), Qq, IDXF), khd, KI(hdN, Q3), "O")
    # ------------------------------------------------------------ the index arguments' values: the child's root index values
    exB1 = c.st("simprd", [c.st("syl3anc", [b1K, c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN), sph,
                                            p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (B1, NN, SPH, B1, NN, NN, B1))],
                                "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (B1, NN, NN, B1))], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, B1))
    exBD = c.st("simprd", [c.st("syl3anc", [bdK, sQ, spB, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (BDs, Qq, SPQ(BDs), BDs, Qq, Qq, BDs))],
                                "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (BDs, Qq, Qq, BDs))], "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, BDs))
    LRX = "( l' e. _om |-> ( %s ` l' ) )" % RXF
    RXM = "( i e. %s |-> %s )" % (Qq, KIA("i"))

    def rx_lw(cv):
        ch = [c.H, cv.H]
        L = lambda lab, s_: up(p, lab, s_, ch)
        lO = cv.get("n e. _om")
        e1 = cv.st("fveq1d", [L(rxm, "%s = %s" % (RXF, RXM))], "( %s ` n ) = ( %s ` n )" % (RXF, RXM))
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
        return cv.st("eqeltrd", [e1, gg], "( %s ` n ) e. LW" % RXF)
    lrxn = fd2(p, c, "n", "( %s ` n )" % RXF, rx_lw)
    cbn = p.st("cbvmptv", [p.st("!cong", [], "( n = l' -> ( %s ` n ) = ( %s ` l' ) )" % (RXF, RXF))], "( n e. _om |-> ( %s ` n ) ) = %s" % (RXF, LRX))
    lrxD = c.st("eqeltrrid", [cbn, lrxn], "%s e. %s" % (LRX, D2))
    bdV = c.st("elexd", [bdK], "%s e. _V" % BDs)
    idD = c.st("syl2anc", [c.st("3jca", [ss, qD, sU], "( s e. %s /\\ Q e. %s /\\ U e. %s )" % (D1, D2, D3)), bdV,
                           p.st("kargsd2", [], "( ( ( s e. %s /\\ Q e. %s /\\ U e. %s ) /\\ %s e. _V ) -> %s e. %s )" % (D1, D2, D3, BDs, IDXF, D2))], "%s e. %s" % (IDXF, D2))
    MAPLv = "( v e. _om |-> ( Q ` if ( v e. %s , v , ( %s +o v ) ) ) )" % (NYKK, LL)
    cbl = p.st("cbvmptv", [p.st("!cong", [], "( v = l -> ( Q ` if ( v e. %s , v , ( %s +o v ) ) ) = ( Q ` if ( l e. %s , l , ( %s +o l ) ) ) )" % (NYKK, LL, NYKK, LL))], "%s = %s" % (MAPLv, MAPLu))
    XVv = "( v e. _om |-> ( %s ` if ( v e. %s , v , ( suc J +o v ) ) ) )" % (MAPLu, KN)
    cbm = p.st("cbvmptv", [p.st("!cong", [], "( v = m -> ( %s ` if ( v e. %s , v , ( suc J +o v ) ) ) = ( %s ` if ( m e. %s , m , ( suc J +o m ) ) ) )" % (MAPLu, KN, MAPLu, KN))], "%s = %s" % (XVv, XVm))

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
        a2K = ca.st("syl3anc", [a1K, L(sj, "suc J e. _om"), L(knO, "%s e. _om" % KN), p.st("kliftex", [], "( ( %s e. KEx /\\ suc J e. _om /\\ %s e. _om ) -> %s e. KEx )" % (A1, KN, A2_))], "%s e. KEx" % A2_)
        sQU = ca.st("3jca", [L(ss, "s e. %s" % D1), L(qD, "Q e. %s" % D2), L(sU, "U e. %s" % D3)], "( s e. %s /\\ Q e. %s /\\ U e. %s )" % (D1, D2, D3))
        l2 = ca.st("syl3anc", [a2K, ca.st("jca", [L(lO, "%s e. _om" % LL), L(nY, "%s e. _om" % NYKK)], "( %s e. _om /\\ %s e. _om )" % (LL, NYKK)), sQU,
                               p.st("kilift", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ %s e. _om ) /\\ ( s e. %s /\\ Q e. %s /\\ U e. %s ) ) -> %s = %s )" % (A2_, LL, NYKK, D1, D2, D3, KI(EA, Q3), KI(A2_, "<. s , <. %s , U >. >." % MAPLv)))],
                    "%s = %s" % (KI(EA, Q3), KI(A2_, "<. s , <. %s , U >. >." % MAPLv)))
        l2b, L2B = rw(p, ca, l2, "%s = %s" % (KI(EA, Q3), KI(A2_, "<. s , <. %s , U >. >." % MAPLv)), ca.st("a1i", [cbl], "%s = %s" % (MAPLv, MAPLu)), MAPLv, MAPLu)
        sMU = ca.st("3jca", [L(ss, "s e. %s" % D1), L(mlD, "%s e. %s" % (MAPLu, D2)), L(sU, "U e. %s" % D3)], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, MAPLu, D2, D3))
        l1 = ca.st("syl3anc", [a1K, ca.st("jca", [L(sj, "suc J e. _om"), L(knO, "%s e. _om" % KN)], "( suc J e. _om /\\ %s e. _om )" % KN), sMU,
                               p.st("kilift", [], "( ( %s e. KEx /\\ ( suc J e. _om /\\ %s e. _om ) /\\ ( s e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s = %s )" % (A1, KN, D1, MAPLu, D2, D3, KI(A2_, "<. s , <. %s , U >. >." % MAPLu), KI(A1, "<. s , <. %s , U >. >." % XVv)))],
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
        g1 = ca.st("syl", [aO, p.st("fvmpt", [p.st("!cong", [], "( l' = a -> ( %s ` l' ) = ( %s ` a ) )" % (RXF, RXF)), p.st("eqid", [], "%s = %s" % (LRX, LRX)), p.st("fvex", [], "( %s ` a ) e. _V" % RXF)],
                                   "( a e. _om -> ( %s ` a ) = ( %s ` a ) )" % (LRX, RXF))], "( %s ` a ) = ( %s ` a )" % (LRX, RXF))
        g2 = ca.st("fveq1d", [L(rxm, "%s = %s" % (RXF, RXM))], "( %s ` a ) = ( %s ` a )" % (RXF, RXM))
        g3_ = ca.st("syl", [aQ, p.st("fvmpt", [p.st("!cong", [], "( i = a -> %s = %s )" % (KIA("i"), KIA("a"))), p.st("eqid", [], "%s = %s" % (RXM, RXM)), p.st("fvex", [], "%s e. _V" % KIA("a"))],
                                     "( a e. %s -> ( %s ` a ) = %s )" % (Qq, RXM, KIA("a")))], "( %s ` a ) = %s" % (RXM, KIA("a")))
        gl = ca.st("eqtrd", [ca.st("eqtrd", [g1, g2], "( %s ` a ) = ( %s ` a )" % (LRX, RXM)), g3_], "( %s ` a ) = %s" % (LRX, KIA("a")))
        return ca.st("eqtr4d", [ch_, gl], "( %s ` a ) = ( %s ` a )" % (IDXF, LRX))
    agi = ral_intro(p, c, "o", "a", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (IDXF, o, LRX, o), idx_at)
    oV = c.st("eqeltrrd", [w2, c.st("a1i", [p.st("fvex", [], "( W ` %s ) e. _V" % FJ)], "( W ` %s ) e. _V" % FJ)], "O e. _V")

    def kawext(cc, N, Nl, Y, Yl, a, al, b, bl, agl):
        BODY = lambda a_, b_: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> ( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (N, b_, Y, a_, N, b_, a_, N, Y)
        k = cc.st("sylc", [Nl, Yl, p.st("kawext", [], "( %s e. _om -> ( %s e. %s -> A. a e. _V A. b e. %s %s ) )" % (N, Y, D2, D2, BODY("a", "b")))], "A. a e. _V A. b e. %s %s" % (D2, BODY("a", "b")))
        k1 = rsp_at(p, cc, "a", a, "_V", lambda a_: "A. b e. %s %s" % (D2, BODY(a_, "b")), k, al)
        k2 = rsp_at(p, cc, "b", b, D2, lambda b_: BODY(a, b_), k1, bl)
        return cc.st("mpd", [agl, k2], "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. )" % (a, N, b, a, N, Y))
    kx = kawext(c, Qq, sQ, LRX, lrxD, "O", oV, IDXF, idD, agi)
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
    IFS = "if ( %s e. %s , %s , ( suc J +o %s ) )" % (SBs, fJ, SBs, SBs)
    w1t = c.st("eqtr3d", [c.st("fveq2d", [c.st("iftrued", [sbF], "%s = %s" % (IFS, SBs))], "( W ` %s ) = ( W ` %s )" % (IFS, SBs)), w1s], "( W ` %s ) = ( %s ` %s )" % (SBs, ZLn(fJ), SBs))
    sK1 = c.st("syl", [sK, p.st("peano2", [], "( K e. _om -> suc K e. _om )")], "suc K e. _om")
    ZS = ZLn("( suc K +o %s )" % SBs)
    zs = c.st("syl2anc", [sK1, sbO, p.st("kzlsh", [], "( ( suc K e. _om /\\ %s e. _om ) -> A. w e. _om ( %s ` ( w +o %s ) ) = ( %s ` w ) )" % (SBs, ZS, SBs, ZLn("suc K")))],
              "A. w e. _om ( %s ` ( w +o %s ) ) = ( %s ` w )" % (ZS, SBs, ZLn("suc K")))
    zs0 = rsp_at(p, c, "w", "(/)", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (ZS, w, SBs, ZLn("suc K"), w), zs, z0)
    inv = c.st("syl2anc", [fO, kF, p.st("ksbinvg", [], "( ( %s e. _om /\\ K e. %s ) -> ( suc K +o %s ) = %s )" % (fJ, fJ, SBs, fJ))], "( suc K +o %s ) = %s" % (SBs, fJ))
    zs1, ZS1 = rw(p, c, zs0, "( %s ` ( (/) +o %s ) ) = ( %s ` (/) )" % (ZS, SBs, ZLn("suc K")), inv, "( suc K +o %s )" % SBs, fJ)
    zs2, ZS2 = rw(p, c, zs1, ZS1, c.st("syl", [sbO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (SBs, SBs, SBs))], "( (/) +o %s ) = %s" % (SBs, SBs)), "( (/) +o %s )" % SBs, SBs)
    FK = FLD("K")
    ZC = "( %s KCons %s )" % (ZLn("K"), FK)
    zsu = c.st("syl", [sK, p.st("kzlsuc", [], "( K e. _om -> %s = %s )" % (ZLn("suc K"), ZC))], "%s = %s" % (ZLn("suc K"), ZC))
    from k28f import fld_ex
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
    assert MV == "( ( KAw ` <. O , <. %s , %s >. >. ) \" { %s } )" % (Qq, LRX, FA), MV
    k1 = c.st("eqtrd", [kiav, c.st("imaeq12d", [c.st("eqtrd", [krs3, kx], "%s = ( KAw ` <. O , <. %s , %s >. >. )" % (KI(RSN, Q3), Qq, LRX)), c.st("sneqd", [kban], "{ %s } = { %s }" % (KI(BAN, Q3), FA))],
                                   "( %s \" { %s } ) = %s" % (KI(RSN, Q3), KI(BAN, Q3), MV))], "%s = %s" % (KI(CODN, Q3), MV))
    gin = c.st("eleqtrrd", [hgb, k1], "( G \" { %s } ) e. %s" % (BBm, KI(CODN, Q3)))
    gin2 = c.st("eqeltrd", [gbq, gin], "( G \" { %s } ) e. %s" % (BQ, KI(CODN, Q3)))
    c.st("eleqtrrd", [gin2, ce], KIHQ_C)
    p.done()


FQb = lambda v: "( %s e. %s |-> ( G \" { <. K , ( %s KTu %s ) >. } ) )" % (v, D2, v, NYKK)
FQ = FQb("q")
IHMK = H.IHm("J", "K", "R")
H3 = "<. s , <. H , U >. >."
KCUV = lambda F: "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. H , U >. >. >. >. )" % (IHMK, NYm, F)
KIHV_H = (KZL_CTX, (("s e. %s" % D1, SGEQ, HG), ("W e. %s" % D2, W1, W2), ("K e. %s" % RPJ, "K e. %s" % fJ, "G e. LW")), ("R e. _om", "H e. %s" % D2, HSH))
KIHV_C = "%s e. ( %s i^i LW )" % (KCUV(FQ), KI(IHMK, H3))
KIHK_H = (KZL_CTX, ("K e. %s" % RPJ, "K e. %s" % fJ), "R e. _om")


def gen_kihk():
    from k27d import KIHEX_H, KIHEX_C
    from k28j import KBKD_C3, LJJ, BDL
    p = P("kihk", "The induction hypothesis of a recursive field in the step of the recursor's value "
          "is an expression whose first binder types are those of the lifted field domain, with "
          "the motive at the codomain's arguments as its body ( ` kihex ` at the field's domain).")
    c = Ctx(p, KIHK_H)
    g = c.get
    sS, sT, sU, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("J e. %s" % Mm)
    g3, g3r, mO = g(G3), g(G3R), g("%s e. _om" % Mm)
    sP, sQ = g("%s e. _om" % Pp), g("%s e. _om" % Qq)
    spk = g(SPKp)
    kR, kF = g("K e. %s" % RPJ), g("K e. %s" % fJ)
    sR = g("R e. _om")
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    sJ = c.st("syl2anc", [jM, mO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    sK = c.st("syl2anc", [kF, fO, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    sj = c.st("syl", [sJ, p.st("peano2", [], "( J e. _om -> suc J e. _om )")], "suc J e. _om")
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, k), NY(DM3("D", o, k)), KPS(DM3("D", o, k), NY(DM3("D", o, k)), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (RP("D", o), G3Rb(o, "k")), g3r, jM)
    gK = rsp_at(p, c, "k", "K", RPJ, lambda k: G3Rb("J", k), gJ, kR)
    dK, nY, kpd = c.st("simp1d", [gK], "%s e. KEx" % DMK), c.st("simp2d", [gK], "%s e. _om" % NYKK), c.st("simp3d", [gK], KPS(DMK, NYKK, "j"))
    kpdk = c.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DMK, DMK))],
                                    "( %s <-> %s )" % (KPS(DMK, NYKK, "j"), KPS(DMK, NYKK)))], KPS(DMK, NYKK))
    kb = kasm.apply(p, c, "kbkdom", KBKD_H, KBKD_C, {"J e. _om": sJ, "%s e. _om" % fJ: fO, "%s e. KEx" % DMK: dK, "%s e. _om" % NYKK: nY, KPS(DMK, NYKK): kpdk})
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
    f1 = c.st("syl2anc", [c.st("jca", [sj, knO], "( suc J e. _om /\\ %s e. _om )" % KN), x1K,
                          p.st("kliftfst", [], "( ( ( suc J e. _om /\\ %s e. _om ) /\\ %s e. KEx ) -> ( 1st ` %s ) = ( 1st ` %s ) )" % (KN, X1, BDL, X1))], "( 1st ` %s ) = ( 1st ` %s )" % (BDL, X1))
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
    sp2 = spstep("kspls", ("( suc J e. _om /\\ %s e. _om )" % KN, c.st("jca", [sj, knO], "( suc J e. _om /\\ %s e. _om )" % KN)), X1, BDL, lambda x: LIFT(x, "suc J", KN), x1K, sp1)
    spD, _ = rw(p, c, sp2, SPQ(BDL), c.st("eqcomd", [bdDL], "%s = %s" % (BDL, BD(DMLK, NYKK))), BDL, BD(DMLK, NYKK))
    # the induction hypothesis as an expression (kihex)
    mE = {"E": "K", "N": NYKK}
    KH = tinst(KIHEX_H, mE)
    KC = tsub(KIHEX_C, mE)
    import k27d
    facts = {"J e. _om": sJ, "%s e. KEx" % LJJ: ljK, "%s e. _om" % fJ: fO, KPS(LJJ, fJ): kpLJ, "%s e. _om" % NYKK: nY, KPS(DMLK, NYKK): kpDL,
             "-. %s" % k27d.FIVE(DMLK, NYKK): nf, k27d.SPA(BD(DMLK, NYKK), Qq): spD}
    miss = kasm.missing(c, KH, facts)
    assert not miss, miss
    ke = kasm.apply(p, c, "kihex", KH, KC, facts)
    p.done()


def gen_kihv():
    from k27d import KIHEX_H, KIHEX_C
    p = P("kihv", "The value of the induction hypothesis of a recursive field, the iterated lambda over "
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
    ke = kasm.apply(p, c, "kihk", KIHK_H, KC, {})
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
        kq = kasm.apply(p, ca, "kihq", tinst(KIHQ_H, mQ), tsub(KIHQ_C, mQ), {"a e. %s" % XB: aB})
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
KNRRP_H = (("D e. _V", "%s e. _om" % Pp, "J e. _om"), ("%s e. KEx" % CJ, "%s e. _om" % fJ, KPS(CJ, NJ)), "K e. %s" % fJ)
NSs = H.NS
KNRRP_C = "( -. %s -> K e. %s )" % (H.NOREC("J", "K"), RPJ)


def gen_knrrp():
    from k16b import Cp as Cpf
    from k28d import dm_kex
    p = P("knrrp", "A field of a minor premise whose domain mentions the type former is a recursive field.")
    c = Ctx(p, KNRRP_H)
    g = c.get
    sD, sP, sJ, cK, sF, kpC, kF = g("D e. _V"), g("%s e. _om" % Pp), g("J e. _om"), g("%s e. KEx" % CJ), g("%s e. _om" % fJ), g(KPS(CJ, NJ)), g("K e. %s" % fJ)
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    sK = c.st("syl2anc", [kF, sF, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    sj = c.st("syl", [sJ, p.st("peano2", [], "( J e. _om -> suc J e. _om )")], "suc J e. _om")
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
    n1 = c.st("syl2anc", [c.st("jca", [idK, sj], "( %s e. KEx /\\ suc J e. _om )" % INSD), c.st("jca", [nsp, sK], "( %s e. ~P _om /\\ K e. _om )" % NSs),
                          p.st("knmlift", [], "( ( ( %s e. KEx /\\ suc J e. _om ) /\\ ( %s e. ~P _om /\\ K e. _om ) ) -> %s = %s )" % (INSD, NSs, NM(LIFTD), NM(INSD)))], "%s = %s" % (NM(LIFTD), NM(INSD)))
    LWO = "( LW ^m _om )"
    usl = c.st("mpd", [us, c.st("a1i", [p.st("sseli", [p.st("kulvmap", [], "%s C_ %s" % (KLO, LWO))], "( %s e. %s -> %s e. %s )" % (USp, KLO, USp, LWO))], "( %s e. %s -> %s e. %s )" % (USp, KLO, USp, LWO))], "%s e. %s" % (USp, LWO))
    n2 = c.st("syl2anc", [c.st("jca", [usl, nsp], "( %s e. %s /\\ %s e. ~P _om )" % (USp, LWO, NSs)), dK,
                          p.st("knminsl", [], "( ( ( %s e. %s /\\ %s e. ~P _om ) /\\ %s e. KEx ) -> %s = %s )" % (USp, LWO, NSs, DMK, NM(INSD), NM(DMK)))], "%s = %s" % (NM(INSD), NM(DMK)))
    n0 = c.st("syl", [dml, p.st("!cong", [], "( %s = %s -> %s = %s )" % (DMLK, LIFTD, NM(DMLK), NM(LIFTD)))], "%s = %s" % (NM(DMLK), NM(LIFTD)))
    nn = c.st("eqtrd", [c.st("eqtrd", [n0, n1], "%s = %s" % (NM(DMLK), NM(INSD))), n2], "%s = %s" % (NM(DMLK), NM(DMK)))
    assert H.NOREC("J", "K") == "%s = 1o" % NM(DMLK)
    bi = c.st("syl", [nn, p.st("!cong", [], "( %s = %s -> ( %s = 1o <-> %s = 1o ) )" % (NM(DMLK), NM(DMK), NM(DMLK), NM(DMK)))], "( %s = 1o <-> %s = 1o )" % (NM(DMLK), NM(DMK)))
    RAB = "{ k e. %s | -. %s = 1o }" % (fJ, NM(DM3("D", "J", "k")))
    rp = c.st("syl2anc", [sD, c.st("elexd", [sJ], "J e. _V"), p.st("krpval", [], "( ( D e. _V /\\ J e. _V ) -> %s = %s )" % (RPJ, RAB))], "%s = %s" % (RPJ, RAB))
    er = p.st("elrab", [p.st("!cong", [], "( k = K -> ( -. %s = 1o <-> -. %s = 1o ) )" % (NM(DM3("D", "J", "k")), NM(DMK)))], "( K e. %s <-> ( K e. %s /\\ -. %s = 1o ) )" % (RAB, fJ, NM(DMK)))
    c2 = Ctx(p, (c.t, "-. %s" % H.NOREC("J", "K")))
    ch2 = [c.H, c2.H]
    nr = c2.st("mtbid", [c2.get("-. %s" % H.NOREC("J", "K")), up(p, bi, "( %s = 1o <-> %s = 1o )" % (NM(DMLK), NM(DMK)), ch2)], "-. %s = 1o" % NM(DMK))
    kr = c2.st("mpbird", [c2.st("jca", [up(p, kF, "K e. %s" % fJ, ch2), nr], "( K e. %s /\\ -. %s = 1o )" % (fJ, NM(DMK))), c2.st("a1i", [er], "( K e. %s <-> ( K e. %s /\\ -. %s = 1o ) )" % (RAB, fJ, NM(DMK)))], "K e. %s" % RAB)
    g2 = c2.st("eleqtrrd", [kr, up(p, rp, "%s = %s" % (RPJ, RAB), ch2)], "K e. %s" % RPJ)
    p.st("ex", [g2], "( %s -> %s )" % (c.H, KNRRP_C))
    p.done()


import k28i
from k28a import SQd, IHd, RRd as RRd_
from k27a import MK, XK
mSX = {"S": "s", "X": "W"}
KIHA_H = (KZL_CTX, (("s e. %s" % D1, SGEQ, HG), ("W e. %s" % D2, W1, W2), "G e. LW"))
KIHA_C = tsub(k28i.CL(fJ), mSX)
KIHA_C2 = "( %s /\\ %s )" % (MK(fJ), KIHA_C)


def gen_kihall():
    from k27d import KIHEX_C
    p = P("kihall", "The valuation of the induction hypotheses' binders in the step of the recursor's "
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
        return kasm.apply(p, cc, "knrrp", tinst(KNRRP_H, {"K": "a"}), tsub(KNRRP_C, {"K": "a"}), {"J e. _om": L(sJ, "J e. _om"), "%s e. _om" % fJ: L(fO, "%s e. _om" % fJ), "a e. %s" % fJ: aF})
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
            ke = kasm.apply(p, cn, "kihk", tinst(KIHK_H, mA), KC, {"a e. %s" % RPJ: aR, "a e. %s" % fJ: up(p, aF, "a e. %s" % fJ, [ca.H, cz.H, cn.H]), "z e. _om": up(p, cz.get("z e. _om"), "z e. _om", [cz.H, cn.H])})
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
            kq = cn.st("syl2anc", [aO, mka, p.st("kseqf", [], "( ( a e. _om /\\ %s ) -> %s )" % (MK("a"), CLA))], CLA)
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
            kv = kasm.apply(p, cn, "kihv", tinst(KIHV_H, mV), KVC, {"a e. %s" % RPJ: aR, "a e. %s" % fJ: aFn, "%s e. _om" % RRa: rrO, "d e. %s" % D2: dD,
                                                                      "A. y e. _om ( d ` ( %s +o y ) ) = ( W ` y )" % RRa: hv})
            # the induction hypothesis's value as written in the step
            RRd = RRd_("D", "J", "a")
            aV = cn.st("a1i", [p.st("vex", [], "a e. _V")], "a e. _V")
            jV = cn.st("elexd", [L(sJ, "J e. _om")], "J e. _V")
            sq = cn.st("syl3anc", [L(sD, "D e. _V"), jV, aV, p.st("ksqval", [], "( ( D e. _V /\\ J e. _V /\\ a e. _V ) -> %s = %s )" % (SQd("D", "J", "a"), H.SQF("J", "a")))],
                       "%s = %s" % (SQd("D", "J", "a"), H.SQF("J", "a")))
            rr = cn.st("fveq2d", [sq], "%s = %s" % (RRd, RRa))
            ihd = cn.st("syl2anc", [cn.st("jca", [L(sD, "D e. _V"), jV], "( D e. _V /\\ J e. _V )"), cn.st("jca", [aV, cn.st("a1i", [p.st("fvex", [], "%s e. _V" % RRd)], "%s e. _V" % RRd)], "( a e. _V /\\ %s e. _V )" % RRd),
                                    p.st("kihval", [], "( ( ( D e. _V /\\ J e. _V ) /\\ ( a e. _V /\\ %s e. _V ) ) -> %s = %s )" % (RRd, IHd("D", "J", "a", RRd), H.IHm("J", "a", RRd)))],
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
    ia = kasm.apply(p, c, "kias", KIH, KIHA_C, {"%s e. _om" % fJ: fO, MK(fJ): mkf, tsub(k28i.HI(fJ), mSX): hif})
    c.st("jca", [mkf, ia], KIHA_C2)
    p.done()


if __name__ == "__main__":
    gen_knrrp()
    gen_kihq()
    gen_kihk()
    gen_kihv()
    gen_kihall()
    open("k28k.msrc", "w").write("\n".join(kh.L) + "\n")
