#!/usr/bin/env python3
"""Step 4c, M5 (k44, sixth part): ` kmiozc ` (k30f's ` kiozc ` for a mutual
block): a valuation ` r' ` reached through the binders of rule ` J ` taken
apart: the parameters, the motives and the minor premises ` G1 ` reached
through the first binders of the recursor type of ` J ` 's owner ` O ( J ) ` ,
the fields reached through the lifted fields of ` J ` from ` G1 ` , the
parameters ` GP ` reached through the first binders of ` J ` 's type at the
type's levels ` SG ( s ) ` , and the constructor's valuation ` ZC ` (fields
on top of the parameters) reached through all of them, with ` GP ` its
shift past the fields.  The parameters' binder types are moved from
former ` (/) ` 's to the owner's ( ` PARU ` ) and to ` J ` 's ( ` UNIF ` ).
Writes k44f.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, KPS, rw, up
from k13c import rsp_at, ral_intro
from k15b import R0
from k16a import BD, DM, LIFT, INSL, PARt, SPA
from k16c import XTl
from k16d import kparxt2_inst, kxtdm_inst, xtshr_g, elnn_l, fvmpt_at, kps_le_n
from k17c import kxtjoin_inst, bdex_at, kpsbd_at, sswrd, arith_sm, notin_add
from k41h import Pp, NF, Mm, USp, Cs, Fs, Ks, Os, Qe, Ae
from k41a import Bs
from k41e import kmidx_out, KMIDX_H
from k41f import NRm, A1z, KMRTGSH_H, KMRTGSH_C, R1, R2, MOTH
from k41g import MTF, MNRF
import k43a
import k43b
from k43b import GC, GCo
import k44b
from k44b import kmlfsp_at, LO1, J, fJ, NJc, NFM, SPM, NL, LFJ, X3, OJ, QJ, Cp
from karith import Arith

KLO = "( ( KLv ` _om ) ^m _om )"
TB = lambda x: tinst(tinst(x, {"E": OJ}), {"H": MTF, "G": MNRF})
SG = k43b.SG
As = Ae(OJ)
A1p = INSL(As, USp)
NN = "( %s +o %s )" % (Pp, QJ)
RTG2 = TB(k43a.RTGm)
B0 = "<. (/) , (/) >."
T0R = TB(k44b.TEL(B0))
RV = "r'"
RVX = "%s e. %s" % (RV, XTl(T0R, NL, R0, "s", "U"))
G1 = "( b' e. _om |-> ( %s ` ( %s +o b' ) ) )" % (RV, fJ)
ZC = "( c' e. _om |-> ( %s ` if ( c' e. %s , c' , ( %s +o c' ) ) ) )" % (RV, fJ, NFM)
GP = PARt(G1, NFM)
SHZ = "( v e. _om |-> ( %s ` ( %s +o v ) ) )" % (ZC, fJ)
PARUo = TB(k43a.PARU)
UNIFo = TB(k43b.UNIF)
KIOZC_H = ((("s e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3), TB(KMRTGSH_H)), (GC, PARUo, UNIFo), ("J e. %s" % Mm, RVX))
KIOZC_C = "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. %s /\\ %s e. %s /\\ %s = %s ) )" % (
    RV, D2, G1, XTl(RTG2, SPM, R0, "s", "U"), RV, XTl(LFJ, fJ, G1, "s", "U"),
    GP, XTl(Cs(J), Pp, R0, SG, "U"), ZC, XTl(Cs(J), NJc, R0, SG, "U"), SHZ, GP)
SGj = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` s ) )" % USp


def kdminsl_m(p, c, E, El, N, Nl, kps):
    """k17c's kdminsl_at at the block's levels"""
    IE = INSL(E, USp)
    KI1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (IE, KPS(IE, N), N, DM(IE, "k"), INSL(DM(E, "k"), USp), BD(IE, N), INSL(BD(E, N), USp))
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    ki = c.st("syl2anc", [c.st("3jca", [El, Nl, kps], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))), us,
                          p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (E, N, KPS(E, N), USp, KLO, KI1))], KI1)
    k3 = c.st("simp3d", [ki], "( A. k e. %s %s = %s /\\ %s = %s )" % (N, DM(IE, "k"), INSL(DM(E, "k"), USp), BD(IE, N), INSL(BD(E, N), USp)))
    return dict(K=c.st("simp1d", [ki], "%s e. KEx" % IE), kps=c.st("simp2d", [ki], KPS(IE, N)), bd=c.st("simprd", [k3], "%s = %s" % (BD(IE, N), INSL(BD(E, N), USp))))


def xtinsl_m(p, c, E, El, N, Nl, kps, R, Rl, sS, sU):
    """( H -> XT(INSL(E,USp),N,R)(s,U) = XT(E,N,R)(SG,U) ) at the block's levels"""
    H = "( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s )" % (D1, R, D2, D3, E, N, KPS(E, N), USp, KLO)
    h = c.st("3jca", [c.st("3jca", [sS, Rl, sU], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R, D2, D3)), c.st("3jca", [El, Nl, kps], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))),
                      c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))], H)
    a = c.st("syl", [h, p.st("kxtinsl", [], "( %s -> %s = %s )" % (H, XTl(INSL(E, USp), N, R, "s", "U"), XTl(E, N, R, SGj, "U")))], "%s = %s" % (XTl(INSL(E, USp), N, R, "s", "U"), XTl(E, N, R, SGj, "U")))
    ej = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> ( ( KEv ` ( %s ` j ) ) ` s ) = ( ( KEv ` ( %s ` j' ) ) ` s ) )" % (USp, USp))], "%s = %s" % (SGj, SG))
    b, _ = rw(p, c, a, "%s = %s" % (XTl(INSL(E, USp), N, R, "s", "U"), XTl(E, N, R, SGj, "U")), c.st("a1i", [ej], "%s = %s" % (SGj, SG)), SGj, SG)
    return b


def sg_d1m(p, c, sS):
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    a = c.st("syl2anc", [sS, us, p.st("kusucl", [], "( ( s e. %s /\\ %s e. %s ) -> %s e. %s )" % (D1, USp, KLO, SGj, D1))], "%s e. %s" % (SGj, D1))
    ej = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> ( ( KEv ` ( %s ` j ) ) ` s ) = ( ( KEv ` ( %s ` j' ) ) ` s ) )" % (USp, USp))], "%s = %s" % (SGj, SG))
    return c.st("eqeltrrd", [c.st("a1i", [ej], "%s = %s" % (SGj, SG)), a], "%s e. %s" % (SG, D1))


def gen_kmiozc():
    p = P("kmiozc", "A valuation reached through the binders of rule ` J ` of a mutual block, taken apart: the parameters, the motives and the minor "
          "premises, the fields, and the constructor's valuation at the type's levels.")
    c = Ctx(p, KIOZC_H)
    g = c.get
    sS, sT, sU, sD = g("s e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V")
    sP, sQ, sM, sN, gc, jM, rX = g("%s e. _om" % Pp), g("%s e. _om" % QJ), g("%s e. _om" % Mm), g("%s e. _om" % NF), g(GC), g("J e. %s" % Mm), g(RVX)
    sA, kpA = g("%s e. KEx" % As), g(KPS(As, NN))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    gcj = rsp_at(p, c, "j'", "J", Mm, GCo, gc, jM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), QJ)))
    kpC, spB = c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), QJ))
    A = Arith(p, c, {Pp: sP, QJ: sQ, Mm: sM, NF: sN, fJ: sF})
    spm, smm, nl = A.mem(SPM), A.mem(NFM), A.mem(NL)
    # the rule telescope ( kmtel at MTF , MNRF ) and the recursor type of the owner ( kmrtgsh )
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)], "%s e. KEx" % B0)
    KT0 = tinst(TB(k44b.KMTEL_H), {"Y": B0})
    TL1, TL2, TL3 = [tinst(TB(x), {"Y": B0}) for x in (k44b.TL1, k44b.TL2, k44b.TL3)]
    tl = kasm.apply(p, c, "kmtel", KT0, "( %s /\\ %s /\\ %s )" % (TL1, TL2, TL3), {"%s e. KEx" % B0: b0K})
    t1, t2, t3 = c.st("simp1d", [tl], TL1), c.st("simp2d", [tl], TL2), c.st("simp3d", [tl], TL3)
    x3K, kpX3 = c.st("simp2d", [t1], "%s e. KEx" % X3(B0)), c.st("simp3d", [t1], KPS(X3(B0), fJ))
    tK, tkp = c.st("simp1d", [t2], "%s e. KEx" % T0R), c.st("simp2d", [t2], KPS(T0R, NL))
    tdm, tbs, dmX3 = (c.st("simp1d", [t3], "A. k e. %s %s = %s" % (SPM, DM(T0R, "k"), DM(RTG2, "k"))), c.st("simp2d", [t3], "%s = %s" % (BD(T0R, SPM), X3(B0))),
                      c.st("simp3d", [t3], "A. k e. %s %s = %s" % (fJ, DM(X3(B0), "k"), DM(LFJ, "k"))))
    kr = kasm.apply(p, c, "kmrtgsh", TB(KMRTGSH_H), TB(KMRTGSH_C), {})
    NR = TB(NRm)
    r1, r2 = c.st("simp1d", [kr], TB(R1)), c.st("simp2d", [kr], TB(R2))
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RTG2), c.st("simprd", [r1], KPS(RTG2, NR))
    dmA = c.st("simpld", [r2], "A. k e. %s %s = %s" % (Pp, DM(RTG2, "k"), DM(A1z, "k")))
    lf = kmlfsp_at(p, c, NFM, smm, [sP, sQ, sC, sF, kpC, spB])
    lo1 = c.st("simp1d", [lf], tinst(LO1, {"L": NFM}))
    lK, kpL = c.st("simp1d", [lo1], "%s e. KEx" % LFJ), c.st("simp2d", [lo1], KPS(LFJ, fJ))
    # split r'
    g1T, gB = kparxt2_inst(p, c, T0R, tK, SPM, spm, fJ, sF, tkp, R0, r0, RV, rX, s="s", sl=sS)
    PG = PARt(RV, fJ)
    cbg = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = b' -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o b' ) ) )" % (RV, fJ, RV, fJ))], "%s = %s" % (PG, G1))], "%s = %s" % (PG, G1))
    g1T, _ = rw(p, c, g1T, "%s e. %s" % (PG, XTl(T0R, SPM, R0, "s", "U")), cbg, PG, G1)
    gB, _ = rw(p, c, gB, "%s e. %s" % (RV, XTl(BD(T0R, SPM), fJ, PG, "s", "U")), cbg, PG, G1)
    kpTS = kps_le_n(p, c, T0R, SPM, NL, None, None, A.le(SPM, NL), tkp)
    kpRS = kps_le_n(p, c, RTG2, SPM, NR, None, None, A.le(SPM, NR), kpRT)
    xq = kxtdm_inst(p, c, T0R, tK, RTG2, rtK, SPM, spm, kpTS, kpRS, tdm, R0, r0, s="s", sl=sS)
    g1R = c.st("eleqtrd", [g1T, xq], "%s e. %s" % (G1, XTl(RTG2, SPM, R0, "s", "U")))
    g1D = c.st("simpld", [xtshr_g(p, c, RTG2, rtK, SPM, spm, kpRS, R0, r0, G1, g1R, "s", sS, "U", sU)], "%s e. %s" % (G1, D2))
    rD = c.st("simpld", [xtshr_g(p, c, T0R, tK, NL, nl, tkp, R0, r0, RV, rX, "s", sS, "U", sU)], "%s e. %s" % (RV, D2))
    gX3, _ = rw(p, c, gB, "%s e. %s" % (RV, XTl(BD(T0R, SPM), fJ, G1, "s", "U")), tbs, BD(T0R, SPM), X3(B0))
    xq2 = kxtdm_inst(p, c, X3(B0), x3K, LFJ, lK, fJ, sF, kpX3, kpL, dmX3, G1, g1D, s="s", sl=sS)
    gL = c.st("eleqtrd", [gX3, xq2], "%s e. %s" % (RV, XTl(LFJ, fJ, G1, "s", "U")))
    # the fields through the lift ( kxtliftf )
    ci = kdminsl_m(p, c, Cs(J), sC, NJc, A.mem(NJc), kpC)
    kpCP = kps_le_n(p, c, Cs(J), Pp, NJc, None, None, sswrd(p, c, Pp, sP, fJ, sF), kpC)
    ciP = kdminsl_m(p, c, Cs(J), sC, Pp, sP, kpCP)
    kpCpP = kps_le_n(p, c, Cp(J), Pp, NJc, None, None, sswrd(p, c, Pp, sP, fJ, sF), ci["kps"])
    bcK = bdex_at(p, c, Cp(J), ci["K"], Pp, sP, kpCpP)
    kpbc = kpsbd_at(p, c, Cp(J), ci["K"], Pp, sP, fJ, sF, ci["kps"])
    bsK = bdex_at(p, c, Cs(J), sC, Pp, sP, kpCP)
    kpbs = kpsbd_at(p, c, Cs(J), sC, Pp, sP, fJ, sF, kpC)
    KLH = "( ( ( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s e. _om /\\ %s ) ) /\\ %s e. %s )" % (D1, G1, D2, D3, BD(Cp(J), Pp), NFM, fJ, KPS(BD(Cp(J), Pp), fJ), RV, XTl(LFJ, fJ, G1, "s", "U"))
    ZCv = "( v e. _om |-> ( %s ` if ( v e. %s , v , ( %s +o v ) ) ) )" % (RV, fJ, NFM)
    assert LFJ == LIFT(BD(Cp(J), Pp), NFM, "(/)")
    klh = kasm.build(p, c, (((("s e. %s" % D1, "%s e. %s" % (G1, D2), "U e. %s" % D3), "%s e. KEx" % BD(Cp(J), Pp), "%s e. _om" % NFM), ("%s e. _om" % fJ, KPS(BD(Cp(J), Pp), fJ))),
                            "%s e. %s" % (RV, XTl(LFJ, fJ, G1, "s", "U"))),
                     {"%s e. %s" % (G1, D2): g1D, "%s e. KEx" % BD(Cp(J), Pp): bcK, "%s e. _om" % NFM: smm, "%s e. _om" % fJ: sF, KPS(BD(Cp(J), Pp), fJ): kpbc, "%s e. %s" % (RV, XTl(LFJ, fJ, G1, "s", "U")): gL})
    zc0 = c.st("syl", [klh, p.st("kxtliftf", [], "( %s -> %s e. %s )" % (KLH, ZCv, XTl(BD(Cp(J), Pp), fJ, GP, "s", "U")))], "%s e. %s" % (ZCv, XTl(BD(Cp(J), Pp), fJ, GP, "s", "U")))
    cbz = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = c' -> ( %s ` if ( v e. %s , v , ( %s +o v ) ) ) = ( %s ` if ( c' e. %s , c' , ( %s +o c' ) ) ) )" % (RV, fJ, NFM, RV, fJ, NFM))], "%s = %s" % (ZCv, ZC))], "%s = %s" % (ZCv, ZC))
    zc1, _ = rw(p, c, zc0, "%s e. %s" % (ZCv, XTl(BD(Cp(J), Pp), fJ, GP, "s", "U")), cbz, ZCv, ZC)
    # the parameters: through RTG2 , former (/)'s binder types ( A1z ), the owner's ( PARU ), J's ( UNIF )
    PNM = "( %s +o %s )" % (Pp, NFM)
    g1R2, _ = rw(p, c, g1R, "%s e. %s" % (G1, XTl(RTG2, SPM, R0, "s", "U")), c.st("eqcomd", [A.eq(PNM, SPM)], "%s = %s" % (SPM, PNM)), SPM, PNM)
    kpRS2 = kps_le_n(p, c, RTG2, PNM, NR, None, None, A.le(PNM, NR), kpRT)
    gpR, _ = kparxt2_inst(p, c, RTG2, rtK, Pp, sP, NFM, smm, kpRS2, R0, r0, G1, g1R2, s="s", sl=sS)
    kpRP = kps_le_n(p, c, RTG2, Pp, NR, None, None, A.le(Pp, NR), kpRT)
    a1K, kpA1z = g("%s e. KEx" % A1z), g(KPS(A1z, Pp))
    xa = kxtdm_inst(p, c, RTG2, rtK, A1z, a1K, Pp, sP, kpRP, kpA1z, dmA, R0, r0, s="s", sl=sS)
    O1, O2 = TB(kmidx_out()[0]), TB(kmidx_out()[1])
    ko = kasm.apply(p, c, "kmidx", TB(KMIDX_H), "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % tuple(TB(o) for o in kmidx_out()), {})
    o123 = c.st("simpld", [ko], "( %s /\\ %s /\\ %s )" % tuple(TB(o) for o in kmidx_out()[:3]))
    a1pK = c.st("simp1d", [c.st("simp1d", [o123], O1)], "%s e. KEx" % A1p)
    kpA1pP = c.st("simp3d", [c.st("simp2d", [o123], O2)], KPS(A1p, Pp))
    xb = kxtdm_inst(p, c, A1z, a1K, A1p, a1pK, Pp, sP, kpA1z, kpA1pP, g(PARUo), R0, r0, s="s", sl=sS)
    gpA1 = c.st("eleqtrd", [c.st("eleqtrd", [gpR, xa], "%s e. %s" % (GP, XTl(A1z, Pp, R0, "s", "U"))), xb], "%s e. %s" % (GP, XTl(A1p, Pp, R0, "s", "U")))
    kpAP = kps_le_n(p, c, As, Pp, NN, None, None, sswrd(p, c, Pp, sP, QJ, sQ), kpA)
    xi = xtinsl_m(p, c, As, sA, Pp, sP, kpAP, R0, r0, sS, sU)
    gpA = c.st("eleqtrd", [gpA1, xi], "%s e. %s" % (GP, XTl(As, Pp, R0, SG, "U")))
    unj = rsp_at(p, c, "j", "J", Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), g(UNIFo), jM)
    dmAC = ral_intro(p, c, "k", "c", Pp, lambda k: "%s = %s" % (DM(As, k), DM(Cs(J), k)),
                     lambda c2: c2.st("eqcomd", [rsp_at(p, c2, "k", "c", Pp, lambda k: "%s = %s" % (DM(Cs(J), k), DM(As, k)), up(p, unj, "A. k e. %s %s = %s" % (Pp, DM(Cs(J), "k"), DM(As, "k")), [c.H, c2.H]), c2.get("c e. %s" % Pp))],
                                      "%s = %s" % (DM(As, "c"), DM(Cs(J), "c"))))
    sgd = sg_d1m(p, c, sS)
    xac = kxtdm_inst(p, c, As, sA, Cs(J), sC, Pp, sP, kpAP, kpCP, dmAC, R0, r0, s=SG, sl=sgd, t="U", tl=sU)
    gpC = c.st("eleqtrd", [gpA, xac], "%s e. %s" % (GP, XTl(Cs(J), Pp, R0, SG, "U")))
    gpD = c.st("simpld", [xtshr_g(p, c, Cs(J), sC, Pp, sP, kpCP, R0, r0, GP, gpC, SG, sgd, "U", sU)], "%s e. %s" % (GP, D2))
    # the fields at SG and the join
    zc2, _ = rw(p, c, zc1, "%s e. %s" % (ZC, XTl(BD(Cp(J), Pp), fJ, GP, "s", "U")), ciP["bd"], BD(Cp(J), Pp), INSL(BD(Cs(J), Pp), USp))
    xib = xtinsl_m(p, c, BD(Cs(J), Pp), bsK, fJ, sF, kpbs, GP, gpD, sS, sU)
    zcB = c.st("eleqtrd", [zc2, xib], "%s e. %s" % (ZC, XTl(BD(Cs(J), Pp), fJ, GP, SG, "U")))
    zcU = kxtjoin_inst(p, c, Cs(J), sC, kpCP, Pp, sP, fJ, sF, R0, r0, GP, gpC, ZC, zcB, SG, sgd, "U", sU)
    # the shift of ZC past the fields is GP
    ZCB = lambda x: "( %s ` if ( %s e. %s , %s , ( %s +o %s ) ) )" % (RV, x, fJ, x, NFM, x)

    def psh(c2):
        ch = [c.H, c2.H]
        vo = c2.get("v e. _om")
        sF2, sm2 = up(p, sF, "%s e. _om" % fJ, ch), up(p, smm, "%s e. _om" % NFM, ch)
        A2 = Arith(p, c2, {fJ: sF2, Mm: up(p, sM, "%s e. _om" % Mm, ch), NF: up(p, sN, "%s e. _om" % NF, ch), "v": vo})
        fv = A2.mem("( %s +o v )" % fJ)
        z1 = fvmpt_at(p, c2, "c'", ZC, ZCB, "( %s +o v )" % fJ, fv, p.st("fvex", [], "%s e. _V" % ZCB("( %s +o v )" % fJ)))
        z2 = c2.st("fveq2d", [c2.st("iffalsed", [notin_add(p, c2, fJ, sF2, "v", vo)], "if ( ( %s +o v ) e. %s , ( %s +o v ) , ( %s +o ( %s +o v ) ) ) = ( %s +o ( %s +o v ) )" % (fJ, fJ, fJ, NFM, fJ, NFM, fJ))],
                   "%s = ( %s ` ( %s +o ( %s +o v ) ) )" % (ZCB("( %s +o v )" % fJ), RV, NFM, fJ))
        z3 = c2.st("fveq2d", [arith_sm(p, c2, NFM, sm2, fJ, sF2, "v", vo)], "( %s ` ( %s +o ( %s +o v ) ) ) = ( %s ` ( %s +o ( %s +o v ) ) )" % (RV, NFM, fJ, RV, fJ, NFM))
        mv = A2.mem("( %s +o v )" % NFM)
        p1 = fvmpt_at(p, c2, "w", GP, lambda w: "( %s ` ( %s +o %s ) )" % (G1, NFM, w), "v", vo, p.st("fvex", [], "( %s ` ( %s +o v ) ) e. _V" % (G1, NFM)))
        p2 = fvmpt_at(p, c2, "b'", G1, lambda b: "( %s ` ( %s +o %s ) )" % (RV, fJ, b), "( %s +o v )" % NFM, mv, p.st("fvex", [], "( %s ` ( %s +o ( %s +o v ) ) ) e. _V" % (RV, fJ, NFM)))
        lhs = c2.st("eqtrd", [c2.st("eqtrd", [z1, z2], "( %s ` ( %s +o v ) ) = ( %s ` ( %s +o ( %s +o v ) ) )" % (ZC, fJ, RV, NFM, fJ)), z3], "( %s ` ( %s +o v ) ) = ( %s ` ( %s +o ( %s +o v ) ) )" % (ZC, fJ, RV, fJ, NFM))
        return c2.st("eqtr4d", [lhs, c2.st("eqtrd", [p1, p2], "( %s ` v ) = ( %s ` ( %s +o ( %s +o v ) ) )" % (GP, RV, fJ, NFM))], "( %s ` ( %s +o v ) ) = ( %s ` v )" % (ZC, fJ, GP))
    cv = Ctx(p, (c.t, "v e. _om"))
    sh0 = p.st("mpteq2dva", [psh(cv)], "( %s -> %s = ( v e. _om |-> ( %s ` v ) ) )" % (c.H, SHZ, GP))
    gpF = c.st("syl", [gpD, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (GP, D2, GP))], "%s : _om --> LW" % GP)
    gpE = c.st("feqmptd", [gpF], "%s = ( v e. _om |-> ( %s ` v ) )" % (GP, GP))
    sh = c.st("eqtr4d", [sh0, gpE], "%s = %s" % (SHZ, GP))
    c.st("jca", [c.st("3jca", [rD, g1R, gL], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (RV, D2, G1, XTl(RTG2, SPM, R0, "s", "U"), RV, XTl(LFJ, fJ, G1, "s", "U"))),
                 c.st("3jca", [gpC, zcU, sh], "( %s e. %s /\\ %s e. %s /\\ %s = %s )" % (GP, XTl(Cs(J), Pp, R0, SG, "U"), ZC, XTl(Cs(J), NJc, R0, SG, "U"), SHZ, GP))], KIOZC_C)
    p.done()


if __name__ == "__main__":
    gen_kmiozc()
    open("k44f.msrc", "w").write("\n".join(kh.L) + "\n")
