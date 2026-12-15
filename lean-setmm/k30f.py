#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), sixth part:
` kiozc ` : a valuation ` r' ` reached through the binders of rule ` J `
taken apart: the parameters, the motive and the minor premises ` G1 `
reached through the recursor type's first binders, the fields reached
through the lifted fields of ` J ` from ` G1 ` , the parameters ` GP `
reached through the first binders of ` J ` 's type at the type's levels
` SG ( s ) ` , and the constructor's valuation ` ZC ` (fields on top of the
parameters) reached through all of them, with ` GP ` its shift past the
fields (k17c's ` iocom ` with the rule telescope of ` ktelg ` at
` G = MNRF ` ).  Writes k30f.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, KPS, rw, up
from k13c import rsp_at, ral_intro
from k15b import R0
from k16a import BD, DM, LIFT, INSL, PARt, SPA
from k16b import Pp, Qq, Mm, NN, As, A1p, Cs, Cp, Fs, Ks, Bs, USp, UL, KLO, GC, GCo
from k16c import XTl
from k16d import kparxt2_inst, kxtdm_inst, xtshr_g, elnn_l, fvmpt_at, kps_le_n, UNIF
from k17c import kxtjoin_inst, kdminsl_at, bdex_at, kpsbd_at, sswrd, arith_sm, notin_add, G1, ZC
from k17a import klfsp_at, LO1, J, fJ, NJc
import k27f
import k28o
import k30b
from karith import Arith

TB = k28o.TB
SG = k28o.SG
RTG2 = k28o.RTG2
SPM = "suc ( %s +o %s )" % (Pp, Mm)
NL = k30b.NL
B0 = "<. (/) , (/) >."
T0R = k30b.TELR(B0)
LFJ = k30b.LFJ
X3 = k30b.X3
RV = "r'"
RVX = "%s e. %s" % (RV, XTl(T0R, NL, R0, "s", "U"))
GP = PARt(G1, "suc %s" % Mm)
SHZ = "( v e. _om |-> ( %s ` ( %s +o v ) ) )" % (ZC, fJ)
HDGb = TB(k27f.HDG_t)
KIOZC_H = (HDGb, (GC, UNIF, "U e. %s" % D3), ("J e. %s" % Mm, RVX))
KIOZC_C = "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. %s /\\ %s e. %s /\\ %s = %s ) )" % (
    RV, D2, G1, XTl(RTG2, SPM, R0, "s", "U"), RV, XTl(LFJ, fJ, G1, "s", "U"),
    GP, XTl(Cs(J), Pp, R0, SG, "U"), ZC, XTl(Cs(J), NJc, R0, SG, "U"), SHZ, GP)
KTELGb_H = TB(k30b.KTELG_H)
TLOUTb = TB(k30b.TLOUTg)


def sg_d1(p, c, sS):
    """( H -> SG e. D1 )"""
    SGj = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` s ) )" % USp
    a = c.st("syl2anc", [sS, c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, UL))], "%s e. %s" % (USp, UL)),
                         p.st("kusucl", [], "( ( s e. %s /\\ %s e. %s ) -> %s e. %s )" % (D1, USp, UL, SGj, D1))], "%s e. %s" % (SGj, D1))
    ej = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> ( ( KEv ` ( %s ` j ) ) ` s ) = ( ( KEv ` ( %s ` j' ) ) ` s ) )" % (USp, USp))], "%s = %s" % (SGj, SG))
    return c.st("eqeltrrd", [c.st("a1i", [ej], "%s = %s" % (SGj, SG)), a], "%s e. %s" % (SG, D1)), ej


def xtinsl_s(p, c, E, El, N, Nl, kps, R, Rl, sS, sU):
    """( H -> XT(INSL(E,USp),N,R)(s,U) = XT(E,N,R)(SG,U) )"""
    SGj = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` s ) )" % USp
    H = "( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s )" % (D1, R, D2, D3, E, N, KPS(E, N), USp, UL)
    h = c.st("3jca", [c.st("3jca", [sS, Rl, sU], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R, D2, D3)), c.st("3jca", [El, Nl, kps], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))),
                      c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, UL))], "%s e. %s" % (USp, UL))], H)
    a = c.st("syl", [h, p.st("kxtinsl", [], "( %s -> %s = %s )" % (H, XTl(INSL(E, USp), N, R, "s", "U"), XTl(E, N, R, SGj, "U")))], "%s = %s" % (XTl(INSL(E, USp), N, R, "s", "U"), XTl(E, N, R, SGj, "U")))
    ej = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> ( ( KEv ` ( %s ` j ) ) ` s ) = ( ( KEv ` ( %s ` j' ) ) ` s ) )" % (USp, USp))], "%s = %s" % (SGj, SG))
    b, _ = rw(p, c, a, "%s = %s" % (XTl(INSL(E, USp), N, R, "s", "U"), XTl(E, N, R, SGj, "U")), c.st("a1i", [ej], "%s = %s" % (SGj, SG)), SGj, SG)
    return b


def gen_kiozc():
    p = P("kiozc", "A valuation reached through the binders of rule ` J ` of the recursor with induction hypotheses, taken apart: the parameters, the motive and the minor premises, the fields, and the constructor's valuation at the type's levels.")
    c = Ctx(p, KIOZC_H)
    g = c.get
    sS, sT, sU, sD = g("s e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V")
    sP, sQ, sM, gc, jM, unif, rX = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g(GC), g("J e. %s" % Mm), g(UNIF), g(RVX)
    sA, kpA = g("%s e. KEx" % As), g(KPS(As, NN))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    jo = elnn_l(p, c, "J", jM, Mm, sM)
    gcj = rsp_at(p, c, "j'", "J", Mm, GCo, gc, jM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), Qq)))
    kpC, spB = c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), Qq))
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM, fJ: sF})
    spm, sm1, nl = A.mem(SPM), A.mem("suc %s" % Mm), A.mem(NL)
    # the rule telescope (ktelg at MNRF) and the recursor type (krtgsh)
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)], "%s e. KEx" % B0)
    KT0 = tinst(KTELGb_H, {"Y": B0})
    TL0 = tinst(TLOUTb, {"Y": B0})
    tl = kasm.apply(p, c, "ktelg", KT0, TL0, {"%s e. KEx" % B0: b0K})
    TL1, TL2, TL3 = [tinst(TB(x), {"Y": B0}) for x in (k30b.TL1g, k30b.TL2g, k30b.TL3g)]
    t1, t2, t3 = c.st("simp1d", [tl], TL1), c.st("simp2d", [tl], TL2), c.st("simp3d", [tl], TL3)
    x3K, kpX3 = c.st("simp2d", [t1], "%s e. KEx" % X3(B0)), c.st("simp3d", [t1], KPS(X3(B0), fJ))
    tK, tkp = c.st("simp1d", [t2], "%s e. KEx" % T0R), c.st("simp2d", [t2], KPS(T0R, NL))
    tdm, tbs, dmX3 = (c.st("simp1d", [t3], "A. k e. %s %s = %s" % (SPM, DM(T0R, "k"), DM(RTG2, "k"))), c.st("simp2d", [t3], "%s = %s" % (BD(T0R, SPM), X3(B0))),
                      c.st("simp3d", [t3], "A. k e. %s %s = %s" % (fJ, DM(X3(B0), "k"), DM(LFJ, "k"))))
    kr = kasm.apply(p, c, "krtgsh", HDGb, TB(k27f.KRTGSH_C), {})
    PITG2 = TB(k27f.PITG)
    R1 = "( %s e. KEx /\\ %s )" % (RTG2, KPS(RTG2, k27f.NR))
    R2 = "( A. k e. %s %s = %s /\\ %s = %s )" % (Pp, DM(RTG2, "k"), DM(A1p, "k"), BD(RTG2, Pp), PITG2)
    r1, r2 = c.st("simp1d", [kr], R1), c.st("simp2d", [kr], R2)
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RTG2), c.st("simprd", [r1], KPS(RTG2, k27f.NR))
    dmA = c.st("simpld", [r2], "A. k e. %s %s = %s" % (Pp, DM(RTG2, "k"), DM(A1p, "k")))
    lf = klfsp_at(p, c, Mm, sM, [sP, sQ, sC, sF, kpC, spB])
    lo1 = c.st("simp1d", [lf], tinst(LO1, {"L": Mm}))
    lK, kpL = c.st("simp1d", [lo1], "%s e. KEx" % LFJ), c.st("simp2d", [lo1], KPS(LFJ, fJ))
    # split r'
    g1T, gB = kparxt2_inst(p, c, T0R, tK, SPM, spm, fJ, sF, tkp, R0, r0, RV, rX, s="s", sl=sS)
    PG = PARt(RV, fJ)
    cbg = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = b' -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o b' ) ) )" % (RV, fJ, RV, fJ))], "%s = %s" % (PG, G1))], "%s = %s" % (PG, G1))
    g1T, _ = rw(p, c, g1T, "%s e. %s" % (PG, XTl(T0R, SPM, R0, "s", "U")), cbg, PG, G1)
    gB, _ = rw(p, c, gB, "%s e. %s" % (RV, XTl(BD(T0R, SPM), fJ, PG, "s", "U")), cbg, PG, G1)
    kpTS = kps_le_n(p, c, T0R, SPM, NL, None, None, A.le(SPM, NL), tkp)
    kpRS = kps_le_n(p, c, RTG2, SPM, k27f.NR, None, None, A.le(SPM, k27f.NR), kpRT)
    xq = kxtdm_inst(p, c, T0R, tK, RTG2, rtK, SPM, spm, kpTS, kpRS, tdm, R0, r0, s="s", sl=sS)
    g1R = c.st("eleqtrd", [g1T, xq], "%s e. %s" % (G1, XTl(RTG2, SPM, R0, "s", "U")))
    g1D = c.st("simpld", [xtshr_g(p, c, RTG2, rtK, SPM, spm, kpRS, R0, r0, G1, g1R, "s", sS, "U", sU)], "%s e. %s" % (G1, D2))
    rD = c.st("simpld", [xtshr_g(p, c, T0R, tK, NL, nl, tkp, R0, r0, RV, rX, "s", sS, "U", sU)], "%s e. %s" % (RV, D2))
    gX3, _ = rw(p, c, gB, "%s e. %s" % (RV, XTl(BD(T0R, SPM), fJ, G1, "s", "U")), tbs, BD(T0R, SPM), X3(B0))
    xq2 = kxtdm_inst(p, c, X3(B0), x3K, LFJ, lK, fJ, sF, kpX3, kpL, dmX3, G1, g1D, s="s", sl=sS)
    gL = c.st("eleqtrd", [gX3, xq2], "%s e. %s" % (RV, XTl(LFJ, fJ, G1, "s", "U")))
    # the fields through the lift ( kxtliftf )
    ci = kdminsl_at(p, c, Cs(J), sC, NJc, A.mem(NJc), kpC)
    kpCP = kps_le_n(p, c, Cs(J), Pp, NJc, None, None, sswrd(p, c, Pp, sP, fJ, sF), kpC)
    ciP = kdminsl_at(p, c, Cs(J), sC, Pp, sP, kpCP)
    kpCpP = kps_le_n(p, c, Cp(J), Pp, NJc, None, None, sswrd(p, c, Pp, sP, fJ, sF), ci["kps"])
    bcK = bdex_at(p, c, Cp(J), ci["K"], Pp, sP, kpCpP)
    kpbc = kpsbd_at(p, c, Cp(J), ci["K"], Pp, sP, fJ, sF, ci["kps"])
    bsK = bdex_at(p, c, Cs(J), sC, Pp, sP, kpCP)
    kpbs = kpsbd_at(p, c, Cs(J), sC, Pp, sP, fJ, sF, kpC)
    KLH = "( ( ( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc %s e. _om ) /\\ ( %s e. _om /\\ %s ) ) /\\ %s e. %s )" % (D1, G1, D2, D3, BD(Cp(J), Pp), Mm, fJ, KPS(BD(Cp(J), Pp), fJ), RV, XTl(LFJ, fJ, G1, "s", "U"))
    ZCv = "( v e. _om |-> ( %s ` if ( v e. %s , v , ( suc %s +o v ) ) ) )" % (RV, fJ, Mm)
    assert LFJ == LIFT(BD(Cp(J), Pp), "suc %s" % Mm, "(/)")
    klh = kasm.build(p, c, (((("s e. %s" % D1, "%s e. %s" % (G1, D2), "U e. %s" % D3), "%s e. KEx" % BD(Cp(J), Pp), "suc %s e. _om" % Mm), ("%s e. _om" % fJ, KPS(BD(Cp(J), Pp), fJ))),
                            "%s e. %s" % (RV, XTl(LFJ, fJ, G1, "s", "U"))),
                     {"%s e. %s" % (G1, D2): g1D, "%s e. KEx" % BD(Cp(J), Pp): bcK, "suc %s e. _om" % Mm: sm1, "%s e. _om" % fJ: sF, KPS(BD(Cp(J), Pp), fJ): kpbc, "%s e. %s" % (RV, XTl(LFJ, fJ, G1, "s", "U")): gL})
    zc0 = c.st("syl", [klh, p.st("kxtliftf", [], "( %s -> %s e. %s )" % (KLH, ZCv, XTl(BD(Cp(J), Pp), fJ, GP, "s", "U")))], "%s e. %s" % (ZCv, XTl(BD(Cp(J), Pp), fJ, GP, "s", "U")))
    cbz = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = c' -> ( %s ` if ( v e. %s , v , ( suc %s +o v ) ) ) = ( %s ` if ( c' e. %s , c' , ( suc %s +o c' ) ) ) )" % (RV, fJ, Mm, RV, fJ, Mm))], "%s = %s" % (ZCv, ZC))], "%s = %s" % (ZCv, ZC))
    zc1, _ = rw(p, c, zc0, "%s e. %s" % (ZCv, XTl(BD(Cp(J), Pp), fJ, GP, "s", "U")), cbz, ZCv, ZC)
    # the parameters
    g1R2, _ = rw(p, c, g1R, "%s e. %s" % (G1, XTl(RTG2, SPM, R0, "s", "U")), c.st("eqcomd", [A.eq("( %s +o suc %s )" % (Pp, Mm), SPM)], "%s = ( %s +o suc %s )" % (SPM, Pp, Mm)), SPM, "( %s +o suc %s )" % (Pp, Mm))
    kpRS2 = kps_le_n(p, c, RTG2, "( %s +o suc %s )" % (Pp, Mm), k27f.NR, None, None, A.le("( %s +o suc %s )" % (Pp, Mm), k27f.NR), kpRT)
    gpR, _ = kparxt2_inst(p, c, RTG2, rtK, Pp, sP, "suc %s" % Mm, sm1, kpRS2, R0, r0, G1, g1R2, s="s", sl=sS)
    kpRP = kps_le_n(p, c, RTG2, Pp, k27f.NR, None, None, A.le(Pp, k27f.NR), kpRT)
    kpAP = kps_le_n(p, c, As, Pp, NN, None, None, sswrd(p, c, Pp, sP, Qq, sQ), kpA)
    ai = kdminsl_at(p, c, As, sA, Pp, sP, kpAP)
    assert A1p == INSL(As, USp)
    xa = kxtdm_inst(p, c, RTG2, rtK, A1p, ai["K"], Pp, sP, kpRP, ai["kps"], dmA, R0, r0, s="s", sl=sS)
    gpA1 = c.st("eleqtrd", [gpR, xa], "%s e. %s" % (GP, XTl(A1p, Pp, R0, "s", "U")))
    xi = xtinsl_s(p, c, As, sA, Pp, sP, kpAP, R0, r0, sS, sU)
    gpA = c.st("eleqtrd", [gpA1, xi], "%s e. %s" % (GP, XTl(As, Pp, R0, SG, "U")))
    unj = rsp_at(p, c, "j", "J", Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), unif, jM)
    dmAC = ral_intro(p, c, "k", "c", Pp, lambda k: "%s = %s" % (DM(As, k), DM(Cs(J), k)),
                     lambda c2: c2.st("eqcomd", [rsp_at(p, c2, "k", "c", Pp, lambda k: "%s = %s" % (DM(Cs(J), k), DM(As, k)), up(p, unj, "A. k e. %s %s = %s" % (Pp, DM(Cs(J), "k"), DM(As, "k")), [c.H, c2.H]), c2.get("c e. %s" % Pp))],
                                      "%s = %s" % (DM(As, "c"), DM(Cs(J), "c"))))
    sgd, _ = sg_d1(p, c, sS)
    xac = kxtdm_inst(p, c, As, sA, Cs(J), sC, Pp, sP, kpAP, kpCP, dmAC, R0, r0, s=SG, sl=sgd, t="U", tl=sU)
    gpC = c.st("eleqtrd", [gpA, xac], "%s e. %s" % (GP, XTl(Cs(J), Pp, R0, SG, "U")))
    gpD = c.st("simpld", [xtshr_g(p, c, Cs(J), sC, Pp, sP, kpCP, R0, r0, GP, gpC, SG, sgd, "U", sU)], "%s e. %s" % (GP, D2))
    # the fields at SG and the join
    zc2, _ = rw(p, c, zc1, "%s e. %s" % (ZC, XTl(BD(Cp(J), Pp), fJ, GP, "s", "U")), ciP["bd"], BD(Cp(J), Pp), INSL(BD(Cs(J), Pp), USp))
    xib = xtinsl_s(p, c, BD(Cs(J), Pp), bsK, fJ, sF, kpbs, GP, gpD, sS, sU)
    zcB = c.st("eleqtrd", [zc2, xib], "%s e. %s" % (ZC, XTl(BD(Cs(J), Pp), fJ, GP, SG, "U")))
    zcU = kxtjoin_inst(p, c, Cs(J), sC, kpCP, Pp, sP, fJ, sF, R0, r0, GP, gpC, ZC, zcB, SG, sgd, "U", sU)
    # the shift of ZC past the fields is GP
    ZCB = lambda x: "( %s ` if ( %s e. %s , %s , ( suc %s +o %s ) ) )" % (RV, x, fJ, x, Mm, x)

    def psh(c2):
        ch = [c.H, c2.H]
        vo = c2.get("v e. _om")
        sF2, sm2 = up(p, sF, "%s e. _om" % fJ, ch), up(p, sm1, "suc %s e. _om" % Mm, ch)
        A2 = Arith(p, c2, {fJ: sF2, Mm: up(p, sM, "%s e. _om" % Mm, ch), "v": vo})
        fv = A2.mem("( %s +o v )" % fJ)
        z1 = fvmpt_at(p, c2, "c'", ZC, ZCB, "( %s +o v )" % fJ, fv, p.st("fvex", [], "%s e. _V" % ZCB("( %s +o v )" % fJ)))
        z2 = c2.st("fveq2d", [c2.st("iffalsed", [notin_add(p, c2, fJ, sF2, "v", vo)], "if ( ( %s +o v ) e. %s , ( %s +o v ) , ( suc %s +o ( %s +o v ) ) ) = ( suc %s +o ( %s +o v ) )" % (fJ, fJ, fJ, Mm, fJ, Mm, fJ))],
                   "%s = ( %s ` ( suc %s +o ( %s +o v ) ) )" % (ZCB("( %s +o v )" % fJ), RV, Mm, fJ))
        z3 = c2.st("fveq2d", [arith_sm(p, c2, "suc %s" % Mm, sm2, fJ, sF2, "v", vo)], "( %s ` ( suc %s +o ( %s +o v ) ) ) = ( %s ` ( %s +o ( suc %s +o v ) ) )" % (RV, Mm, fJ, RV, fJ, Mm))
        mv = A2.mem("( suc %s +o v )" % Mm)
        p1 = fvmpt_at(p, c2, "w", GP, lambda w: "( %s ` ( suc %s +o %s ) )" % (G1, Mm, w), "v", vo, p.st("fvex", [], "( %s ` ( suc %s +o v ) ) e. _V" % (G1, Mm)))
        p2 = fvmpt_at(p, c2, "b'", G1, lambda b: "( %s ` ( %s +o %s ) )" % (RV, fJ, b), "( suc %s +o v )" % Mm, mv, p.st("fvex", [], "( %s ` ( %s +o ( suc %s +o v ) ) ) e. _V" % (RV, fJ, Mm)))
        lhs = c2.st("eqtrd", [c2.st("eqtrd", [z1, z2], "( %s ` ( %s +o v ) ) = ( %s ` ( suc %s +o ( %s +o v ) ) )" % (ZC, fJ, RV, Mm, fJ)), z3], "( %s ` ( %s +o v ) ) = ( %s ` ( %s +o ( suc %s +o v ) ) )" % (ZC, fJ, RV, fJ, Mm))
        return c2.st("eqtr4d", [lhs, c2.st("eqtrd", [p1, p2], "( %s ` v ) = ( %s ` ( %s +o ( suc %s +o v ) ) )" % (GP, RV, fJ, Mm))], "( %s ` ( %s +o v ) ) = ( %s ` v )" % (ZC, fJ, GP))
    cv = Ctx(p, (c.t, "v e. _om"))
    sh0 = p.st("mpteq2dva", [psh(cv)], "( %s -> %s = ( v e. _om |-> ( %s ` v ) ) )" % (c.H, SHZ, GP))
    gpF = c.st("syl", [gpD, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (GP, D2, GP))], "%s : _om --> LW" % GP)
    gpE = c.st("feqmptd", [gpF], "%s = ( v e. _om |-> ( %s ` v ) )" % (GP, GP))
    sh = c.st("eqtr4d", [sh0, gpE], "%s = %s" % (SHZ, GP))
    c.st("jca", [c.st("3jca", [rD, g1R, gL], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (RV, D2, G1, XTl(RTG2, SPM, R0, "s", "U"), RV, XTl(LFJ, fJ, G1, "s", "U"))),
                 c.st("3jca", [gpC, zcU, sh], "( %s e. %s /\\ %s e. %s /\\ %s = %s )" % (GP, XTl(Cs(J), Pp, R0, SG, "U"), ZC, XTl(Cs(J), NJc, R0, SG, "U"), SHZ, GP))], KIOZC_C)
    p.done()


if __name__ == "__main__":
    gen_kiozc()
    open("k30f.msrc", "w").write("\n".join(kh.L) + "\n")
