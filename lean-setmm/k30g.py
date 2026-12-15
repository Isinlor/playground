#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), seventh part:
` kiozz ` : given the values ` H ` of the parameters, the motive and the
minor premises (reached through the recursor type's first binders), a
valuation ` X ` of the type former's telescope at the type's levels whose
parameters are those of ` H ` , and a value ` A ` in the type former's
body at ` X ` , there is a valuation ` z' ` reached through all of the
recursor type's binders with indices and parameters ` X ` , major premise
` A ` and ` H ` after the indices ( ` kxtliftb ` , ` kvapp ` at the type
former, ` kxtsnoc ` , ` kxtjoin ` ; k17c's ` kioz ` and the first half of
` kioval ` ).  Writes k30g.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, FD, KPS, rw, up
from k13c import rsp_at, ral_intro
from k15b import R0
from k16a import BD, DM, LIFT, INSL, PARt, pi_parts, exl
from k16b import Pp, Qq, Mm, NN, As, A1p, USp, UL, KBA, LA, IDXp, MAJs, PMB, BODYs, kidx_out, HD_t
from k16c import XTl, KIl
from k16d import kparxt2_inst, kxtdm_inst, xtshr_g, elnn_l, fvmpt_at, kps_le_n, NMA, AGR, QM, conj_build_l
from k17c import kdminsl_at, bdex_at, kpsbd_at, kxtjoin_inst
import k27f
import k28o
from k30f import xtinsl_s, sg_d1, HDGb
from karith import Arith

SG, RTG2, FIB, CUSb = k28o.SG, k28o.RTG2, k28o.FIB, k28o.CUSb
X1, ZZ = k28o.X1, k28o.ZZ
SPM = "suc ( %s +o %s )" % (Pp, Mm)
NR = k27f.NR
HP = "( w e. _om |-> ( H ` ( suc %s +o w ) ) )" % Mm
MAPq = lambda q: "( v e. _om |-> ( %s ` if ( v e. %s , v , ( suc %s +o v ) ) ) )" % (q, Qq, Mm)
VALm = "( ( U ` ( 1st ` ( 1st ` D ) ) ) ` %s ) = %s" % (SG, CUSb)
XS = "A. v e. %s ( z' ` ( suc %s +o v ) ) = ( H ` v )" % (SPM, Qq)
KIOZZ_H = (HDGb, ("U e. %s" % D3, ("Y e. ~P _om", AGR, NMA), (VALm, "%s e. %s" % (FIB, FD))),
           (("H e. %s" % XTl(RTG2, SPM, R0, "s", "U"), "X e. %s" % XTl(As, NN, R0, SG, "T"), "%s = %s" % (PARt("X", Qq), HP)), ("A e. ( %s ` X )" % FIB, "A e. LW")))
assert " H " not in " %s " % tstr(HDGb) and " X " not in " %s " % tstr(HDGb) and " A " not in " %s " % tstr(HDGb)
KIOZZ_C = "E. z' e. %s ( %s = X /\\ ( z' ` (/) ) = A /\\ %s )" % (XTl(RTG2, NR, R0, "s", "U"), ZZ, XS)


def gen_kiozz():
    p = P("kiozz", "A valuation reached through the binders of the recursor type with induction hypotheses with given parameters, motive and minor premises, indices and parameters, and major premise.")
    c = Ctx(p, KIOZZ_H)
    g = c.get
    sS, sT, sU, sD = g("s e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V")
    sP, sQ, sM, sA, kpA = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("%s e. KEx" % As), g(KPS(As, NN))
    hX, xX, px, aF, aL = g("H e. %s" % XTl(RTG2, SPM, R0, "s", "U")), g("X e. %s" % XTl(As, NN, R0, SG, "T")), g("%s = %s" % (PARt("X", Qq), HP)), g("A e. ( %s ` X )" % FIB), g("A e. LW")
    valm, fiD = g(VALm), g("%s e. %s" % (FIB, FD))
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM})
    spm, sm1, sQ1, nn, nr, qm = A.mem(SPM), A.mem("suc %s" % Mm), A.mem("suc %s" % Qq), A.mem(NN), A.mem(NR), A.mem(QM)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    sgd, _ = sg_d1(p, c, sS)
    # the declaration's shape ( kidx ) and the recursor type's ( krtgsh )
    O1, O2, O3, O4, O5 = kidx_out()
    KO = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5)
    H0 = tstr(HD_t[0])
    ki = c.st("syl", [g(H0), p.st("kidx", [], "( %s -> %s )" % (H0, KO))], KO)
    o123, o45 = c.st("simpld", [ki], "( %s /\\ %s /\\ %s )" % (O1, O2, O3)), c.st("simprd", [ki], "( %s /\\ %s )" % (O4, O5))
    o2, o3 = c.st("simp2d", [o123], O2), c.st("simp3d", [o123], O3)
    o4, o5 = c.st("simpld", [o45], O4), c.st("simprd", [o45], O5)
    kbK, kpKB = c.st("simp1d", [o2], "%s e. KEx" % KBA), c.st("simp2d", [o2], KPS(KBA, Qq))
    laK, kpLA = c.st("simp1d", [o3], "%s e. KEx" % LA), c.st("simp2d", [o3], KPS(LA, Qq))
    idK, kpI = c.st("simp1d", [o4], "%s e. KEx" % IDXp), c.st("simp2d", [o4], KPS(IDXp, Qq))
    o43 = c.st("simp3d", [o4], "( A. k e. %s %s = %s /\\ %s = %s )" % (Qq, DM(IDXp, "k"), DM(LA, "k"), BD(IDXp, Qq), PMB))
    dmI, bdI = c.st("simpld", [o43], "A. k e. %s %s = %s" % (Qq, DM(IDXp, "k"), DM(LA, "k"))), c.st("simprd", [o43], "%s = %s" % (BD(IDXp, Qq), PMB))
    kpIs = c.st("simp2d", [o5], KPS(IDXp, "suc %s" % Qq))
    kr = kasm.apply(p, c, "krtgsh", HDGb, k28o.TB(k27f.KRTGSH_C), {})
    PITG2, CHG2 = k28o.TB(k27f.PITG), k28o.TB(k27f.CHG)
    MQ = "( %s +o suc %s )" % (Mm, Qq)
    R1 = "( %s e. KEx /\\ %s )" % (RTG2, KPS(RTG2, NR))
    R2 = "( A. k e. %s %s = %s /\\ %s = %s )" % (Pp, DM(RTG2, "k"), DM(A1p, "k"), BD(RTG2, Pp), PITG2)
    R3 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (CHG2, KPS(CHG2, MQ), Mm, DM(CHG2, "k"), "( %s ` k )" % k27f.MNRF, BD(CHG2, Mm), IDXp)
    r1, r2, r3 = c.st("simp1d", [kr], R1), c.st("simp2d", [kr], R2), c.st("simp3d", [kr], R3)
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RTG2), c.st("simprd", [r1], KPS(RTG2, NR))
    bdP = c.st("simprd", [r2], "%s = %s" % (BD(RTG2, Pp), PITG2))
    bdC = c.st("simprd", [c.st("simp3d", [r3], "( A. k e. %s %s = %s /\\ %s = %s )" % (Mm, DM(CHG2, "k"), "( %s ` k )" % k27f.MNRF, BD(CHG2, Mm), IDXp))], "%s = %s" % (BD(CHG2, Mm), IDXp))
    # X at U , its parameters
    NMH = "( ( ( %s e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) )" % (SG, D1, R0, D2, D3, D3, As, NN, KPS(As, NN), AGR, NMA)
    nmh = kasm.build(p, c, ((("%s e. %s" % (SG, D1), "%s e. %s" % (R0, D2)), ("T e. %s" % D3, "U e. %s" % D3)), (("%s e. KEx" % As, "%s e. _om" % NN, KPS(As, NN)), ("Y e. ~P _om", AGR, NMA))),
                     {"%s e. %s" % (SG, D1): sgd, "%s e. %s" % (R0, D2): r0, "%s e. _om" % NN: nn})
    xnm = c.st("syl", [nmh, p.st("kxtnm", [], "( %s -> %s = %s )" % (NMH, XTl(As, NN, R0, SG, "T"), XTl(As, NN, R0, SG, "U")))], "%s = %s" % (XTl(As, NN, R0, SG, "T"), XTl(As, NN, R0, SG, "U")))
    xU = c.st("eleqtrd", [xX, xnm], "X e. %s" % XTl(As, NN, R0, SG, "U"))
    _, xB = kparxt2_inst(p, c, As, sA, Pp, sP, Qq, sQ, kpA, R0, r0, "X", xU, s=SG, sl=sgd)
    xB2, _ = rw(p, c, xB, "X e. %s" % XTl(BD(As, Pp), Qq, PARt("X", Qq), SG, "U"), px, PARt("X", Qq), HP)
    hD = c.st("simpld", [xtshr_g(p, c, RTG2, rtK, SPM, spm, kps_le_n(p, c, RTG2, SPM, NR, None, None, A.le(SPM, NR), kpRT), R0, r0, "H", hX, "s", sS, "U", sU)], "H e. %s" % D2)
    hpD = c.st("syl2anc", [hD, sm1, p.st("kshncl", [], "( ( H e. %s /\\ suc %s e. _om ) -> %s e. %s )" % (D2, Mm, HP, D2))], "%s e. %s" % (HP, D2))
    kpAP = kps_le_n(p, c, As, Pp, NN, None, None, A.le(Pp, NN), kpA)
    bAK = bdex_at(p, c, As, sA, Pp, sP, kpAP)
    kpbA = kpsbd_at(p, c, As, sA, Pp, sP, Qq, sQ, kpA)
    xi = xtinsl_s(p, c, BD(As, Pp), bAK, Qq, sQ, kpbA, HP, hpD, sS, sU)
    xk0 = c.st("eleqtrrd", [xB2, xi], "X e. %s" % XTl(INSL(BD(As, Pp), USp), Qq, HP, "s", "U"))
    ai = kdminsl_at(p, c, As, sA, Pp, sP, kpAP)
    assert KBA == BD(INSL(As, USp), Pp)
    xk, _ = rw(p, c, xk0, "X e. %s" % XTl(INSL(BD(As, Pp), USp), Qq, HP, "s", "U"), c.st("eqcomd", [ai["bd"]], "%s = %s" % (INSL(BD(As, Pp), USp), KBA)), INSL(BD(As, Pp), USp), KBA)
    # the lift over the motive and the minor premises
    KLB = "( ( ( ( s e. %s /\\ H e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc %s e. _om ) /\\ ( %s e. _om /\\ %s ) ) /\\ X e. %s )" % (D1, D2, D3, KBA, Mm, Qq, KPS(KBA, Qq), XTl(KBA, Qq, HP, "s", "U"))
    klb = kasm.build(p, c, (((("s e. %s" % D1, "H e. %s" % D2, "U e. %s" % D3), "%s e. KEx" % KBA, "suc %s e. _om" % Mm), ("%s e. _om" % Qq, KPS(KBA, Qq))), "X e. %s" % XTl(KBA, Qq, HP, "s", "U")),
                     {"H e. %s" % D2: hD, "%s e. KEx" % KBA: kbK, "suc %s e. _om" % Mm: sm1, KPS(KBA, Qq): kpKB, "X e. %s" % XTl(KBA, Qq, HP, "s", "U"): xk})
    assert LA == LIFT(KBA, "suc %s" % Mm, "(/)")
    EXQ = "E. q e. %s %s = X" % (XTl(LA, Qq, "H", "s", "U"), MAPq("q"))
    ex = c.st("syl", [klb, p.st("kxtliftb", [], "( %s -> %s )" % (KLB, EXQ))], EXQ)
    # BD ( RTG2 , SPM ) = IDXp
    kpRP = kps_le_n(p, c, RTG2, Pp, NR, None, None, A.le(Pp, NR), kpRT)
    bc = c.st("syl2anc", [c.st("jca", [rtK, kpRP], "( %s e. KEx /\\ %s )" % (RTG2, KPS(RTG2, Pp))), c.st("jca", [sP, sm1], "( %s e. _om /\\ suc %s e. _om )" % (Pp, Mm)),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ suc %s e. _om ) ) -> %s = %s )" % (RTG2, KPS(RTG2, Pp), Pp, Mm, BD(BD(RTG2, Pp), "suc %s" % Mm), BD(RTG2, "( %s +o suc %s )" % (Pp, Mm))))],
               "%s = %s" % (BD(BD(RTG2, Pp), "suc %s" % Mm), BD(RTG2, "( %s +o suc %s )" % (Pp, Mm))))
    b1 = c.st("fveq1d", [c.st("fveq2d", [bdP], "( KBd ` %s ) = ( KBd ` %s )" % (BD(RTG2, Pp), PITG2))], "%s = %s" % (BD(BD(RTG2, Pp), "suc %s" % Mm), BD(PITG2, "suc %s" % Mm)))
    from k16b import MTp as MTp_
    assert PITG2 == "<. 5o , <. %s , %s >. >." % (MTp_, CHG2)
    b2 = c.st("syl", [sM, p.st("kbdsuc", [exl(p, MTp_), exl(p, CHG2)], "( %s e. _om -> %s = %s )" % (Mm, BD(PITG2, "suc %s" % Mm), BD(CHG2, Mm)))], "%s = %s" % (BD(PITG2, "suc %s" % Mm), BD(CHG2, Mm)))
    bR0 = c.st("eqtr3d", [bc, c.st("eqtrd", [c.st("eqtrd", [b1, b2], "%s = %s" % (BD(BD(RTG2, Pp), "suc %s" % Mm), BD(CHG2, Mm))), bdC], "%s = %s" % (BD(BD(RTG2, Pp), "suc %s" % Mm), IDXp))],
                "%s = %s" % (BD(RTG2, "( %s +o suc %s )" % (Pp, Mm)), IDXp))
    bR, _ = rw(p, c, bR0, "%s = %s" % (BD(RTG2, "( %s +o suc %s )" % (Pp, Mm)), IDXp), A.eq("( %s +o suc %s )" % (Pp, Mm), SPM), "( %s +o suc %s )" % (Pp, Mm), SPM)
    # DM ( IDXp , Q ) = MAJs
    _, o23 = pi_parts(p, c, PMB, MAJs, BODYs)
    dmIQ = c.st("eqtrd", [c.st("fveq2d", [c.st("fveq2d", [bdI], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(IDXp, Qq), PMB))], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(IDXp, Qq), PMB)),
                          c.st("a1i", [o23], "( 1st ` ( 2nd ` %s ) ) = %s" % (PMB, MAJs))], "%s = %s" % (DM(IDXp, Qq), MAJs))
    # for a q from kxtliftb
    QX = "q e. %s" % XTl(LA, Qq, "H", "s", "U")
    MQX = "%s = X" % MAPq("q")
    cq = Ctx(p, ((c.t, QX), MQX))
    chq = [c.H, tstr((c.t, QX)), cq.H]
    L = lambda lab, st: up(p, lab, st, chq)
    qX, mq = cq.get(QX), cq.get(MQX)
    sQq, sMq, sPq = L(sQ, "%s e. _om" % Qq), L(sM, "%s e. _om" % Mm), L(sP, "%s e. _om" % Pp)
    qsh = xtshr_g(p, cq, LA, L(laK, "%s e. KEx" % LA), Qq, sQq, L(kpLA, KPS(LA, Qq)), "H", L(hD, "H e. %s" % D2), "q", qX, "s", L(sS, "s e. %s" % D1), "U", L(sU, "U e. %s" % D3))
    qD = cq.st("simpld", [qsh], "q e. %s" % D2)
    MB = lambda x: "( q ` if ( %s e. %s , %s , ( suc %s +o %s ) ) )" % (x, Qq, x, Mm, x)

    def mq_at(cc, chc, x, xl):
        """( H -> ( X ` x ) = MB(x) )"""
        e1 = cc.st("fveq1d", [up(p, mq, MQX, chc)], "( %s ` %s ) = ( X ` %s )" % (MAPq("q"), x, x))
        e2 = fvmpt_at(p, cc, "v", MAPq("q"), MB, x, xl, p.st("fvex", [], "%s e. _V" % MB(x)))
        return cc.st("eqtr3d", [e1, e2], "( X ` %s ) = %s" % (x, MB(x)))

    def paq1(c2):
        ch = [cq.H, c2.H]
        ol = c2.get("c e. %s" % Qq)
        oo = elnn_l(p, c2, "c", ol, Qq, up(p, sQq, "%s e. _om" % Qq, ch))
        m = mq_at(c2, ch, "c", oo)
        it = c2.st("fveq2d", [c2.st("iftrued", [ol], "if ( c e. %s , c , ( suc %s +o c ) ) = c" % (Qq, Mm))], "%s = ( q ` c )" % MB("c"))
        return c2.st("eqcomd", [c2.st("eqtrd", [m, it], "( X ` c ) = ( q ` c )")], "( q ` c ) = ( X ` c )")
    aq1 = ral_intro(p, cq, "o", "c", Qq, lambda o: "( q ` %s ) = ( X ` %s )" % (o, o), paq1)

    def paq2(c2):
        ch = [cq.H, c2.H]
        ol = c2.get("c e. %s" % Pp)
        oo = elnn_l(p, c2, "c", ol, Pp, up(p, sPq, "%s e. _om" % Pp, ch))
        A2 = Arith(p, c2, {Qq: up(p, sQq, "%s e. _om" % Qq, ch), Mm: up(p, sMq, "%s e. _om" % Mm, ch), "c": oo})
        qc = A2.mem("( %s +o c )" % Qq)
        m = mq_at(c2, ch, "( %s +o c )" % Qq, qc)
        nq = c2.st("mpbid", [A2.le(Qq, "( %s +o c )" % Qq), c2.st("syl2anc", [c2.st("syl", [up(p, sQq, "%s e. _om" % Qq, ch), p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Qq, Qq))], "%s e. On" % Qq),
                                                                       c2.st("syl", [qc, p.st("nnon", [], "( ( %s +o c ) e. _om -> ( %s +o c ) e. On )" % (Qq, Qq))], "( %s +o c ) e. On" % Qq),
                                                                       p.st("ontri1", [], "( ( %s e. On /\\ ( %s +o c ) e. On ) -> ( %s C_ ( %s +o c ) <-> -. ( %s +o c ) e. %s ) )" % (Qq, Qq, Qq, Qq, Qq, Qq))],
                                                     "( %s C_ ( %s +o c ) <-> -. ( %s +o c ) e. %s )" % (Qq, Qq, Qq, Qq))], "-. ( %s +o c ) e. %s" % (Qq, Qq))
        it = c2.st("fveq2d", [c2.st("iffalsed", [nq], "if ( ( %s +o c ) e. %s , ( %s +o c ) , ( suc %s +o ( %s +o c ) ) ) = ( suc %s +o ( %s +o c ) )" % (Qq, Qq, Qq, Mm, Qq, Mm, Qq))],
                   "%s = ( q ` ( suc %s +o ( %s +o c ) ) )" % (MB("( %s +o c )" % Qq), Mm, Qq))
        ar = c2.st("fveq2d", [A2.eq("( %s +o c )" % QM, "( suc %s +o ( %s +o c ) )" % (Mm, Qq))], "( q ` ( %s +o c ) ) = ( q ` ( suc %s +o ( %s +o c ) ) )" % (QM, Mm, Qq))
        return c2.st("eqtr4d", [ar, c2.st("eqtrd", [m, it], "( X ` ( %s +o c ) ) = ( q ` ( suc %s +o ( %s +o c ) ) )" % (Qq, Mm, Qq))], "( q ` ( %s +o c ) ) = ( X ` ( %s +o c ) )" % (QM, Qq))
    aq2 = ral_intro(p, cq, "o", "c", Pp, lambda o: "( q ` ( %s +o %s ) ) = ( X ` ( %s +o %s ) )" % (QM, o, Qq, o), paq2)
    # the major premise's domain at q is the type former's body at X ( kvapp )
    Ht = (("s e. %s" % D1, "U e. %s" % D3, "T e. %s" % D3),
          (VALm, ("%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. KEx" % As), (KPS(As, NN), "%s e. %s" % (FIB, FD), "X e. %s" % XTl(As, NN, R0, SG, "T"))),
          (("q e. %s" % D2, "%s e. _om" % QM), ("A. o e. %s ( q ` o ) = ( X ` o )" % Qq, "A. o e. %s ( q ` ( %s +o o ) ) = ( X ` ( %s +o o ) )" % (Pp, QM, Qq))))
    hl = conj_build_l(p, cq, Ht, [L(sS, "s e. %s" % D1), L(sU, "U e. %s" % D3), L(sT, "T e. %s" % D3), L(valm, VALm), sPq, sQq, L(sA, "%s e. KEx" % As), L(kpA, KPS(As, NN)), L(fiD, "%s e. %s" % (FIB, FD)),
                                    L(xX, "X e. %s" % XTl(As, NN, R0, SG, "T")), qD, L(qm, "%s e. _om" % QM), aq1, aq2])
    mjv = cq.st("syl", [hl, p.st("kvapp", [], "( %s -> %s = ( %s ` X ) )" % (tstr(Ht), KIl(MAJs, "q", "s", "U"), FIB))], "%s = ( %s ` X )" % (KIl(MAJs, "q", "s", "U"), FIB))
    aM = cq.st("eleqtrrd", [L(aF, "A e. ( %s ` X )" % FIB), mjv], "A e. %s" % KIl(MAJs, "q", "s", "U"))
    aM2, _ = rw(p, cq, aM, "A e. %s" % KIl(MAJs, "q", "s", "U"), cq.st("eqcomd", [L(dmIQ, "%s = %s" % (DM(IDXp, Qq), MAJs))], "%s = %s" % (MAJs, DM(IDXp, Qq))), MAJs, DM(IDXp, Qq))
    aMI = cq.st("elind", [aM2, L(aL, "A e. LW")], "A e. ( %s i^i LW )" % KIl(DM(IDXp, Qq), "q", "s", "U"))
    # q KCons A through the index telescope and the major premise
    dmLI = ral_intro(p, cq, "k", "c", Qq, lambda k: "%s = %s" % (DM(LA, k), DM(IDXp, k)),
                     lambda c2: c2.st("eqcomd", [rsp_at(p, c2, "k", "c", Qq, lambda k: "%s = %s" % (DM(IDXp, k), DM(LA, k)), up(p, dmI, "A. k e. %s %s = %s" % (Qq, DM(IDXp, "k"), DM(LA, "k")), chq + [c2.H]), c2.get("c e. %s" % Qq))],
                                      "%s = %s" % (DM(LA, "c"), DM(IDXp, "c"))))
    xLI = kxtdm_inst(p, cq, LA, L(laK, "%s e. KEx" % LA), IDXp, L(idK, "%s e. KEx" % IDXp), Qq, sQq, L(kpLA, KPS(LA, Qq)), L(kpI, KPS(IDXp, Qq)), dmLI, "H", L(hD, "H e. %s" % D2), s="s", sl=L(sS, "s e. %s" % D1))
    qI = cq.st("eleqtrd", [qX, xLI], "q e. %s" % XTl(IDXp, Qq, "H", "s", "U"))
    ZQ = "( q KCons A )"
    SNH = "( ( s e. %s /\\ H e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, D2, D3, IDXp, Qq, KPS(IDXp, "suc %s" % Qq))
    DMQ = DM(IDXp, Qq)
    AY = lambda gg: "( %s i^i LW )" % KIl(DMQ, gg, "s", "U")
    UY = lambda gg: "U_ y e. %s { ( %s KCons y ) }" % (AY(gg), gg)
    UG = "U_ g e. %s %s" % (XTl(IDXp, Qq, "H", "s", "U"), UY("g"))
    snh = kasm.build(p, cq, (("s e. %s" % D1, "H e. %s" % D2, "U e. %s" % D3), ("%s e. KEx" % IDXp, "%s e. _om" % Qq, KPS(IDXp, "suc %s" % Qq))),
                     {"s e. %s" % D1: L(sS, "s e. %s" % D1), "H e. %s" % D2: L(hD, "H e. %s" % D2), "U e. %s" % D3: L(sU, "U e. %s" % D3), "%s e. KEx" % IDXp: L(idK, "%s e. KEx" % IDXp),
                      "%s e. _om" % Qq: sQq, KPS(IDXp, "suc %s" % Qq): L(kpIs, KPS(IDXp, "suc %s" % Qq))})
    sn = cq.st("syl", [snh, p.st("kxtsnoc", [], "( %s -> %s = %s )" % (SNH, XTl(IDXp, "suc %s" % Qq, "H", "s", "U"), UG))], "%s = %s" % (XTl(IDXp, "suc %s" % Qq, "H", "s", "U"), UG))
    s1 = cq.st("syl", [aMI, p.st("ssiun2s", [p.st("!cong", [], "( y = A -> { ( q KCons y ) } = { %s } )" % ZQ)], "( A e. %s -> { %s } C_ %s )" % (AY("q"), ZQ, UY("q")))], "{ %s } C_ %s" % (ZQ, UY("q")))
    s2 = cq.st("syl", [qI, p.st("ssiun2s", [p.st("!cong", [], "( g = q -> %s = %s )" % (UY("g"), UY("q")))], "( q e. %s -> %s C_ %s )" % (XTl(IDXp, Qq, "H", "s", "U"), UY("q"), UG))], "%s C_ %s" % (UY("q"), UG))
    zin = cq.st("sseldd", [cq.st("sstrd", [s1, s2], "{ %s } C_ %s" % (ZQ, UG)), cq.st("a1i", [p.st("snid", [p.st("ovex", [], "%s e. _V" % ZQ)], "%s e. { %s }" % (ZQ, ZQ))], "%s e. { %s }" % (ZQ, ZQ))], "%s e. %s" % (ZQ, UG))
    zqB0 = cq.st("eleqtrrd", [zin, sn], "%s e. %s" % (ZQ, XTl(IDXp, "suc %s" % Qq, "H", "s", "U")))
    zqB, _ = rw(p, cq, zqB0, "%s e. %s" % (ZQ, XTl(IDXp, "suc %s" % Qq, "H", "s", "U")), cq.st("eqcomd", [L(bR, "%s = %s" % (BD(RTG2, SPM), IDXp))], "%s = %s" % (IDXp, BD(RTG2, SPM))), IDXp, BD(RTG2, SPM))
    kpRS = kps_le_n(p, cq, RTG2, SPM, NR, None, None, L(A.le(SPM, NR), "%s C_ %s" % (SPM, NR)), L(kpRT, KPS(RTG2, NR)))
    zqJ = kxtjoin_inst(p, cq, RTG2, L(rtK, "%s e. KEx" % RTG2), kpRS, SPM, L(spm, "%s e. _om" % SPM), "suc %s" % Qq, L(sQ1, "suc %s e. _om" % Qq), R0, L(r0, "%s e. %s" % (R0, D2)), "H", L(hX, "H e. %s" % XTl(RTG2, SPM, R0, "s", "U")),
                       ZQ, zqB, "s", L(sS, "s e. %s" % D1), "U", L(sU, "U e. %s" % D3))
    zqX, _ = rw(p, cq, zqJ, "%s e. %s" % (ZQ, XTl(RTG2, "( %s +o suc %s )" % (SPM, Qq), R0, "s", "U")), L(A.eq("( %s +o suc %s )" % (SPM, Qq), NR), "( %s +o suc %s ) = %s" % (SPM, Qq, NR)), "( %s +o suc %s )" % (SPM, Qq), NR)
    # ZZ at q KCons A
    ZQs = lambda t: t.replace("z'", ZQ)
    X1q, ZZq = ZQs(X1), ZQs(ZZ)
    cu = Ctx(p, (cq.t, "u' e. _om"))
    uo = cu.get("u' e. _om")
    cm = cu.st("syl2anc", [cu.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"), uo, p.st("nnacom", [], "( ( 1o e. _om /\\ u' e. _om ) -> ( 1o +o u' ) = ( u' +o 1o ) )")], "( 1o +o u' ) = ( u' +o 1o )")
    os_ = cu.st("eqtrd", [cm, cu.st("syl", [cu.st("syl", [uo, p.st("nnon", [], "( u' e. _om -> u' e. On )")], "u' e. On"), p.st("oa1suc", [], "( u' e. On -> ( u' +o 1o ) = suc u' )")], "( u' +o 1o ) = suc u'")], "( 1o +o u' ) = suc u'")
    x1a = p.st("mpteq2dva", [cu.st("fveq2d", [os_], "( %s ` ( 1o +o u' ) ) = ( %s ` suc u' )" % (ZQ, ZQ))], "( %s -> %s = ( u' e. _om |-> ( %s ` suc u' ) ) )" % (cq.H, X1q, ZQ))
    x1b = cq.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( u' = v -> ( %s ` suc u' ) = ( %s ` suc v ) )" % (ZQ, ZQ))], "( u' e. _om |-> ( %s ` suc u' ) ) = ( v e. _om |-> ( %s ` suc v ) )" % (ZQ, ZQ))],
                "( u' e. _om |-> ( %s ` suc u' ) ) = ( v e. _om |-> ( %s ` suc v ) )" % (ZQ, ZQ))
    x1c = cq.st("syl2anc", [qD, L(aL, "A e. LW"), p.st("kushcons", [], "( ( q e. %s /\\ A e. LW ) -> ( v e. _om |-> ( %s ` suc v ) ) = q )" % (D2, ZQ))], "( v e. _om |-> ( %s ` suc v ) ) = q" % ZQ)
    x1q = cq.st("eqtrd", [cq.st("eqtrd", [x1a, x1b], "%s = ( v e. _om |-> ( %s ` suc v ) )" % (X1q, ZQ)), x1c], "%s = q" % X1q)
    ZZn = "( q' e. _om |-> ( q ` if ( q' e. %s , q' , ( suc %s +o q' ) ) ) )" % (Qq, Mm)
    zz1 = cq.st("syl", [x1q, p.st("!cong", [], "( %s = q -> %s = %s )" % (X1q, ZZq, ZZn))], "%s = %s" % (ZZq, ZZn))
    zz2 = cq.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( q' = v -> ( q ` if ( q' e. %s , q' , ( suc %s +o q' ) ) ) = ( q ` if ( v e. %s , v , ( suc %s +o v ) ) ) )" % (Qq, Mm, Qq, Mm))], "%s = %s" % (ZZn, MAPq("q")))], "%s = %s" % (ZZn, MAPq("q")))
    zzq = cq.st("eqtrd", [cq.st("eqtrd", [zz1, zz2], "%s = %s" % (ZZq, MAPq("q"))), mq], "%s = X" % ZZq)
    z0 = cq.st("syl2anc", [qD, L(aL, "A e. LW"), p.st("kconsv0", [], "( ( q e. %s /\\ A e. LW ) -> ( %s ` (/) ) = A )" % (D2, ZQ))], "( %s ` (/) ) = A" % ZQ)

    def pxs(c2):
        ch = [cq.H, c2.H]
        vl = c2.get("a e. %s" % SPM)
        A2 = Arith(p, c2, {Qq: up(p, sQq, "%s e. _om" % Qq, ch), Pp: up(p, sPq, "%s e. _om" % Pp, ch), Mm: up(p, sMq, "%s e. _om" % Mm, ch)})
        ao = elnn_l(p, c2, "a", vl, SPM, A2.mem(SPM))
        A2.labs["a"] = ao
        qa = A2.mem("( %s +o a )" % Qq)
        e1 = c2.st("fveq2d", [A2.eq("( suc %s +o a )" % Qq, "suc ( %s +o a )" % Qq)], "( %s ` ( suc %s +o a ) ) = ( %s ` suc ( %s +o a ) )" % (ZQ, Qq, ZQ, Qq))
        e2 = c2.st("syl3anc", [up(p, qD, "q e. %s" % D2, ch), up(p, L(aL, "A e. LW"), "A e. LW", ch), qa, p.st("kconsvs", [], "( ( q e. %s /\\ A e. LW /\\ ( %s +o a ) e. _om ) -> ( %s ` suc ( %s +o a ) ) = ( q ` ( %s +o a ) ) )" % (D2, Qq, ZQ, Qq, Qq))],
                   "( %s ` suc ( %s +o a ) ) = ( q ` ( %s +o a ) )" % (ZQ, Qq, Qq))
        al = cq.st("simprd", [qsh], "A. v e. _om ( q ` ( %s +o v ) ) = ( H ` v )" % Qq)
        e3 = rsp_at(p, c2, "v", "a", "_om", lambda v: "( q ` ( %s +o %s ) ) = ( H ` %s )" % (Qq, v, v), up(p, al, "A. v e. _om ( q ` ( %s +o v ) ) = ( H ` v )" % Qq, ch), ao)
        return c2.st("eqtrd", [c2.st("eqtrd", [e1, e2], "( %s ` ( suc %s +o a ) ) = ( q ` ( %s +o a ) )" % (ZQ, Qq, Qq)), e3], "( %s ` ( suc %s +o a ) ) = ( H ` a )" % (ZQ, Qq))
    xs = ral_intro(p, cq, "v", "a", SPM, lambda v: "( %s ` ( suc %s +o %s ) ) = ( H ` %s )" % (ZQ, Qq, v, v), pxs)
    PSI = lambda z: "( %s = X /\\ ( %s ` (/) ) = A /\\ A. v e. %s ( %s ` ( suc %s +o v ) ) = ( H ` v ) )" % (ZZ.replace("z'", z), z, SPM, z, Qq)
    assert KIOZZ_C == "E. z' e. %s %s" % (XTl(RTG2, NR, R0, "s", "U"), PSI("z'"))
    ps = cq.st("3jca", [zzq, z0, xs], PSI(ZQ))
    rs = p.st("rspcev", [p.st("!cong", [], "( z' = %s -> ( %s <-> %s ) )" % (ZQ, PSI("z'"), PSI(ZQ)))], "( ( %s e. %s /\\ %s ) -> %s )" % (ZQ, XTl(RTG2, NR, R0, "s", "U"), PSI(ZQ), KIOZZ_C))
    fin = cq.st("syl2anc", [zqX, ps, rs], KIOZZ_C)
    r = p.st("rexlimdva", [p.st("ex", [fin], "( %s -> ( %s -> %s ) )" % (tstr((c.t, QX)), MQX, KIOZZ_C))], "( %s -> ( %s -> %s ) )" % (c.H, EXQ, KIOZZ_C))
    c.st("mpd", [ex, r], KIOZZ_C)
    p.done()


if __name__ == "__main__":
    gen_kiozz()
    open("k30g.msrc", "w").write("\n".join(kh.L) + "\n")
