#!/usr/bin/env python3
"""Step 4c, M5 (k44, seventh part): ` kmiozz ` (k30g's ` kiozz ` for a
mutual block): given the values ` V ` of the parameters, the motives and
the minor premises (reached through the first binders of the recursor type
of former ` E ` , with motive types ` ( H ` e ) ` and minor premises
` ( G ` k ) ` ), a valuation ` X ` of ` E ` 's telescope at the type's levels
whose parameters are those of ` V ` , and a value ` A ` in the body of
` E ` 's value at ` X ` , there is a valuation ` z' ` reached through all of
the recursor type's binders with indices and parameters ` X ` , major
premise ` A ` and ` V ` after the indices ( ` kxtliftb ` over the ` n + M `
motives and minor premises, ` kmvapp ` , ` kxtsnoc ` , ` kxtjoin ` ).
Writes k44g.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, FD, KPS, rw, up
from k13c import rsp_at, ral_intro
from k15b import R0
from k16a import BD, DM, LIFT, INSL, PARt, pi_parts
from k16c import XTl, KIl
from k16d import kparxt2_inst, kxtdm_inst, xtshr_g, elnn_l, fvmpt_at, kps_le_n, conj_build_l
from k17c import bdex_at, kpsbd_at, kxtjoin_inst
from k41h import Pp, NF, Mm, USp
from k41e import KMIDX_H, kmidx_out, As, Qq, NN, KBA, LA, IDXp, MAJs, PMB, BODYs, QNM, NFM, A1p
from k41f import RTGm, NRm, KMRTGSH_H
from k42h import AGR
import k43a
from k43b import SG, ZZ, X1, NMA
from k43c import FIB, VALm
from k44f import xtinsl_m, kdminsl_m, sg_d1m
from karith import Arith

SPM = "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
N2 = "( %s +o %s )" % (Pp, NFM)
MNF = "( %s +o %s )" % (Mm, NF)
VP = "( w e. _om |-> ( V ` ( %s +o w ) ) )" % NFM
MAPq = lambda q: "( v e. _om |-> ( %s ` if ( v e. %s , v , ( %s +o v ) ) ) )" % (q, Qq, NFM)
XS = "A. v e. %s ( z' ` ( suc %s +o v ) ) = ( V ` v )" % (SPM, Qq)
KIOZZ_H = ((KMRTGSH_H, ("s e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3)), (("Y e. ~P _om", AGR, NMA), (VALm, "%s e. %s" % (FIB, FD))),
           (("V e. %s" % XTl(RTGm, SPM, R0, "s", "U"), "X e. %s" % XTl(As, NN, R0, SG, "T"), "%s = %s" % (PARt("X", Qq), VP)), ("A e. ( %s ` X )" % FIB, "A e. LW")))
for _v in (" V ", " X ", " A ", " q "):
    assert _v not in " %s " % tstr(KIOZZ_H[0]), _v
KIOZZ_C = "E. z' e. %s ( %s = X /\\ ( z' ` (/) ) = A /\\ %s )" % (XTl(RTGm, NRm, R0, "s", "U"), ZZ, XS)


def gen_kmiozz():
    p = P("kmiozz", "A valuation reached through the binders of the recursor type of former ` E ` of a mutual block with given parameters, motives "
          "and minor premises, indices and parameters, and major premise.")
    c = Ctx(p, KIOZZ_H)
    g = c.get
    sS, sT, sU = g("s e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3)
    sP, sQ, sM, sN, sA, kpA = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("%s e. _om" % NF), g("%s e. KEx" % As), g(KPS(As, NN))
    vX, xX, px, aF, aL = g("V e. %s" % XTl(RTGm, SPM, R0, "s", "U")), g("X e. %s" % XTl(As, NN, R0, SG, "T")), g("%s = %s" % (PARt("X", Qq), VP)), g("A e. ( %s ` X )" % FIB), g("A e. LW")
    valm, fiD = g(VALm), g("%s e. %s" % (FIB, FD))
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM, NF: sN})
    spm, smm, sQ1, nn, nr, qnm = A.mem(SPM), A.mem(NFM), A.mem("suc %s" % Qq), A.mem(NN), A.mem(NRm), A.mem(QNM)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    sgd = sg_d1m(p, c, sS)
    # the shapes ( kmidx , kmrtgsh )
    f = k43a.mfacts(p, c)
    b = k43a.bd_rt(p, c, f, A)
    KO = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % kmidx_out()
    ki = c.st("syl", [g(tstr(KMIDX_H)), p.st("kmidx", [], "( %s -> %s )" % (tstr(KMIDX_H), KO))], KO)
    o5 = c.st("simprd", [c.st("simprd", [ki], "( %s /\\ %s )" % kmidx_out()[3:])], kmidx_out()[4])
    kpIs = c.st("simp2d", [o5], KPS(IDXp, "suc %s" % Qq))
    rtK, kpRT = f["rtK"], f["kpRT"]
    # X at U , its parameters
    NMH = "( ( ( %s e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) )" % (SG, D1, R0, D2, D3, D3, As, NN, KPS(As, NN), AGR, NMA)
    nmh = kasm.build(p, c, ((("%s e. %s" % (SG, D1), "%s e. %s" % (R0, D2)), ("T e. %s" % D3, "U e. %s" % D3)), (("%s e. KEx" % As, "%s e. _om" % NN, KPS(As, NN)), ("Y e. ~P _om", AGR, NMA))),
                     {"%s e. %s" % (SG, D1): sgd, "%s e. %s" % (R0, D2): r0, "%s e. _om" % NN: nn})
    xnm = c.st("syl", [nmh, p.st("kxtnm", [], "( %s -> %s = %s )" % (NMH, XTl(As, NN, R0, SG, "T"), XTl(As, NN, R0, SG, "U")))], "%s = %s" % (XTl(As, NN, R0, SG, "T"), XTl(As, NN, R0, SG, "U")))
    xU = c.st("eleqtrd", [xX, xnm], "X e. %s" % XTl(As, NN, R0, SG, "U"))
    _, xB = kparxt2_inst(p, c, As, sA, Pp, sP, Qq, sQ, kpA, R0, r0, "X", xU, s=SG, sl=sgd)
    xB2, _ = rw(p, c, xB, "X e. %s" % XTl(BD(As, Pp), Qq, PARt("X", Qq), SG, "U"), px, PARt("X", Qq), VP)
    kpRS = kps_le_n(p, c, RTGm, SPM, NRm, None, None, A.le(SPM, NRm), kpRT)
    vD = c.st("simpld", [xtshr_g(p, c, RTGm, rtK, SPM, spm, kpRS, R0, r0, "V", vX, "s", sS, "U", sU)], "V e. %s" % D2)
    vpD = c.st("syl2anc", [vD, smm, p.st("kshncl", [], "( ( V e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, NFM, VP, D2))], "%s e. %s" % (VP, D2))
    kpAP = kps_le_n(p, c, As, Pp, NN, None, None, A.le(Pp, NN), kpA)
    bAK = bdex_at(p, c, As, sA, Pp, sP, kpAP)
    kpbA = kpsbd_at(p, c, As, sA, Pp, sP, Qq, sQ, kpA)
    xi = xtinsl_m(p, c, BD(As, Pp), bAK, Qq, sQ, kpbA, VP, vpD, sS, sU)
    xk0 = c.st("eleqtrrd", [xB2, xi], "X e. %s" % XTl(INSL(BD(As, Pp), USp), Qq, VP, "s", "U"))
    ai = kdminsl_m(p, c, As, sA, Pp, sP, kpAP)
    assert KBA == BD(INSL(As, USp), Pp) and A1p == INSL(As, USp)
    xk, _ = rw(p, c, xk0, "X e. %s" % XTl(INSL(BD(As, Pp), USp), Qq, VP, "s", "U"), c.st("eqcomd", [ai["bd"]], "%s = %s" % (INSL(BD(As, Pp), USp), KBA)), INSL(BD(As, Pp), USp), KBA)
    # the lift over the motives and the minor premises
    KLB = "( ( ( ( s e. %s /\\ V e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s e. _om /\\ %s ) ) /\\ X e. %s )" % (D1, D2, D3, KBA, NFM, Qq, KPS(KBA, Qq), XTl(KBA, Qq, VP, "s", "U"))
    klb = kasm.build(p, c, (((("s e. %s" % D1, "V e. %s" % D2, "U e. %s" % D3), "%s e. KEx" % KBA, "%s e. _om" % NFM), ("%s e. _om" % Qq, KPS(KBA, Qq))), "X e. %s" % XTl(KBA, Qq, VP, "s", "U")),
                     {"V e. %s" % D2: vD, "%s e. KEx" % KBA: f["kbaK"], "%s e. _om" % NFM: smm, KPS(KBA, Qq): f["kpKBA"], "X e. %s" % XTl(KBA, Qq, VP, "s", "U"): xk})
    assert LA == LIFT(KBA, NFM, "(/)") and VP == PARt("V", NFM)
    EXQ = "E. q e. %s %s = X" % (XTl(LA, Qq, "V", "s", "U"), MAPq("q"))
    ex = c.st("syl", [klb, p.st("kxtliftb", [], "( %s -> %s )" % (KLB, EXQ))], EXQ)
    # BD ( RTGm , SPM ) = IDXp ; DM ( IDXp , Q ) = MAJs
    bR, _ = rw(p, c, b["bdN2"], "%s = %s" % (BD(RTGm, N2), IDXp), A.eq(N2, SPM), N2, SPM)
    _, o23 = pi_parts(p, c, PMB, MAJs, BODYs)
    dmIQ = c.st("eqtrd", [c.st("fveq2d", [c.st("fveq2d", [f["bdID"]], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(IDXp, Qq), PMB))], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(IDXp, Qq), PMB)),
                          c.st("a1i", [o23], "( 1st ` ( 2nd ` %s ) ) = %s" % (PMB, MAJs))], "%s = %s" % (DM(IDXp, Qq), MAJs))
    # for a q from kxtliftb
    QX = "q e. %s" % XTl(LA, Qq, "V", "s", "U")
    MQX = "%s = X" % MAPq("q")
    cq = Ctx(p, ((c.t, QX), MQX))
    chq = [c.H, tstr((c.t, QX)), cq.H]
    L = lambda lab, st: up(p, lab, st, chq)
    qX, mq = cq.get(QX), cq.get(MQX)
    sQq, sMq, sPq, sNq = L(sQ, "%s e. _om" % Qq), L(sM, "%s e. _om" % Mm), L(sP, "%s e. _om" % Pp), L(sN, "%s e. _om" % NF)
    qsh = xtshr_g(p, cq, LA, L(f["laK"], "%s e. KEx" % LA), Qq, sQq, L(f["kpLA"], KPS(LA, Qq)), "V", L(vD, "V e. %s" % D2), "q", qX, "s", L(sS, "s e. %s" % D1), "U", L(sU, "U e. %s" % D3))
    qD = cq.st("simpld", [qsh], "q e. %s" % D2)
    MB = lambda x: "( q ` if ( %s e. %s , %s , ( %s +o %s ) ) )" % (x, Qq, x, NFM, x)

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
        it = c2.st("fveq2d", [c2.st("iftrued", [ol], "if ( c e. %s , c , ( %s +o c ) ) = c" % (Qq, NFM))], "%s = ( q ` c )" % MB("c"))
        return c2.st("eqcomd", [c2.st("eqtrd", [m, it], "( X ` c ) = ( q ` c )")], "( q ` c ) = ( X ` c )")
    aq1 = ral_intro(p, cq, "o", "c", Qq, lambda o: "( q ` %s ) = ( X ` %s )" % (o, o), paq1)

    def paq2(c2):
        ch = [cq.H, c2.H]
        ol = c2.get("c e. %s" % Pp)
        oo = elnn_l(p, c2, "c", ol, Pp, up(p, sPq, "%s e. _om" % Pp, ch))
        A2 = Arith(p, c2, {Qq: up(p, sQq, "%s e. _om" % Qq, ch), Mm: up(p, sMq, "%s e. _om" % Mm, ch), NF: up(p, sNq, "%s e. _om" % NF, ch), "c": oo})
        qc = A2.mem("( %s +o c )" % Qq)
        m = mq_at(c2, ch, "( %s +o c )" % Qq, qc)
        nq = c2.st("mpbid", [A2.le(Qq, "( %s +o c )" % Qq), c2.st("syl2anc", [c2.st("syl", [up(p, sQq, "%s e. _om" % Qq, ch), p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Qq, Qq))], "%s e. On" % Qq),
                                                                       c2.st("syl", [qc, p.st("nnon", [], "( ( %s +o c ) e. _om -> ( %s +o c ) e. On )" % (Qq, Qq))], "( %s +o c ) e. On" % Qq),
                                                                       p.st("ontri1", [], "( ( %s e. On /\\ ( %s +o c ) e. On ) -> ( %s C_ ( %s +o c ) <-> -. ( %s +o c ) e. %s ) )" % (Qq, Qq, Qq, Qq, Qq, Qq))],
                                                     "( %s C_ ( %s +o c ) <-> -. ( %s +o c ) e. %s )" % (Qq, Qq, Qq, Qq))], "-. ( %s +o c ) e. %s" % (Qq, Qq))
        it = c2.st("fveq2d", [c2.st("iffalsed", [nq], "if ( ( %s +o c ) e. %s , ( %s +o c ) , ( %s +o ( %s +o c ) ) ) = ( %s +o ( %s +o c ) )" % (Qq, Qq, Qq, NFM, Qq, NFM, Qq))],
                   "%s = ( q ` ( %s +o ( %s +o c ) ) )" % (MB("( %s +o c )" % Qq), NFM, Qq))
        ar = c2.st("fveq2d", [A2.eq("( %s +o c )" % QNM, "( %s +o ( %s +o c ) )" % (NFM, Qq))], "( q ` ( %s +o c ) ) = ( q ` ( %s +o ( %s +o c ) ) )" % (QNM, NFM, Qq))
        return c2.st("eqtr4d", [ar, c2.st("eqtrd", [m, it], "( X ` ( %s +o c ) ) = ( q ` ( %s +o ( %s +o c ) ) )" % (Qq, NFM, Qq))], "( q ` ( %s +o c ) ) = ( X ` ( %s +o c ) )" % (QNM, Qq))
    aq2 = ral_intro(p, cq, "o", "c", Pp, lambda o: "( q ` ( %s +o %s ) ) = ( X ` ( %s +o %s ) )" % (QNM, o, Qq, o), paq2)
    # the major premise's domain at q is the body of E's value at X ( kmvapp )
    Ht = (("s e. %s" % D1, "U e. %s" % D3, "T e. %s" % D3),
          (VALm, ("%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. KEx" % As), (KPS(As, NN), "%s e. %s" % (FIB, FD), "X e. %s" % XTl(As, NN, R0, SG, "T"))),
          (("q e. %s" % D2, "%s e. _om" % QNM), ("A. o e. %s ( q ` o ) = ( X ` o )" % Qq, "A. o e. %s ( q ` ( %s +o o ) ) = ( X ` ( %s +o o ) )" % (Pp, QNM, Qq))))
    hl = conj_build_l(p, cq, Ht, [L(sS, "s e. %s" % D1), L(sU, "U e. %s" % D3), L(sT, "T e. %s" % D3), L(valm, VALm), sPq, sQq, L(sA, "%s e. KEx" % As), L(kpA, KPS(As, NN)), L(fiD, "%s e. %s" % (FIB, FD)),
                                    L(xX, "X e. %s" % XTl(As, NN, R0, SG, "T")), qD, L(qnm, "%s e. _om" % QNM), aq1, aq2])
    mjv = cq.st("syl", [hl, p.st("kmvapp", [], "( %s -> %s = ( %s ` X ) )" % (tstr(Ht), KIl(MAJs, "q", "s", "U"), FIB))], "%s = ( %s ` X )" % (KIl(MAJs, "q", "s", "U"), FIB))
    aM = cq.st("eleqtrrd", [L(aF, "A e. ( %s ` X )" % FIB), mjv], "A e. %s" % KIl(MAJs, "q", "s", "U"))
    aM2, _ = rw(p, cq, aM, "A e. %s" % KIl(MAJs, "q", "s", "U"), cq.st("eqcomd", [L(dmIQ, "%s = %s" % (DM(IDXp, Qq), MAJs))], "%s = %s" % (MAJs, DM(IDXp, Qq))), MAJs, DM(IDXp, Qq))
    aMI = cq.st("elind", [aM2, L(aL, "A e. LW")], "A e. ( %s i^i LW )" % KIl(DM(IDXp, Qq), "q", "s", "U"))
    # q KCons A through the index telescope and the major premise
    dmLI = ral_intro(p, cq, "k", "c", Qq, lambda k: "%s = %s" % (DM(LA, k), DM(IDXp, k)),
                     lambda c2: c2.st("eqcomd", [rsp_at(p, c2, "k", "c", Qq, lambda k: "%s = %s" % (DM(IDXp, k), DM(LA, k)), up(p, f["dmID"], "A. k e. %s %s = %s" % (Qq, DM(IDXp, "k"), DM(LA, "k")), chq + [c2.H]), c2.get("c e. %s" % Qq))],
                                      "%s = %s" % (DM(LA, "c"), DM(IDXp, "c"))))
    xLI = kxtdm_inst(p, cq, LA, L(f["laK"], "%s e. KEx" % LA), IDXp, L(f["idK"], "%s e. KEx" % IDXp), Qq, sQq, L(f["kpLA"], KPS(LA, Qq)), L(f["kpID"], KPS(IDXp, Qq)), dmLI, "V", L(vD, "V e. %s" % D2), s="s", sl=L(sS, "s e. %s" % D1))
    qI = cq.st("eleqtrd", [qX, xLI], "q e. %s" % XTl(IDXp, Qq, "V", "s", "U"))
    ZQ = "( q KCons A )"
    SNH = "( ( s e. %s /\\ V e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, D2, D3, IDXp, Qq, KPS(IDXp, "suc %s" % Qq))
    DMQ = DM(IDXp, Qq)
    AY = lambda gg: "( %s i^i LW )" % KIl(DMQ, gg, "s", "U")
    UY = lambda gg: "U_ y e. %s { ( %s KCons y ) }" % (AY(gg), gg)
    UG = "U_ g e. %s %s" % (XTl(IDXp, Qq, "V", "s", "U"), UY("g"))
    snh = kasm.build(p, cq, (("s e. %s" % D1, "V e. %s" % D2, "U e. %s" % D3), ("%s e. KEx" % IDXp, "%s e. _om" % Qq, KPS(IDXp, "suc %s" % Qq))),
                     {"s e. %s" % D1: L(sS, "s e. %s" % D1), "V e. %s" % D2: L(vD, "V e. %s" % D2), "U e. %s" % D3: L(sU, "U e. %s" % D3), "%s e. KEx" % IDXp: L(f["idK"], "%s e. KEx" % IDXp),
                      "%s e. _om" % Qq: sQq, KPS(IDXp, "suc %s" % Qq): L(kpIs, KPS(IDXp, "suc %s" % Qq))})
    sn = cq.st("syl", [snh, p.st("kxtsnoc", [], "( %s -> %s = %s )" % (SNH, XTl(IDXp, "suc %s" % Qq, "V", "s", "U"), UG))], "%s = %s" % (XTl(IDXp, "suc %s" % Qq, "V", "s", "U"), UG))
    s1 = cq.st("syl", [aMI, p.st("ssiun2s", [p.st("!cong", [], "( y = A -> { ( q KCons y ) } = { %s } )" % ZQ)], "( A e. %s -> { %s } C_ %s )" % (AY("q"), ZQ, UY("q")))], "{ %s } C_ %s" % (ZQ, UY("q")))
    s2 = cq.st("syl", [qI, p.st("ssiun2s", [p.st("!cong", [], "( g = q -> %s = %s )" % (UY("g"), UY("q")))], "( q e. %s -> %s C_ %s )" % (XTl(IDXp, Qq, "V", "s", "U"), UY("q"), UG))], "%s C_ %s" % (UY("q"), UG))
    zin = cq.st("sseldd", [cq.st("sstrd", [s1, s2], "{ %s } C_ %s" % (ZQ, UG)), cq.st("a1i", [p.st("snid", [p.st("ovex", [], "%s e. _V" % ZQ)], "%s e. { %s }" % (ZQ, ZQ))], "%s e. { %s }" % (ZQ, ZQ))], "%s e. %s" % (ZQ, UG))
    zqB0 = cq.st("eleqtrrd", [zin, sn], "%s e. %s" % (ZQ, XTl(IDXp, "suc %s" % Qq, "V", "s", "U")))
    zqB, _ = rw(p, cq, zqB0, "%s e. %s" % (ZQ, XTl(IDXp, "suc %s" % Qq, "V", "s", "U")), cq.st("eqcomd", [L(bR, "%s = %s" % (BD(RTGm, SPM), IDXp))], "%s = %s" % (IDXp, BD(RTGm, SPM))), IDXp, BD(RTGm, SPM))
    zqJ = kxtjoin_inst(p, cq, RTGm, L(rtK, "%s e. KEx" % RTGm), L(kpRS, KPS(RTGm, SPM)), SPM, L(spm, "%s e. _om" % SPM), "suc %s" % Qq, L(sQ1, "suc %s e. _om" % Qq), R0, L(r0, "%s e. %s" % (R0, D2)), "V", L(vX, "V e. %s" % XTl(RTGm, SPM, R0, "s", "U")),
                       ZQ, zqB, "s", L(sS, "s e. %s" % D1), "U", L(sU, "U e. %s" % D3))
    zqX, _ = rw(p, cq, zqJ, "%s e. %s" % (ZQ, XTl(RTGm, "( %s +o suc %s )" % (SPM, Qq), R0, "s", "U")), L(A.eq("( %s +o suc %s )" % (SPM, Qq), NRm), "( %s +o suc %s ) = %s" % (SPM, Qq, NRm)), "( %s +o suc %s )" % (SPM, Qq), NRm)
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
    ZZn = "( q' e. _om |-> ( q ` if ( q' e. %s , q' , ( %s +o q' ) ) ) )" % (Qq, MNF)
    zz1 = cq.st("syl", [x1q, p.st("!cong", [], "( %s = q -> %s = %s )" % (X1q, ZZq, ZZn))], "%s = %s" % (ZZq, ZZn))
    mnf = cq.st("syl2anc", [sMq, sNq, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> %s = %s )" % (Mm, NF, MNF, NFM))], "%s = %s" % (MNF, NFM))
    zz1b, ZZ1B = rw(p, cq, zz1, "%s = %s" % (ZZq, ZZn), mnf, MNF, NFM)
    ZZm = ZZn.replace(MNF, NFM)
    assert ZZ1B == "%s = %s" % (ZZq.replace(MNF, NFM), ZZm)
    zz2 = cq.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( q' = v -> ( q ` if ( q' e. %s , q' , ( %s +o q' ) ) ) = ( q ` if ( v e. %s , v , ( %s +o v ) ) ) )" % (Qq, NFM, Qq, NFM))], "%s = %s" % (ZZm, MAPq("q")))], "%s = %s" % (ZZm, MAPq("q")))
    zzm = cq.st("eqtrd", [cq.st("eqtrd", [zz1b, zz2], "%s = %s" % (ZZq.replace(MNF, NFM), MAPq("q"))), mq], "%s = X" % ZZq.replace(MNF, NFM))
    zzq, _ = rw(p, cq, zzm, "%s = X" % ZZq.replace(MNF, NFM), cq.st("eqcomd", [mnf], "%s = %s" % (NFM, MNF)), NFM, MNF)
    z0 = cq.st("syl2anc", [qD, L(aL, "A e. LW"), p.st("kconsv0", [], "( ( q e. %s /\\ A e. LW ) -> ( %s ` (/) ) = A )" % (D2, ZQ))], "( %s ` (/) ) = A" % ZQ)

    def pxs(c2):
        ch = [cq.H, c2.H]
        vl = c2.get("a e. %s" % SPM)
        A2 = Arith(p, c2, {Qq: up(p, sQq, "%s e. _om" % Qq, ch), Pp: up(p, sPq, "%s e. _om" % Pp, ch), Mm: up(p, sMq, "%s e. _om" % Mm, ch), NF: up(p, sNq, "%s e. _om" % NF, ch)})
        ao = elnn_l(p, c2, "a", vl, SPM, A2.mem(SPM))
        A2.labs["a"] = ao
        qa = A2.mem("( %s +o a )" % Qq)
        e1 = c2.st("fveq2d", [A2.eq("( suc %s +o a )" % Qq, "suc ( %s +o a )" % Qq)], "( %s ` ( suc %s +o a ) ) = ( %s ` suc ( %s +o a ) )" % (ZQ, Qq, ZQ, Qq))
        e2 = c2.st("syl3anc", [up(p, qD, "q e. %s" % D2, ch), up(p, L(aL, "A e. LW"), "A e. LW", ch), qa, p.st("kconsvs", [], "( ( q e. %s /\\ A e. LW /\\ ( %s +o a ) e. _om ) -> ( %s ` suc ( %s +o a ) ) = ( q ` ( %s +o a ) ) )" % (D2, Qq, ZQ, Qq, Qq))],
                   "( %s ` suc ( %s +o a ) ) = ( q ` ( %s +o a ) )" % (ZQ, Qq, Qq))
        al = cq.st("simprd", [qsh], "A. v e. _om ( q ` ( %s +o v ) ) = ( V ` v )" % Qq)
        e3 = rsp_at(p, c2, "v", "a", "_om", lambda v: "( q ` ( %s +o %s ) ) = ( V ` %s )" % (Qq, v, v), up(p, al, "A. v e. _om ( q ` ( %s +o v ) ) = ( V ` v )" % Qq, ch), ao)
        return c2.st("eqtrd", [c2.st("eqtrd", [e1, e2], "( %s ` ( suc %s +o a ) ) = ( q ` ( %s +o a ) )" % (ZQ, Qq, Qq)), e3], "( %s ` ( suc %s +o a ) ) = ( V ` a )" % (ZQ, Qq))
    xs = ral_intro(p, cq, "v", "a", SPM, lambda v: "( %s ` ( suc %s +o %s ) ) = ( V ` %s )" % (ZQ, Qq, v, v), pxs)
    PSI = lambda z: "( %s = X /\\ ( %s ` (/) ) = A /\\ A. v e. %s ( %s ` ( suc %s +o v ) ) = ( V ` v ) )" % (ZZ.replace("z'", z), z, SPM, z, Qq)
    assert KIOZZ_C == "E. z' e. %s %s" % (XTl(RTGm, NRm, R0, "s", "U"), PSI("z'"))
    ps = cq.st("3jca", [zzq, z0, xs], PSI(ZQ))
    rs = p.st("rspcev", [p.st("!cong", [], "( z' = %s -> ( %s <-> %s ) )" % (ZQ, PSI("z'"), PSI(ZQ)))], "( ( %s e. %s /\\ %s ) -> %s )" % (ZQ, XTl(RTGm, NRm, R0, "s", "U"), PSI(ZQ), KIOZZ_C))
    fin = cq.st("syl2anc", [zqX, ps, rs], KIOZZ_C)
    r = p.st("rexlimdva", [p.st("ex", [fin], "( %s -> ( %s -> %s ) )" % (tstr((c.t, QX)), MQX, KIOZZ_C))], "( %s -> ( %s -> %s ) )" % (c.H, EXQ, KIOZZ_C))
    c.st("mpd", [ex, r], KIOZZ_C)
    p.done()


if __name__ == "__main__":
    gen_kmiozz()
    open("k44g.msrc", "w").write("\n".join(kh.L) + "\n")
