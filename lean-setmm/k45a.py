#!/usr/bin/env python3
"""Step 4c, M5 (k45, closedness of a mutual block's recursor types and
rules), first part: ` kmclrtg ` : the recursor type of former ` E ` with
motive types ` ( H ` k ) ` and minor premises ` ( G ` k ) ` is closed when
the parameters' telescope ` A1z ` and former ` E ` 's type are closed, each
motive type ` k ` is closed below ` P + k ` and each minor premise ` k `
below ` ( P + n ) + k ` ( k18b's ` kclrt ` : the binder types through
` kmrtgsh ` , the index telescope through ` kmidx ` ); ` kmclmt ` : the motive
type of former ` E ` is closed below ` P + E ` .  Writes k45a.msrc."""
import kh
from kh import P, D1, D3
from kind import Ctx, tstr, CL
import kasm
from k13b import KPS, trep, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC, INSL
from k16d import kps_le_n
from k17c import bdex_at
from k18a import BA, CLv, cl_eq, node_split, kcltel_at, kclrc_at, kclba_at, TELR
from k18b import vx, cl_depth, cl_bv, ex_ba, ex_bv
from k41h import Pp, NF, Mm, USp
from k41e import KMIDX_H, kmidx_out, IDXp, A1p, KBA, LA, ICs, QNM, MAJs, SQM, HDM, BAQ, BODYs, PMB, Is, As, Qq, NFM, MOFF
from k41f import RTGm, MOTH, CHG, NRm, NQ, MQ, A1z, HM, GM, KMRTGSH_H, KMRTGSH_C, R1, R2, R3, R4
import k44m
from karith import Arith

KLO = "( ( KLv ` _om ) ^m _om )"
conj_split = k44m.conj_split
grp = k44m.grp
SPM = "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
PN = "( %s +o %s )" % (Pp, NF)
KSB = MOFF("E")
CLA1 = CL(A1z, "(/)")
CLAE = CL(As, "(/)")
CLHm = "A. k e. %s %s" % (NF, CL(HM("k"), "( %s +o k )" % Pp))
CLGm = "A. k e. %s %s" % (Mm, CL(GM("k"), "( %s +o k )" % PN))
KMCLRTG_H = (KMRTGSH_H, ("E e. %s" % NF, CLA1, CLAE), (CLHm, CLGm))
KMCLRTG_C = CL(RTGm, "(/)")


def us_lwm(p, c):
    return c.st("a1i", [p.st("ax-mp", [p.st("kmexus", [], "%s e. %s" % (USp, KLO)), p.st("sseli", [p.st("kulvmap", [], "%s C_ ( LW ^m _om )" % KLO)], "( %s e. %s -> %s e. ( LW ^m _om ) )" % (USp, KLO, USp))],
                                 "%s e. ( LW ^m _om )" % USp)], "%s e. ( LW ^m _om )" % USp)


def cl_inslm(p, c, E, El, I, Il, clE):
    """( H -> CL(INSL(E, USp), I) ) from CL(E, I) at the block's levels"""
    e = c.st("syl3anc", [El, us_lwm(p, c), Il, p.st("kclinsl", [], "( ( %s e. KEx /\\ %s e. ( LW ^m _om ) /\\ %s e. _om ) -> %s = %s )" % (E, USp, I, CLv(INSL(E, USp), I), CLv(E, I)))],
             "%s = %s" % (CLv(INSL(E, USp), I), CLv(E, I)))
    return c.st("mpbird", [clE, c.st("eqeq1d", [e], "( %s <-> %s )" % (CL(INSL(E, USp), I), CL(E, I)))], CL(INSL(E, USp), I))


def vxm(p, t):
    from k41e import VLs as VLm
    if t == USp:
        return p.st("elexi", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. _V" % USp)
    if t == VLm:
        return p.st("ifex", [p.st("opex", [], "<. (/) , (/) >. e. _V"), p.st("opex", [], "<. 4o , (/) >. e. _V")], "%s e. _V" % VLm)
    return vx(p, t)


def cl_com(p, c, C_, K, Kl):
    """( H -> CL(<. 2o , <. C , USp >. >., K) ) at the block's levels"""
    return c.st("syl", [Kl, p.st("kclcv", [vx(p, C_), vxm(p, USp)], "( %s e. _om -> %s = 1o )" % (K, CLv("<. 2o , <. %s , %s >. >." % (C_, USp), K)))], CL("<. 2o , <. %s , %s >. >." % (C_, USp), K))


def ex_com(p, c, C_, Cl):
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    return c.st("syl2anc", [Cl, us, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> <. 2o , <. %s , %s >. >. e. KEx )" % (C_, USp, KLO, C_, USp))], "<. 2o , <. %s , %s >. >. e. KEx" % (C_, USp))


def gen_kmclrtg():
    p = P("kmclrtg", "The recursor type of former ` E ` of a mutual block with motive types ` ( H ` k ) ` and minor premises ` ( G ` k ) ` is closed when the parameters' "
          "telescope and the former's type are closed, each motive type ` k ` is closed below ` P + k ` and each minor premise ` k ` below ` ( P + n ) + k ` .")
    c = Ctx(p, KMCLRTG_H)
    g = c.get
    sP, sQ, sM, sN, sI, sKS = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("%s e. _om" % NF), g("%s e. _om" % Is), g("%s e. _om" % KSB)
    eN, aK, a1K, kpA1 = g("E e. %s" % NF), g("%s e. KEx" % As), g("%s e. KEx" % A1z), g(KPS(A1z, Pp))
    clA1, clAE, clH, clG = g(CLA1), g(CLAE), g(CLHm), g(CLGm)
    kr = kasm.apply(p, c, "kmrtgsh", KMRTGSH_H, KMRTGSH_C, {})
    r1, r2 = c.st("simp1d", [kr], R1), c.st("simp2d", [kr], R2)
    r34 = c.st("simp3d", [kr], "( %s /\\ %s )" % (R3, R4))
    r3, r4 = c.st("simpld", [r34], R3), c.st("simprd", [r34], R4)
    RT, MOT, CH = RTGm, MOTH, CHG
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RT), c.st("simprd", [r1], KPS(RT, NRm))
    R2p = conj_split(R2)
    assert R2p == ["A. k e. %s %s = %s" % (Pp, DM(RT, "k"), DM(A1z, "k")), "%s = %s" % (BD(RT, Pp), MOT)], [x[:80] for x in R2p]
    dmR, bdR = c.st("simpld", [r2], R2p[0]), c.st("simprd", [r2], R2p[1])
    R3p = conj_split(R3)
    assert R3p[:2] == ["%s e. KEx" % MOT, KPS(MOT, NQ)] and conj_split(R3p[2]) == ["A. k e. %s %s = %s" % (NF, DM(MOT, "k"), HM("k")), "%s = %s" % (BD(MOT, NF), CH)], [x[:80] for x in R3p]
    mK, kpM = c.st("simp1d", [r3], R3p[0]), c.st("simp2d", [r3], R3p[1])
    r33 = c.st("simp3d", [r3], R3p[2])
    dmM, bdM = c.st("simpld", [r33], "A. k e. %s %s = %s" % (NF, DM(MOT, "k"), HM("k"))), c.st("simprd", [r33], "%s = %s" % (BD(MOT, NF), CH))
    R4p = conj_split(R4)
    assert R4p[:2] == ["%s e. KEx" % CH, KPS(CH, MQ)] and conj_split(R4p[2]) == ["A. k e. %s %s = %s" % (Mm, DM(CH, "k"), GM("k")), "%s = %s" % (BD(CH, Mm), IDXp)], [x[:80] for x in R4p]
    chK, kpCH = c.st("simp1d", [r4], R4p[0]), c.st("simp2d", [r4], R4p[1])
    r43 = c.st("simp3d", [r4], R4p[2])
    dmC, bdC = c.st("simpld", [r43], "A. k e. %s %s = %s" % (Mm, DM(CH, "k"), GM("k"))), c.st("simprd", [r43], "%s = %s" % (BD(CH, Mm), IDXp))
    O1, O2, O3, O4, O5 = kmidx_out()
    ko = kasm.apply(p, c, "kmidx", KMIDX_H, "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5), {})
    o123 = c.st("simpld", [ko], "( %s /\\ %s /\\ %s )" % (O1, O2, O3))
    o45 = c.st("simprd", [ko], "( %s /\\ %s )" % (O4, O5))
    o2, o3, o4 = c.st("simp2d", [o123], O2), c.st("simp3d", [o123], O3), c.st("simpld", [o45], O4)
    o1 = c.st("simp1d", [o123], O1)
    a1pK = c.st("simp1d", [o1], "%s e. KEx" % A1p)
    kbaK, kpKBA, kpA1pP = c.st("simp1d", [o2], "%s e. KEx" % KBA), c.st("simp2d", [o2], KPS(KBA, Qq)), c.st("simp3d", [o2], KPS(A1p, Pp))
    laK, kpLA = c.st("simp1d", [o3], "%s e. KEx" % LA), c.st("simp2d", [o3], KPS(LA, Qq))
    idK, kpID = c.st("simp1d", [o4], "%s e. KEx" % IDXp), c.st("simp2d", [o4], KPS(IDXp, Qq))
    bdID = c.st("simprd", [c.st("simp3d", [o4], conj_split(O4)[2])], "%s = %s" % (BD(IDXp, Qq), PMB))
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM, NF: sN, KSB: sKS})
    z0 = A.mem("(/)")
    # the parameters
    tv1 = c.st("mpbid", [clA1, kcltel_at(p, c, A1z, a1K, Pp, sP, kpA1, "(/)", z0)], TELR(A1z, "(/)", Pp))
    D0 = lambda E_, o: CL(DM(E_, o), "( (/) +o %s )" % o)
    dA1 = c.st("simpld", [tv1], "A. o e. %s %s" % (Pp, D0(A1z, "o")))
    # former E's own parameters: KBA closed below P
    clA1p = cl_inslm(p, c, As, aK, "(/)", z0, clAE)
    assert A1p == INSL(As, USp) and KBA == BD(A1p, Pp)
    tvE = c.st("mpbid", [clA1p, kcltel_at(p, c, A1p, a1pK, Pp, sP, kpA1pP, "(/)", z0)], TELR(A1p, "(/)", Pp))
    zP = A.eq("( (/) +o %s )" % Pp, Pp)
    cKB = cl_depth(p, c, KBA, "( (/) +o %s )" % Pp, Pp, zP, c.st("simprd", [tvE], CL(KBA, "( (/) +o %s )" % Pp)))
    # the index telescope of E , closed below P + n + M
    I2 = SPM
    kI2 = A.mem(I2)
    pmbK = c.st("eqeltrd", [c.st("eqcomd", [bdID], "%s = %s" % (PMB, BD(IDXp, Qq))), bdex_at(p, c, IDXp, idK, Qq, sQ, kpID)], "%s e. KEx" % PMB)
    assert IDXp == RC(LA, Qq, PMB) and LA == "( ( KLift ` %s ) ` <. %s , (/) >. )" % (KBA, NFM)
    rci = kclrc_at(p, c, LA, laK, Qq, sQ, kpLA, PMB, pmbK, I2, kI2)
    SMP = "( %s +o %s )" % (NFM, Pp)
    cla0 = c.st("syl3anc", [c.st("jca", [kbaK, A.mem(NFM)], "( %s e. KEx /\\ %s e. _om )" % (KBA, NFM)), c.st("jca", [z0, sP], "( (/) e. _om /\\ %s e. _om )" % Pp), cKB,
                            p.st("kcllift", [], "( ( ( %s e. KEx /\\ %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (KBA, NFM, Pp, CL(KBA, Pp), CL(LA, SMP)))], CL(LA, SMP))
    claI = cl_depth(p, c, LA, SMP, I2, A.eq(SMP, I2), cla0)
    dLA = c.st("simpld", [c.st("mpbid", [claI, kcltel_at(p, c, LA, laK, Qq, sQ, kpLA, I2, kI2)], TELR(LA, I2, Qq))], "A. o e. %s %s" % (Qq, CL(DM(LA, "o"), "( %s +o o )" % I2)))
    K2 = "( %s +o %s )" % (I2, Qq)
    kK2 = A.mem(K2)
    icK = ex_com(p, c, Is, sI)
    B3 = BA(ICs, Pp, QNM)
    j1 = kclba_at(p, c, ICs, icK, Pp, sP, QNM, A.mem(QNM), K2, kK2, cl_com(p, c, Is, K2, kK2), A.le("( %s +o %s )" % (QNM, Pp), K2))
    assert MAJs == BA(B3, Qq, "(/)")
    j2 = kclba_at(p, c, B3, ex_ba(p, c, ICs, icK, Pp, sP, QNM, A.mem(QNM)), Qq, sQ, "(/)", z0, K2, kK2, j1, A.le("( (/) +o %s )" % Qq, K2))
    SK2 = "suc %s" % K2
    kS2 = A.mem(SK2)
    HQ = "<. (/) , %s >." % HDM
    assert BAQ == BA(HQ, Qq, "1o") and HDM == "( %s +o %s )" % (SQM, KSB)
    # the motive offset of E is below n
    KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = E )" % (KSB, NF, NF, KSB)
    ksn = c.st("simpld", [c.st("syl2anc", [sN, eN, p.st("ksbreg", [], "( ( %s e. _om /\\ E e. %s ) -> %s )" % (NF, NF, KR))], KR)], "%s e. %s" % (KSB, NF))
    sqm = A.mem(SQM)
    ho = c.st("mpbid", [ksn, c.st("syl3anc", [sKS, sN, sqm, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (KSB, NF, SQM, KSB, NF, SQM, KSB, SQM, NF))],
                                     "( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) )" % (KSB, NF, SQM, KSB, SQM, NF))], "%s e. ( %s +o %s )" % (HDM, SQM, NF))
    hin = c.st("sseldd", [A.le("( %s +o %s )" % (SQM, NF), SK2), ho], "%s e. %s" % (HDM, SK2))
    j3 = kclba_at(p, c, HQ, ex_bv(p, c, HDM, A.mem(HDM)), Qq, sQ, "1o", A.mem("1o"), SK2, kS2, cl_bv(p, c, HDM, SK2, hin, kS2), A.le("( 1o +o %s )" % Qq, SK2))
    c00 = cl_bv(p, c, "(/)", SK2, A.lt("(/)", SK2), kS2)
    assert BODYs == "<. 3o , <. %s , <. (/) , (/) >. >. >." % BAQ and PMB == "<. 5o , <. %s , %s >. >." % (MAJs, BODYs)
    cbod = c.st("mpbird", [c.st("jca", [j3, c00], "( %s /\\ %s )" % (CL(BAQ, SK2), CL("<. (/) , (/) >.", SK2))), node_split(p, c, "3o", BAQ, "<. (/) , (/) >.", SK2, kS2, vx(p, BAQ), vx(p, "<. (/) , (/) >."))], CL(BODYs, SK2))
    cpmb = c.st("mpbird", [c.st("jca", [j2, cbod], "( %s /\\ %s )" % (CL(MAJs, K2), CL(BODYs, SK2))), node_split(p, c, "5o", MAJs, BODYs, K2, kK2, vx(p, MAJs), vx(p, BODYs))], CL(PMB, K2))
    cidx = c.st("mpbird", [c.st("jca", [dLA, cpmb], "( A. o e. %s %s /\\ %s )" % (Qq, CL(DM(LA, "o"), "( %s +o o )" % I2), CL(PMB, K2))), rci], CL(IDXp, I2))
    # the chain of the minor premises , closed below P + n
    kPN = A.mem(PN)
    kpCHm = kps_le_n(p, c, CH, Mm, MQ, None, None, A.le(Mm, MQ), kpCH)
    tch = kcltel_at(p, c, CH, chK, Mm, sM, kpCHm, PN, kPN)
    av = "a"
    assert av not in tstr(c.t).split()

    def prove_g(c2):
        ch = [c.H, c2.H]
        aM = c2.get("%s e. %s" % (av, Mm))
        e = rsp_at(p, c2, "k", av, Mm, lambda k: "%s = %s" % (DM(CH, k), GM(k)), up(p, dmC, "A. k e. %s %s = %s" % (Mm, DM(CH, "k"), GM("k")), ch), aM)
        m = rsp_at(p, c2, "k", av, Mm, lambda k: CL(GM(k), "( %s +o %s )" % (PN, k)), up(p, clG, CLGm, ch), aM)
        return c2.st("mpbird", [m, cl_eq(p, c2, e, DM(CH, av), GM(av), "( %s +o %s )" % (PN, av))], CL(DM(CH, av), "( %s +o %s )" % (PN, av)))
    dch = ral_intro(p, c, "o", av, Mm, lambda o: CL(DM(CH, o), "( %s +o %s )" % (PN, o)), prove_g)
    PNM = "( %s +o %s )" % (PN, Mm)
    cbc0 = c.st("mpbird", [cidx, cl_eq(p, c, bdC, BD(CH, Mm), IDXp, I2)], CL(BD(CH, Mm), I2))
    cbc = cl_depth(p, c, BD(CH, Mm), I2, PNM, A.eq(I2, PNM), cbc0)
    cch = c.st("mpbird", [c.st("jca", [dch, cbc], TELR(CH, PN, Mm)), tch], CL(CH, PN))
    # the chain of the motive types , closed below P
    kpMN = kps_le_n(p, c, MOT, NF, NQ, None, None, A.le(NF, NQ), kpM)
    tmo = kcltel_at(p, c, MOT, mK, NF, sN, kpMN, Pp, sP)

    def prove_h(c2):
        ch = [c.H, c2.H]
        aN = c2.get("%s e. %s" % (av, NF))
        e = rsp_at(p, c2, "k", av, NF, lambda k: "%s = %s" % (DM(MOT, k), HM(k)), up(p, dmM, "A. k e. %s %s = %s" % (NF, DM(MOT, "k"), HM("k")), ch), aN)
        m = rsp_at(p, c2, "k", av, NF, lambda k: CL(HM(k), "( %s +o %s )" % (Pp, k)), up(p, clH, CLHm, ch), aN)
        return c2.st("mpbird", [m, cl_eq(p, c2, e, DM(MOT, av), HM(av), "( %s +o %s )" % (Pp, av))], CL(DM(MOT, av), "( %s +o %s )" % (Pp, av)))
    dmo = ral_intro(p, c, "o", av, NF, lambda o: CL(DM(MOT, o), "( %s +o %s )" % (Pp, o)), prove_h)
    cbm = c.st("mpbird", [cch, cl_eq(p, c, bdM, BD(MOT, NF), CH, PN)], CL(BD(MOT, NF), PN))
    cmo = c.st("mpbird", [c.st("jca", [dmo, cbm], TELR(MOT, Pp, NF)), tmo], CL(MOT, Pp))
    # the whole type
    kpRTP = kps_le_n(p, c, RT, Pp, NRm, None, None, A.le(Pp, NRm), kpRT)
    trt = kcltel_at(p, c, RT, rtK, Pp, sP, kpRTP, "(/)", z0)

    def prove_d(c2):
        ch = [c.H, c2.H]
        aP = c2.get("%s e. %s" % (av, Pp))
        e = rsp_at(p, c2, "k", av, Pp, lambda k: "%s = %s" % (DM(RT, k), DM(A1z, k)), up(p, dmR, R2p[0], ch), aP)
        d = rsp_at(p, c2, "o", av, Pp, lambda o: D0(A1z, o), up(p, dA1, "A. o e. %s %s" % (Pp, D0(A1z, "o")), ch), aP)
        return c2.st("mpbird", [d, cl_eq(p, c2, e, DM(RT, av), DM(A1z, av), "( (/) +o %s )" % av)], D0(RT, av))
    drt = ral_intro(p, c, "o", av, Pp, lambda o: D0(RT, o), prove_d)
    cbp = c.st("mpbird", [cmo, cl_eq(p, c, bdR, BD(RT, Pp), MOT, Pp)], CL(BD(RT, Pp), Pp))
    cbp0 = cl_depth(p, c, BD(RT, Pp), Pp, "( (/) +o %s )" % Pp, c.st("eqcomd", [zP], "%s = ( (/) +o %s )" % (Pp, Pp)), cbp)
    c.st("mpbird", [c.st("jca", [drt, cbp0], TELR(RT, "(/)", Pp)), trt], KMCLRTG_C)
    p.done()


# ------------------------------------------------------------------ kmclmt : the motive type of former E
from k41e import MTp, MAJ2s, SVL, VLs, QE, LM
from k16a import LIFT
PE = "( %s +o E )" % Pp
KMCLMT_H = (KMIDX_H, CLAE)
KMCLMT_C = "( %s e. KEx /\\ %s )" % (MTp, CL(MTp, PE))


def gen_kmclmt():
    p = P("kmclmt", "The motive type of former ` E ` of a mutual block in its recursor type is closed below the parameters and the motives before it when the former's type is closed.")
    c = Ctx(p, KMCLMT_H)
    g = c.get
    sP, sQ, sE, sI, aK, clAE = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("E e. _om"), g("%s e. _om" % Is), g("%s e. KEx" % As), g(CLAE)
    O1, O2, O3, O4, O5 = kmidx_out()
    ko = kasm.apply(p, c, "kmidx", KMIDX_H, "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5), {})
    o123 = c.st("simpld", [ko], "( %s /\\ %s /\\ %s )" % (O1, O2, O3))
    o1, o2 = c.st("simp1d", [o123], O1), c.st("simp2d", [o123], O2)
    o5 = c.st("simprd", [c.st("simprd", [ko], "( %s /\\ %s )" % (O4, O5))], O5)
    a1pK = c.st("simp1d", [o1], "%s e. KEx" % A1p)
    kbaK, kpKBA, kpA1pP = c.st("simp1d", [o2], "%s e. KEx" % KBA), c.st("simp2d", [o2], KPS(KBA, Qq)), c.st("simp3d", [o2], KPS(A1p, Pp))
    MB = "<. 5o , <. %s , %s >. >." % (MAJ2s, SVL)
    mtK, mbK = c.st("simp1d", [o5], "%s e. KEx" % MTp), c.st("simp3d", [o5], "%s e. KEx" % MB)
    A = Arith(p, c, {Pp: sP, Qq: sQ, "E": sE})
    z0 = A.mem("(/)")
    # former E's parameters : KBA closed below P
    clA1p = cl_inslm(p, c, As, aK, "(/)", z0, clAE)
    tvE = c.st("mpbid", [clA1p, kcltel_at(p, c, A1p, a1pK, Pp, sP, kpA1pP, "(/)", z0)], TELR(A1p, "(/)", Pp))
    zP = A.eq("( (/) +o %s )" % Pp, Pp)
    cKB = cl_depth(p, c, KBA, "( (/) +o %s )" % Pp, Pp, zP, c.st("simprd", [tvE], CL(KBA, "( (/) +o %s )" % Pp)))
    # the indices lifted over the E motives before E
    assert LM == LIFT(KBA, "E", "(/)") and MTp == RC(LM, Qq, MB)
    O3m = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LM, KPS(LM, Qq), Qq, DM(LM, "k"), LIFT(DM(KBA, "k"), "E", "( (/) +o k )"), BD(LM, Qq), LIFT(BD(KBA, Qq), "E", "( (/) +o %s )" % Qq))
    o3m = c.st("syl2anc", [c.st("3jca", [kbaK, sQ, kpKBA], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (KBA, Qq, KPS(KBA, Qq))), c.st("jca", [sE, z0], "( E e. _om /\\ (/) e. _om )"),
                           p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( E e. _om /\\ (/) e. _om ) ) -> %s )" % (KBA, Qq, KPS(KBA, Qq), O3m))], O3m)
    lmK, kpLM = c.st("simp1d", [o3m], "%s e. KEx" % LM), c.st("simp2d", [o3m], KPS(LM, Qq))
    EP = "( E +o %s )" % Pp
    clm0 = c.st("syl3anc", [c.st("jca", [kbaK, sE], "( %s e. KEx /\\ E e. _om )" % KBA), c.st("jca", [z0, sP], "( (/) e. _om /\\ %s e. _om )" % Pp), cKB,
                            p.st("kcllift", [], "( ( ( %s e. KEx /\\ E e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (KBA, Pp, CL(KBA, Pp), CL(LM, EP)))], CL(LM, EP))
    kPE = A.mem(PE)
    clm = cl_depth(p, c, LM, EP, PE, A.eq(EP, PE), clm0)
    dLM = c.st("simpld", [c.st("mpbid", [clm, kcltel_at(p, c, LM, lmK, Qq, sQ, kpLM, PE, kPE)], TELR(LM, PE, Qq))], "A. o e. %s %s" % (Qq, CL(DM(LM, "o"), "( %s +o o )" % PE)))
    # the body : <. 5o , <. MAJ2s , SVL >. >. closed below P + E + Q
    PQE = "( %s +o %s )" % (PE, Qq)
    kPQE = A.mem(PQE)
    icK = ex_com(p, c, Is, sI)
    B2 = BA(ICs, Pp, QE)
    i1 = kclba_at(p, c, ICs, icK, Pp, sP, QE, A.mem(QE), PQE, kPQE, cl_com(p, c, Is, PQE, kPQE), A.le("( %s +o %s )" % (QE, Pp), PQE))
    assert MAJ2s == BA(B2, Qq, "(/)")
    i2 = kclba_at(p, c, B2, ex_ba(p, c, ICs, icK, Pp, sP, QE, A.mem(QE)), Qq, sQ, "(/)", z0, PQE, kPQE, i1, A.le("( (/) +o %s )" % Qq, PQE))
    sv = c.st("syl", [A.mem("suc %s" % PQE), p.st("kclsv", [vxm(p, VLs)], "( suc %s e. _om -> %s = 1o )" % (PQE, CLv(SVL, "suc %s" % PQE)))], CL(SVL, "suc %s" % PQE))
    cmb = c.st("mpbird", [c.st("jca", [i2, sv], "( %s /\\ %s )" % (CL(MAJ2s, PQE), CL(SVL, "suc %s" % PQE))), node_split(p, c, "5o", MAJ2s, SVL, PQE, kPQE, vx(p, MAJ2s), vx(p, SVL))], CL(MB, PQE))
    rcm = kclrc_at(p, c, LM, lmK, Qq, sQ, kpLM, MB, mbK, PE, kPE)
    cmt = c.st("mpbird", [c.st("jca", [dLM, cmb], "( A. o e. %s %s /\\ %s )" % (Qq, CL(DM(LM, "o"), "( %s +o o )" % PE), CL(MB, PQE))), rcm], CL(MTp, PE))
    c.st("jca", [mtK, cmt], KMCLMT_C)
    p.done()


if __name__ == "__main__":
    gen_kmclrtg()
    gen_kmclmt()
    open("k45a.msrc", "w").write("\n".join(kh.L) + "\n")
