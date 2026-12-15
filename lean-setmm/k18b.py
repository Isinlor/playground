#!/usr/bin/env python3
"""Step 4a (k18, second part): the recursor type of a declaration whose
types are closed is closed ( kclrt ), through its minor premises ( kclmn ),
its motive type and its index telescope.  Writes k18b.msrc."""
import kh
from kh import P, D1, D3
from kind import Ctx, tstr, CL
from k13b import KPS, trep, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC, SPA, RS, LIFT, INSL
from k16b import US1
from k16b import (HD_t, GC, GCo, MNk, Lj, CODs, RSs, CTs, HDs, Cp, Cs, Fs, Ks, Bs, USp, KLO, Pp, Qq, Mm, As, Is,
                  A1p, MTp, IDXp, CH, PIT, RTp, NR, KBA, LA, QM, MAJs, MAJ2s, BAQ, BODYs, PMB, SVL, VLs, ICs, kmn_at, kmn_out)
from k16d import rt_facts, elnn_l, MQ_
from k16a import exl
from k17c import kdminsl_at, bdex_at
from k16d import kps_le_n
from k18a import BA, CLv, cl_eq, node_split, kcltel_at, kclrc_at, kclba_at, kclrs_at, TELR
from karith import Arith, _parse

CLH = (CL(As, "(/)"), "A. j' e. %s %s" % (Mm, CL(Cs("j'"), "(/)")))
KCLRT_H = (HD_t, CLH)
KCLMN_H = (HD_t, ("J e. %s" % Mm, CL(Cs("J"), "(/)")))
KCLMN = lambda J: CL(MNk(J), "( suc %s +o %s )" % (Pp, J))


def vx(p, t):
    """|- t e. _V"""
    if t == "(/)":
        return p.st("0ex", [], "(/) e. _V")
    if t == USp:
        return p.st("elexi", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. _V" % USp)
    if t == US1:
        from k17c import us1_klo
        return p.st("elexi", [us1_klo(p)], "%s e. _V" % US1)
    if t == VLs:
        return p.st("ifex", [p.st("opex", [], "<. (/) , (/) >. e. _V"), p.st("opex", [], "<. 4o , (/) >. e. _V")], "%s e. _V" % VLs)
    if t.startswith("<."):
        return p.st("opex", [], "%s e. _V" % t)
    k = _parse(t)
    if k[0] == "add":
        return p.st("ovex", [], "%s e. _V" % t)
    if k[0] == "suc":
        return p.st("sucex", [vx(p, k[1])], "%s e. _V" % t)
    return p.st("fvex", [], "%s e. _V" % t)


def us_lw(p, c):
    return c.st("a1i", [p.st("ax-mp", [p.st("kexus", [], "%s e. %s" % (USp, KLO)), p.st("sseli", [p.st("kulvmap", [], "%s C_ ( LW ^m _om )" % KLO)], "( %s e. %s -> %s e. ( LW ^m _om ) )" % (USp, KLO, USp))],
                                 "%s e. ( LW ^m _om )" % USp)], "%s e. ( LW ^m _om )" % USp)


def cl_insl(p, c, E, El, I, Il, clE):
    """( H -> CL(INSL(E, USp), I) ) from CL(E, I)"""
    e = c.st("syl3anc", [El, us_lw(p, c), Il, p.st("kclinsl", [], "( ( %s e. KEx /\\ %s e. ( LW ^m _om ) /\\ %s e. _om ) -> %s = %s )" % (E, USp, I, CLv(INSL(E, USp), I), CLv(E, I)))],
             "%s = %s" % (CLv(INSL(E, USp), I), CLv(E, I)))
    return c.st("mpbird", [clE, c.st("eqeq1d", [e], "( %s <-> %s )" % (CL(INSL(E, USp), I), CL(E, I)))], CL(INSL(E, USp), I))


def cl_depth(p, c, X, k1, k2, eqlab, lab):
    """from ( H -> CL(X, k1) ) and ( H -> k1 = k2 ) get ( H -> CL(X, k2) )"""
    e = c.st("fveq2d", [eqlab], "%s = %s" % (CLv(X, k1), CLv(X, k2)))
    return c.st("mpbid", [lab, c.st("eqeq1d", [e], "( %s <-> %s )" % (CL(X, k1), CL(X, k2)))], CL(X, k2))


def cl_bv(p, c, A_, K, inl, Kl):
    """( H -> CL(<. (/) , A >., K) ) from ( H -> A e. K )"""
    IF = "if ( %s e. %s , 1o , (/) )" % (A_, K)
    a = c.st("syl", [Kl, p.st("kclbv", [vx(p, A_)], "( %s e. _om -> %s = %s )" % (K, CLv("<. (/) , %s >." % A_, K), IF))], "%s = %s" % (CLv("<. (/) , %s >." % A_, K), IF))
    b = c.st("syl", [inl, p.st("iftrue", [], "( %s e. %s -> %s = 1o )" % (A_, K, IF))], "%s = 1o" % IF)
    return c.st("eqtrd", [a, b], CL("<. (/) , %s >." % A_, K))


def cl_co(p, c, C_, U_, K, Kl):
    """( H -> CL(<. 2o , <. C , U >. >., K) )"""
    return c.st("syl", [Kl, p.st("kclcv", [vx(p, C_), vx(p, U_)], "( %s e. _om -> %s = 1o )" % (K, CLv("<. 2o , <. %s , %s >. >." % (C_, U_), K)))], CL("<. 2o , <. %s , %s >. >." % (C_, U_), K))


def ex_co(p, c, C_, Cl):
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    return c.st("syl2anc", [Cl, us, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> <. 2o , <. %s , %s >. >. e. KEx )" % (C_, USp, KLO, C_, USp))], "<. 2o , <. %s , %s >. >. e. KEx" % (C_, USp))


def ex_ba(p, c, H_, Hl, C_, Cl, S_, Sl):
    return c.st("syl3anc", [Hl, Cl, Sl, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (H_, C_, S_, BA(H_, C_, S_)))], "%s e. KEx" % BA(H_, C_, S_))


def ex_bv(p, c, A_, Al):
    return c.st("syl", [Al, p.st("kexbv", [], "( %s e. _om -> <. (/) , %s >. e. KEx )" % (A_, A_))], "<. (/) , %s >. e. KEx" % A_)


# ------------------------------------------------------------------ kclmn
def gen_kclmn():
    p = P("kclmn", "The minor premise of constructor ` J ` in the recursor type is closed below ` P + 1 + J ` (the parameters, the motive and the earlier minor premises) when the constructor's type is closed.")
    J = "J"
    c = Ctx(p, KCLMN_H)
    g = c.get
    sP, sQ, sM, gc, jM, clC = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g(GC), g("J e. %s" % Mm), g(CL(Cs(J), "(/)"))
    gcj = rsp_at(p, c, "j'", J, Mm, GCo, gc, jM)
    jo = elnn_l(p, c, J, jM, Mm, sM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), Fs(J)))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % Fs(J))
    NJ = "( %s +o %s )" % (Pp, Fs(J))
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJ), SPA(Bs(J), Qq)))
    sK, kpC = c.st("simp1d", [g2], "%s e. _om" % Ks(J)), c.st("simp2d", [g2], KPS(Cs(J), NJ))
    km = kmn_at(p, c, J, jo, gcj)
    L_, F_ = Lj(J), Fs(J)
    BL = BD(L_, F_)
    IT2 = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (BL, o, BL, o, LIFT(INSL("( %s KAg %s )" % (Bs(J), o), USp), "suc %s" % J, F_))
    O1 = "( %s e. KEx /\\ %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (L_, KPS(L_, F_), MNk(J), CODs(J))
    o1 = c.st("simp1d", [km], O1)
    ljK, kpL = c.st("simp1d", [o1], "%s e. KEx" % L_), c.st("simp2d", [o1], KPS(L_, F_))
    codK = c.st("simprd", [c.st("simp3d", [o1], "( %s e. KEx /\\ %s e. KEx )" % (MNk(J), CODs(J)))], "%s e. KEx" % CODs(J))
    out = kmn_out(J)
    # the second conjunct of kmn_out: ( BD = LB /\ A. o e. Q IT2 )
    import k16b as B
    O2 = "( %s = %s /\\ A. o e. %s %s )" % (BL, B.LB(J), Qq, IT2("o"))
    assert out == "( %s /\\ %s /\\ %s )" % (O1, O2, "A. k e. %s %s = %s" % (F_, DM(L_, "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "suc %s" % J, "( (/) +o k )"))), "kmn_out"
    o2 = c.st("simp2d", [km], O2)
    sp0 = c.st("simprd", [o2], "A. o e. %s %s" % (Qq, IT2("o")))
    SPB = SPA(BL, Qq)
    TL = "A. o e. %s ( %s KAg o ) = %s" % (Qq, BL, LIFT(INSL("( %s KAg o )" % Bs(J), USp), "suc %s" % J, F_))
    spa = c.st("simpld", [c.st("sylib", [sp0, p.st("r19.26", [], "( A. o e. %s %s <-> ( %s /\\ %s ) )" % (Qq, IT2("o"), SPB, TL))], "( %s /\\ %s )" % (SPB, TL))], SPB)
    A = Arith(p, c, {Pp: sP, Qq: sQ, J: jo, F_: sF})
    z0 = A.mem("(/)")
    # the constructor's type after the parameters, lifted over the motive and the earlier minor premises
    kpCP = kps_le_n(p, c, Cs(J), Pp, NJ, None, None, A.le(Pp, NJ), kpC)
    di = kdminsl_at(p, c, Cs(J), sC, Pp, sP, kpCP)
    clCp = cl_insl(p, c, Cs(J), sC, "(/)", z0, clC)
    assert Cp(J) == INSL(Cs(J), USp)
    bcK = bdex_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"])
    clbd = c.st("syl3anc", [di["K"], c.st("jca", [sP, di["kps"]], "( %s e. _om /\\ %s )" % (Pp, KPS(Cp(J), Pp))), clCp,
                            p.st("kclbd", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ %s ) /\\ %s ) -> %s )" % (Cp(J), Pp, KPS(Cp(J), Pp), CL(Cp(J), "(/)"), CL(BD(Cp(J), Pp), Pp)))], CL(BD(Cp(J), Pp), Pp))
    assert L_ == LIFT(BD(Cp(J), Pp), "suc %s" % J, "(/)")
    SJP = "( suc %s +o %s )" % (J, Pp)
    cll = c.st("syl3anc", [c.st("jca", [bcK, A.mem("suc %s" % J)], "( %s e. KEx /\\ suc %s e. _om )" % (BD(Cp(J), Pp), J)), c.st("jca", [z0, sP], "( (/) e. _om /\\ %s e. _om )" % Pp), clbd,
                           p.st("kcllift", [], "( ( ( %s e. KEx /\\ suc %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (BD(Cp(J), Pp), J, Pp, CL(BD(Cp(J), Pp), Pp), CL(L_, SJP)))], CL(L_, SJP))
    I1 = "( suc %s +o %s )" % (Pp, J)
    clL = cl_depth(p, c, L_, SJP, I1, A.eq(SJP, I1), cll)
    iL = A.mem(I1)
    assert MNk(J) == RC(L_, F_, CODs(J))
    rc = kclrc_at(p, c, L_, ljK, F_, sF, kpL, CODs(J), codK, I1, iL)
    tv = c.st("mpbid", [clL, kcltel_at(p, c, L_, ljK, F_, sF, kpL, I1, iL)], TELR(L_, I1, F_))
    dms = c.st("simpld", [tv], "A. o e. %s %s" % (F_, CL(DM(L_, "o"), "( %s +o o )" % I1)))
    K = "( %s +o %s )" % (I1, F_)
    clB = c.st("simprd", [tv], CL(BL, K))
    kK = A.mem(K)
    # the codomain: the motive applied to the indices, applied to the constructor application
    bLK = bdex_at(p, c, L_, ljK, F_, sF, kpL)
    FJ = "( %s +o %s )" % (F_, J)
    assert HDs(J) == "<. (/) , %s >." % FJ and RSs(J) == RS(BL, Qq, HDs(J))
    crs = kclrs_at(p, c, BL, bLK, Qq, sQ, spa, HDs(J), ex_bv(p, c, FJ, A.mem(FJ)), K, kK, clB, cl_bv(p, c, FJ, K, A.lt(FJ, K), kK))
    KC = "<. 2o , <. %s , %s >. >." % (Ks(J), USp)
    kcK = ex_co(p, c, Ks(J), sK)
    S1 = "suc %s" % FJ
    in1 = kclba_at(p, c, KC, kcK, Pp, sP, S1, A.mem(S1), K, kK, cl_co(p, c, Ks(J), USp, K, kK), A.le("( %s +o %s )" % (S1, Pp), K))
    B1 = BA(KC, Pp, S1)
    in2 = kclba_at(p, c, B1, ex_ba(p, c, KC, kcK, Pp, sP, S1, A.mem(S1)), F_, sF, "(/)", z0, K, kK, in1, A.le("( (/) +o %s )" % F_, K))
    assert CTs(J) == BA(B1, F_, "(/)") and CODs(J) == "<. 3o , <. %s , %s >. >." % (RSs(J), CTs(J))
    ccod = c.st("mpbird", [c.st("jca", [crs, in2], "( %s /\\ %s )" % (CL(RSs(J), K), CL(CTs(J), K))), node_split(p, c, "3o", RSs(J), CTs(J), K, kK, vx(p, RSs(J)), vx(p, CTs(J)))], CL(CODs(J), K))
    c.st("mpbird", [c.st("jca", [dms, ccod], "( A. o e. %s %s /\\ %s )" % (F_, CL(DM(L_, "o"), "( %s +o o )" % I1), CL(CODs(J), K))), rc], KCLMN(J))
    p.done()


# ------------------------------------------------------------------ kclrt
def gen_kclrt():
    p = P("kclrt", "The type of the recursor of a declaration whose type and constructor types are closed is closed.")
    c = Ctx(p, KCLRT_H)
    g = c.get
    f = rt_facts(p, c)
    sD, sA, sP, sQ, sM, sI = g("D e. _V"), g("%s e. KEx" % As), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("%s e. _om" % Is)
    clA, clCs = g(CL(As, "(/)")), g(CLH[1])
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM})
    z0 = A.mem("(/)")
    # the parameters
    assert A1p == INSL(As, USp) and KBA == BD(A1p, Pp)
    clA1 = cl_insl(p, c, As, sA, "(/)", z0, clA)
    tv1 = c.st("mpbid", [clA1, kcltel_at(p, c, A1p, f["a1K"], Pp, sP, f["kpA1P"], "(/)", z0)], TELR(A1p, "(/)", Pp))
    D0 = lambda E, o: CL(DM(E, o), "( (/) +o %s )" % o)
    dA1 = c.st("simpld", [tv1], "A. o e. %s %s" % (Pp, D0(A1p, "o")))
    zP = A.eq("( (/) +o %s )" % Pp, Pp)
    cKB = cl_depth(p, c, KBA, "( (/) +o %s )" % Pp, Pp, zP, c.st("simprd", [tv1], CL(KBA, "( (/) +o %s )" % Pp)))
    # the motive type
    PQ = "( %s +o %s )" % (Pp, Qq)
    kPQ = A.mem(PQ)
    MB = "<. 5o , <. %s , %s >. >." % (MAJ2s, SVL)
    assert MTp == RC(KBA, Qq, MB)
    rcm = kclrc_at(p, c, KBA, f["kbaK"], Qq, sQ, f["kpKBA"], MB, f["pi2K"], Pp, sP)
    dKB = c.st("simpld", [c.st("mpbid", [cKB, kcltel_at(p, c, KBA, f["kbaK"], Qq, sQ, f["kpKBA"], Pp, sP)], TELR(KBA, Pp, Qq))], "A. o e. %s %s" % (Qq, CL(DM(KBA, "o"), "( %s +o o )" % Pp)))
    icK = ex_co(p, c, Is, sI)
    B2 = BA(ICs, Pp, Qq)
    i1 = kclba_at(p, c, ICs, icK, Pp, sP, Qq, sQ, PQ, kPQ, cl_co(p, c, Is, USp, PQ, kPQ), A.le("( %s +o %s )" % (Qq, Pp), PQ))
    assert MAJ2s == BA(B2, Qq, "(/)")
    i2 = kclba_at(p, c, B2, ex_ba(p, c, ICs, icK, Pp, sP, Qq, sQ), Qq, sQ, "(/)", z0, PQ, kPQ, i1, A.le("( (/) +o %s )" % Qq, PQ))
    sv = c.st("syl", [A.mem("suc %s" % PQ), p.st("kclsv", [vx(p, VLs)], "( suc %s e. _om -> %s = 1o )" % (PQ, CLv(SVL, "suc %s" % PQ)))], CL(SVL, "suc %s" % PQ))
    cmb = c.st("mpbird", [c.st("jca", [i2, sv], "( %s /\\ %s )" % (CL(MAJ2s, PQ), CL(SVL, "suc %s" % PQ))), node_split(p, c, "5o", MAJ2s, SVL, PQ, kPQ, vx(p, MAJ2s), vx(p, SVL))], CL(MB, PQ))
    cmt = c.st("mpbird", [c.st("jca", [dKB, cmb], "( A. o e. %s %s /\\ %s )" % (Qq, CL(DM(KBA, "o"), "( %s +o o )" % Pp), CL(MB, PQ))), rcm], CL(MTp, Pp))
    # the minor premises
    SP = "suc %s" % Pp
    sP1 = A.mem(SP)
    kpCHM = kps_le_n(p, c, CH, Mm, MQ_, None, None, A.le(Mm, MQ_), f["kpCH"])
    tch = kcltel_at(p, c, CH, f["chK"], Mm, sM, kpCHM, SP, sP1)

    def prove_mn(c2):
        ch = [c.H, c2.H]
        aM = c2.get("a e. %s" % Mm)
        e = rsp_at(p, c2, "k", "a", Mm, lambda k: "%s = %s" % (DM(CH, k), MNk(k)), up(p, f["dmC"], "A. k e. %s %s = %s" % (Mm, DM(CH, "k"), MNk("k")), ch), aM)
        cla = rsp_at(p, c2, "j'", "a", Mm, lambda j: CL(Cs(j), "(/)"), up(p, clCs, CLH[1], ch), aM)
        HYa = trep(tstr(KCLMN_H), "J", "a")
        hy = c2.st("jca", [up(p, g(tstr(HD_t)), tstr(HD_t), ch), c2.st("jca", [aM, cla], "( a e. %s /\\ %s )" % (Mm, CL(Cs("a"), "(/)")))], HYa)
        m = c2.st("syl", [hy, p.st("kclmn", [], "( %s -> %s )" % (HYa, KCLMN("a")))], KCLMN("a"))
        return c2.st("mpbird", [m, cl_eq(p, c2, e, DM(CH, "a"), MNk("a"), "( %s +o a )" % SP)], CL(DM(CH, "a"), "( %s +o a )" % SP))
    dch = ral_intro(p, c, "o", "a", Mm, lambda o: CL(DM(CH, o), "( %s +o %s )" % (SP, o)), prove_mn)
    # the index telescope
    I2 = "( %s +o %s )" % (SP, Mm)
    kI2 = A.mem(I2)
    pmbK = c.st("eqeltrd", [c.st("eqcomd", [f["bdID"]], "%s = %s" % (PMB, BD(IDXp, Qq))), bdex_at(p, c, IDXp, f["idK"], Qq, sQ, f["kpID"])], "%s e. KEx" % PMB)
    assert IDXp == RC(LA, Qq, PMB) and LA == LIFT(KBA, "suc %s" % Mm, "(/)")
    rci = kclrc_at(p, c, LA, f["laK"], Qq, sQ, f["kpLA"], PMB, pmbK, I2, kI2)
    SMP = "( suc %s +o %s )" % (Mm, Pp)
    cla0 = c.st("syl3anc", [c.st("jca", [f["kbaK"], A.mem("suc %s" % Mm)], "( %s e. KEx /\\ suc %s e. _om )" % (KBA, Mm)), c.st("jca", [z0, sP], "( (/) e. _om /\\ %s e. _om )" % Pp), cKB,
                            p.st("kcllift", [], "( ( ( %s e. KEx /\\ suc %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (KBA, Mm, Pp, CL(KBA, Pp), CL(LA, SMP)))], CL(LA, SMP))
    claI = cl_depth(p, c, LA, SMP, I2, A.eq(SMP, I2), cla0)
    dLA = c.st("simpld", [c.st("mpbid", [claI, kcltel_at(p, c, LA, f["laK"], Qq, sQ, f["kpLA"], I2, kI2)], TELR(LA, I2, Qq))], "A. o e. %s %s" % (Qq, CL(DM(LA, "o"), "( %s +o o )" % I2)))
    K2 = "( %s +o %s )" % (I2, Qq)
    kK2 = A.mem(K2)
    B3 = BA(ICs, Pp, QM)
    j1 = kclba_at(p, c, ICs, icK, Pp, sP, QM, A.mem(QM), K2, kK2, cl_co(p, c, Is, USp, K2, kK2), A.le("( %s +o %s )" % (QM, Pp), K2))
    assert MAJs == BA(B3, Qq, "(/)")
    j2 = kclba_at(p, c, B3, ex_ba(p, c, ICs, icK, Pp, sP, QM, A.mem(QM)), Qq, sQ, "(/)", z0, K2, kK2, j1, A.le("( (/) +o %s )" % Qq, K2))
    SK2 = "suc %s" % K2
    kS2 = A.mem(SK2)
    HQ = "<. (/) , %s >." % QM
    assert BAQ == BA(HQ, Qq, "1o")
    j3 = kclba_at(p, c, HQ, ex_bv(p, c, QM, A.mem(QM)), Qq, sQ, "1o", A.mem("1o"), SK2, kS2, cl_bv(p, c, QM, SK2, A.lt(QM, SK2), kS2), A.le("( 1o +o %s )" % Qq, SK2))
    c00 = cl_bv(p, c, "(/)", SK2, A.lt("(/)", SK2), kS2)
    assert BODYs == "<. 3o , <. %s , <. (/) , (/) >. >. >." % BAQ and PMB == "<. 5o , <. %s , %s >. >." % (MAJs, BODYs)
    cbod = c.st("mpbird", [c.st("jca", [j3, c00], "( %s /\\ %s )" % (CL(BAQ, SK2), CL("<. (/) , (/) >.", SK2))), node_split(p, c, "3o", BAQ, "<. (/) , (/) >.", SK2, kS2, vx(p, BAQ), vx(p, "<. (/) , (/) >."))], CL(BODYs, SK2))
    cpmb = c.st("mpbird", [c.st("jca", [j2, cbod], "( %s /\\ %s )" % (CL(MAJs, K2), CL(BODYs, SK2))), node_split(p, c, "5o", MAJs, BODYs, K2, kK2, vx(p, MAJs), vx(p, BODYs))], CL(PMB, K2))
    cidx = c.st("mpbird", [c.st("jca", [dLA, cpmb], "( A. o e. %s %s /\\ %s )" % (Qq, CL(DM(LA, "o"), "( %s +o o )" % I2), CL(PMB, K2))), rci], CL(IDXp, I2))
    cbdc = c.st("mpbird", [cidx, cl_eq(p, c, f["bdC"], BD(CH, Mm), IDXp, I2)], CL(BD(CH, Mm), I2))
    cch = c.st("mpbird", [c.st("jca", [dch, cbdc], TELR(CH, SP, Mm)), tch], CL(CH, SP))
    assert PIT == "<. 5o , <. %s , %s >. >." % (MTp, CH)
    cpit = c.st("mpbird", [c.st("jca", [cmt, cch], "( %s /\\ %s )" % (CL(MTp, Pp), CL(CH, SP))), node_split(p, c, "5o", MTp, CH, Pp, sP, vx(p, MTp), vx(p, CH))], CL(PIT, Pp))
    # the whole type
    kpRTP = kps_le_n(p, c, RTp, Pp, NR, None, None, A.le(Pp, NR), f["kpRT"])
    trt = kcltel_at(p, c, RTp, f["rtK"], Pp, sP, kpRTP, "(/)", z0)

    def prove_d(c2):
        ch = [c.H, c2.H]
        aP = c2.get("a e. %s" % Pp)
        e = rsp_at(p, c2, "k", "a", Pp, lambda k: "%s = %s" % (DM(RTp, k), DM(A1p, k)), up(p, f["dmR"], "A. k e. %s %s = %s" % (Pp, DM(RTp, "k"), DM(A1p, "k")), ch), aP)
        d = rsp_at(p, c2, "o", "a", Pp, lambda o: D0(A1p, o), up(p, dA1, "A. o e. %s %s" % (Pp, D0(A1p, "o")), ch), aP)
        return c2.st("mpbird", [d, cl_eq(p, c2, e, DM(RTp, "a"), DM(A1p, "a"), "( (/) +o a )")], D0(RTp, "a"))
    drt = ral_intro(p, c, "o", "a", Pp, lambda o: D0(RTp, o), prove_d)
    cbp = c.st("mpbird", [cpit, cl_eq(p, c, f["bdR"], BD(RTp, Pp), PIT, Pp)], CL(BD(RTp, Pp), Pp))
    cbp0 = cl_depth(p, c, BD(RTp, Pp), Pp, "( (/) +o %s )" % Pp, c.st("eqcomd", [zP], "%s = ( (/) +o %s )" % (Pp, Pp)), cbp)
    crt = c.st("mpbird", [c.st("jca", [drt, cbp0], TELR(RTp, "(/)", Pp)), trt], CL(RTp, "(/)"))
    kr = c.st("syl", [sD, p.st("krtp", [], "( D e. _V -> ( KRt ` D ) = %s )" % RTp)], "( KRt ` D ) = %s" % RTp)
    c.st("mpbird", [crt, cl_eq(p, c, kr, "( KRt ` D )", RTp, "(/)")], CL("( KRt ` D )", "(/)"))
    p.done()


if __name__ == "__main__":
    gen_kclmn()
    gen_kclrt()
    open("k18b.msrc", "w").write("\n".join(kh.L) + "\n")
