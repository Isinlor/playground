#!/usr/bin/env python3
"""Step 4a (k19, second part): the constants of the recursor type of a
declaration are among those of its type and constructor types, the type's
name and the constructors' names ( knmmn for a minor premise, knmrt ).
Writes k19b.msrc."""
import kh
from kh import P, D1, D3
from kind import Ctx, tstr
from k13b import KPS, trep, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC, SPA, RS, LIFT, INSL
from k16b import (HD_t, GC, GCo, MNk, Lj, CODs, RSs, CTs, HDs, Cp, Cs, Fs, Ks, Bs, USp, KLO, Pp, Qq, Mm, As, Is,
                  A1p, MTp, IDXp, CH, PIT, RTp, NR, KBA, LA, QM, MAJs, MAJ2s, BAQ, BODYs, PMB, SVL, VLs, ICs, kmn_at, kmn_out)
import k16b as B
from k16d import rt_facts, elnn_l, MQ_, kps_le_n
from k17c import kdminsl_at, bdex_at
from k18a import BA
from k18b import vx, us_lw, ex_co, ex_ba, ex_bv
from k19a import NM, NMv, PM, nm_eq, nm_split, knmtel_at, knmrc_at, knmba_at, knmrs_at, NTELR
from karith import Arith

NMH = ("M e. %s" % PM, (NM(As, "M"), "A. j' e. %s %s" % (Mm, NM(Cs("j'"), "M"))), ("%s e. M" % Is, "A. j' e. %s %s e. M" % (Mm, Ks("j'"))))
KNMRT_H = (HD_t, NMH)
KNMMN_H = (HD_t, ("J e. %s" % Mm, ("M e. %s" % PM, NM(Cs("J"), "M"), "%s e. M" % Ks("J"))))


def nm_insl(p, c, E, El, M, Ml, nE):
    e = c.st("syl2anc", [c.st("jca", [us_lw(p, c), Ml], "( %s e. ( LW ^m _om ) /\\ %s e. %s )" % (USp, M, PM)), El,
                         p.st("knminsl", [], "( ( ( %s e. ( LW ^m _om ) /\\ %s e. %s ) /\\ %s e. KEx ) -> %s = %s )" % (USp, M, PM, E, NMv(INSL(E, USp), M), NMv(E, M)))],
             "%s = %s" % (NMv(INSL(E, USp), M), NMv(E, M)))
    return c.st("mpbird", [nE, c.st("eqeq1d", [e], "( %s <-> %s )" % (NM(INSL(E, USp), M), NM(E, M)))], NM(INSL(E, USp), M))


def nm_lift(p, c, A_, Al, N_, Nl, K_, Kl, M, Ml, nA):
    L_ = LIFT(A_, N_, K_)
    e = c.st("syl2anc", [c.st("jca", [Al, Nl], "( %s e. KEx /\\ %s e. _om )" % (A_, N_)), c.st("jca", [Ml, Kl], "( %s e. %s /\\ %s e. _om )" % (M, PM, K_)),
                         p.st("knmlift", [], "( ( ( %s e. KEx /\\ %s e. _om ) /\\ ( %s e. %s /\\ %s e. _om ) ) -> %s = %s )" % (A_, N_, M, PM, K_, NMv(L_, M), NMv(A_, M)))], "%s = %s" % (NMv(L_, M), NMv(A_, M)))
    return c.st("mpbird", [nA, c.st("eqeq1d", [e], "( %s <-> %s )" % (NM(L_, M), NM(A_, M)))], NM(L_, M))


def nm_bv(p, c, A_, M, Ml):
    return c.st("syl", [Ml, p.st("knmbv", [vx(p, A_)], "( %s e. %s -> %s = 1o )" % (M, PM, NMv("<. (/) , %s >." % A_, M)))], NM("<. (/) , %s >." % A_, M))


def nm_co(p, c, C_, U_, M, Ml, inl, cv=None):
    """( H -> NM(<. 2o , <. C , U >. >., M) ) from ( H -> C e. M ); cv: closed label of C e. _V"""
    X = "<. 2o , <. %s , %s >. >." % (C_, U_)
    IF = "if ( %s e. %s , 1o , (/) )" % (C_, M)
    a = c.st("syl", [Ml, p.st("knmcv", [cv or vx(p, C_), vx(p, U_)], "( %s e. %s -> %s = %s )" % (M, PM, NMv(X, M), IF))], "%s = %s" % (NMv(X, M), IF))
    b = c.st("syl", [inl, p.st("iftrue", [], "( %s e. %s -> %s = 1o )" % (C_, M, IF))], "%s = 1o" % IF)
    return c.st("eqtrd", [a, b], NM(X, M))


def gen_knmmn():
    p = P("knmmn", "The constants of the minor premise of constructor ` J ` in the recursor type are among those of the constructor's type and its name.")
    J = "J"
    c = Ctx(p, KNMMN_H)
    g = c.get
    sP, sQ, sM, gc, jM, sMM, nC, kM = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g(GC), g("J e. %s" % Mm), g("M e. %s" % PM), g(NM(Cs(J), "M")), g("%s e. M" % Ks(J))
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
    O2 = "( %s = %s /\\ A. o e. %s %s )" % (BL, B.LB(J), Qq, IT2("o"))
    assert kmn_out(J).startswith("( %s /\\ %s /\\ " % (O1, O2))
    o1 = c.st("simp1d", [km], O1)
    ljK, kpL = c.st("simp1d", [o1], "%s e. KEx" % L_), c.st("simp2d", [o1], KPS(L_, F_))
    codK = c.st("simprd", [c.st("simp3d", [o1], "( %s e. KEx /\\ %s e. KEx )" % (MNk(J), CODs(J)))], "%s e. KEx" % CODs(J))
    sp0 = c.st("simprd", [c.st("simp2d", [km], O2)], "A. o e. %s %s" % (Qq, IT2("o")))
    SPB = SPA(BL, Qq)
    TL = "A. o e. %s ( %s KAg o ) = %s" % (Qq, BL, LIFT(INSL("( %s KAg o )" % Bs(J), USp), "suc %s" % J, F_))
    spa = c.st("simpld", [c.st("sylib", [sp0, p.st("r19.26", [], "( A. o e. %s %s <-> ( %s /\\ %s ) )" % (Qq, IT2("o"), SPB, TL))], "( %s /\\ %s )" % (SPB, TL))], SPB)
    A = Arith(p, c, {Pp: sP, Qq: sQ, J: jo, F_: sF})
    z0 = A.mem("(/)")
    kpCP = kps_le_n(p, c, Cs(J), Pp, NJ, None, None, A.le(Pp, NJ), kpC)
    di = kdminsl_at(p, c, Cs(J), sC, Pp, sP, kpCP)
    nCp = nm_insl(p, c, Cs(J), sC, "M", sMM, nC)
    nbd = c.st("simprd", [c.st("mpbid", [nCp, knmtel_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"], "M", sMM)], NTELR(Cp(J), "M", Pp))], NM(BD(Cp(J), Pp), "M"))
    bcK = bdex_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"])
    nL = nm_lift(p, c, BD(Cp(J), Pp), bcK, "suc %s" % J, A.mem("suc %s" % J), "(/)", z0, "M", sMM, nbd)
    assert L_ == LIFT(BD(Cp(J), Pp), "suc %s" % J, "(/)") and MNk(J) == RC(L_, F_, CODs(J))
    rc = knmrc_at(p, c, L_, ljK, F_, sF, kpL, CODs(J), codK, "M", sMM)
    tv = c.st("mpbid", [nL, knmtel_at(p, c, L_, ljK, F_, sF, kpL, "M", sMM)], NTELR(L_, "M", F_))
    dms = c.st("simpld", [tv], "A. o e. %s %s" % (F_, NM(DM(L_, "o"), "M")))
    nB = c.st("simprd", [tv], NM(BL, "M"))
    bLK = bdex_at(p, c, L_, ljK, F_, sF, kpL)
    FJ = "( %s +o %s )" % (F_, J)
    crs = knmrs_at(p, c, BL, bLK, Qq, sQ, spa, HDs(J), ex_bv(p, c, FJ, A.mem(FJ)), "M", sMM, nB, nm_bv(p, c, FJ, "M", sMM))
    KC = "<. 2o , <. %s , %s >. >." % (Ks(J), USp)
    kcK = ex_co(p, c, Ks(J), sK)
    S1 = "suc %s" % FJ
    in1 = knmba_at(p, c, KC, kcK, Pp, sP, S1, A.mem(S1), "M", sMM, nm_co(p, c, Ks(J), USp, "M", sMM, kM))
    B1 = BA(KC, Pp, S1)
    in2 = knmba_at(p, c, B1, ex_ba(p, c, KC, kcK, Pp, sP, S1, A.mem(S1)), F_, sF, "(/)", z0, "M", sMM, in1)
    ccod = c.st("mpbird", [c.st("jca", [crs, in2], "( %s /\\ %s )" % (NM(RSs(J), "M"), NM(CTs(J), "M"))), nm_split(p, c, "3o", RSs(J), CTs(J), "M", sMM, vx(p, RSs(J)), vx(p, CTs(J)))], NM(CODs(J), "M"))
    c.st("mpbird", [c.st("jca", [dms, ccod], "( A. o e. %s %s /\\ %s )" % (F_, NM(DM(L_, "o"), "M"), NM(CODs(J), "M"))), rc], NM(MNk(J), "M"))
    p.done()


def gen_knmrt():
    p = P("knmrt", "The constants of the recursor type are among those of the declaration's type and constructor types, the type's name and the constructors' names.")
    c = Ctx(p, KNMRT_H)
    g = c.get
    f = rt_facts(p, c)
    sD, sA, sP, sQ, sM, sI = g("D e. _V"), g("%s e. KEx" % As), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("%s e. _om" % Is)
    sMM, nA, nCs, iM, kMs = g("M e. %s" % PM), g(NM(As, "M")), g(NMH[1][1]), g("%s e. M" % Is), g(NMH[2][1])
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM})
    z0 = A.mem("(/)")
    nA1 = nm_insl(p, c, As, sA, "M", sMM, nA)
    tv1 = c.st("mpbid", [nA1, knmtel_at(p, c, A1p, f["a1K"], Pp, sP, f["kpA1P"], "M", sMM)], NTELR(A1p, "M", Pp))
    dA1, nKB = c.st("simpld", [tv1], "A. o e. %s %s" % (Pp, NM(DM(A1p, "o"), "M"))), c.st("simprd", [tv1], NM(KBA, "M"))
    # the motive type
    MB = "<. 5o , <. %s , %s >. >." % (MAJ2s, SVL)
    rcm = knmrc_at(p, c, KBA, f["kbaK"], Qq, sQ, f["kpKBA"], MB, f["pi2K"], "M", sMM)
    dKB = c.st("simpld", [c.st("mpbid", [nKB, knmtel_at(p, c, KBA, f["kbaK"], Qq, sQ, f["kpKBA"], "M", sMM)], NTELR(KBA, "M", Qq))], "A. o e. %s %s" % (Qq, NM(DM(KBA, "o"), "M")))
    icK = ex_co(p, c, Is, sI)
    nIC = nm_co(p, c, Is, USp, "M", sMM, iM)
    B2 = BA(ICs, Pp, Qq)
    i1 = knmba_at(p, c, ICs, icK, Pp, sP, Qq, sQ, "M", sMM, nIC)
    i2 = knmba_at(p, c, B2, ex_ba(p, c, ICs, icK, Pp, sP, Qq, sQ), Qq, sQ, "(/)", z0, "M", sMM, i1)
    sv = c.st("syl", [sMM, p.st("knmsv", [vx(p, VLs)], "( M e. %s -> %s = 1o )" % (PM, NMv(SVL, "M")))], NM(SVL, "M"))
    cmb = c.st("mpbird", [c.st("jca", [i2, sv], "( %s /\\ %s )" % (NM(MAJ2s, "M"), NM(SVL, "M"))), nm_split(p, c, "5o", MAJ2s, SVL, "M", sMM, vx(p, MAJ2s), vx(p, SVL))], NM(MB, "M"))
    cmt = c.st("mpbird", [c.st("jca", [dKB, cmb], "( A. o e. %s %s /\\ %s )" % (Qq, NM(DM(KBA, "o"), "M"), NM(MB, "M"))), rcm], NM(MTp, "M"))
    # the minor premises
    kpCHM = kps_le_n(p, c, CH, Mm, MQ_, None, None, A.le(Mm, MQ_), f["kpCH"])
    tch = knmtel_at(p, c, CH, f["chK"], Mm, sM, kpCHM, "M", sMM)

    def prove_mn(c2):
        ch = [c.H, c2.H]
        aM = c2.get("a e. %s" % Mm)
        e = rsp_at(p, c2, "k", "a", Mm, lambda k: "%s = %s" % (DM(CH, k), MNk(k)), up(p, f["dmC"], "A. k e. %s %s = %s" % (Mm, DM(CH, "k"), MNk("k")), ch), aM)
        na = rsp_at(p, c2, "j'", "a", Mm, lambda j: NM(Cs(j), "M"), c2.get(NMH[1][1]), aM)
        ka = rsp_at(p, c2, "j'", "a", Mm, lambda j: "%s e. M" % Ks(j), c2.get(NMH[2][1]), aM)
        HYa = trep(tstr(KNMMN_H), "J", "a")
        hy = c2.st("jca", [c2.get(tstr(HD_t)), c2.st("jca", [aM, c2.st("3jca", [c2.get("M e. %s" % PM), na, ka], "( M e. %s /\\ %s /\\ %s e. M )" % (PM, NM(Cs("a"), "M"), Ks("a")))],
                                                         "( a e. %s /\\ ( M e. %s /\\ %s /\\ %s e. M ) )" % (Mm, PM, NM(Cs("a"), "M"), Ks("a")))], HYa)
        m = c2.st("syl", [hy, p.st("knmmn", [], "( %s -> %s )" % (HYa, NM(MNk("a"), "M")))], NM(MNk("a"), "M"))
        return c2.st("mpbird", [m, nm_eq(p, c2, e, DM(CH, "a"), MNk("a"), "M")], NM(DM(CH, "a"), "M"))
    dch = ral_intro(p, c, "o", "a", Mm, lambda o: NM(DM(CH, o), "M"), prove_mn)
    # the index telescope
    pmbK = c.st("eqeltrd", [c.st("eqcomd", [f["bdID"]], "%s = %s" % (PMB, BD(IDXp, Qq))), bdex_at(p, c, IDXp, f["idK"], Qq, sQ, f["kpID"])], "%s e. KEx" % PMB)
    rci = knmrc_at(p, c, LA, f["laK"], Qq, sQ, f["kpLA"], PMB, pmbK, "M", sMM)
    nLA = nm_lift(p, c, KBA, f["kbaK"], "suc %s" % Mm, A.mem("suc %s" % Mm), "(/)", z0, "M", sMM, nKB)
    dLA = c.st("simpld", [c.st("mpbid", [nLA, knmtel_at(p, c, LA, f["laK"], Qq, sQ, f["kpLA"], "M", sMM)], NTELR(LA, "M", Qq))], "A. o e. %s %s" % (Qq, NM(DM(LA, "o"), "M")))
    B3 = BA(ICs, Pp, QM)
    j1 = knmba_at(p, c, ICs, icK, Pp, sP, QM, A.mem(QM), "M", sMM, nIC)
    j2 = knmba_at(p, c, B3, ex_ba(p, c, ICs, icK, Pp, sP, QM, A.mem(QM)), Qq, sQ, "(/)", z0, "M", sMM, j1)
    HQ = "<. (/) , %s >." % QM
    j3 = knmba_at(p, c, HQ, ex_bv(p, c, QM, A.mem(QM)), Qq, sQ, "1o", A.mem("1o"), "M", sMM, nm_bv(p, c, QM, "M", sMM))
    c00 = nm_bv(p, c, "(/)", "M", sMM)
    cbod = c.st("mpbird", [c.st("jca", [j3, c00], "( %s /\\ %s )" % (NM(BAQ, "M"), NM("<. (/) , (/) >.", "M"))), nm_split(p, c, "3o", BAQ, "<. (/) , (/) >.", "M", sMM, vx(p, BAQ), vx(p, "<. (/) , (/) >."))], NM(BODYs, "M"))
    cpmb = c.st("mpbird", [c.st("jca", [j2, cbod], "( %s /\\ %s )" % (NM(MAJs, "M"), NM(BODYs, "M"))), nm_split(p, c, "5o", MAJs, BODYs, "M", sMM, vx(p, MAJs), vx(p, BODYs))], NM(PMB, "M"))
    cidx = c.st("mpbird", [c.st("jca", [dLA, cpmb], "( A. o e. %s %s /\\ %s )" % (Qq, NM(DM(LA, "o"), "M"), NM(PMB, "M"))), rci], NM(IDXp, "M"))
    cbdc = c.st("mpbird", [cidx, nm_eq(p, c, f["bdC"], BD(CH, Mm), IDXp, "M")], NM(BD(CH, Mm), "M"))
    cch = c.st("mpbird", [c.st("jca", [dch, cbdc], NTELR(CH, "M", Mm)), tch], NM(CH, "M"))
    cpit = c.st("mpbird", [c.st("jca", [cmt, cch], "( %s /\\ %s )" % (NM(MTp, "M"), NM(CH, "M"))), nm_split(p, c, "5o", MTp, CH, "M", sMM, vx(p, MTp), vx(p, CH))], NM(PIT, "M"))
    kpRTP = kps_le_n(p, c, RTp, Pp, NR, None, None, A.le(Pp, NR), f["kpRT"])
    trt = knmtel_at(p, c, RTp, f["rtK"], Pp, sP, kpRTP, "M", sMM)

    def prove_d(c2):
        ch = [c.H, c2.H]
        aP = c2.get("a e. %s" % Pp)
        e = rsp_at(p, c2, "k", "a", Pp, lambda k: "%s = %s" % (DM(RTp, k), DM(A1p, k)), up(p, f["dmR"], "A. k e. %s %s = %s" % (Pp, DM(RTp, "k"), DM(A1p, "k")), ch), aP)
        d = rsp_at(p, c2, "o", "a", Pp, lambda o: NM(DM(A1p, o), "M"), up(p, dA1, "A. o e. %s %s" % (Pp, NM(DM(A1p, "o"), "M")), ch), aP)
        return c2.st("mpbird", [d, nm_eq(p, c2, e, DM(RTp, "a"), DM(A1p, "a"), "M")], NM(DM(RTp, "a"), "M"))
    drt = ral_intro(p, c, "o", "a", Pp, lambda o: NM(DM(RTp, o), "M"), prove_d)
    cbp = c.st("mpbird", [cpit, nm_eq(p, c, f["bdR"], BD(RTp, Pp), PIT, "M")], NM(BD(RTp, Pp), "M"))
    crt = c.st("mpbird", [c.st("jca", [drt, cbp], NTELR(RTp, "M", Pp)), trt], NM(RTp, "M"))
    kr = c.st("syl", [sD, p.st("krtp", [], "( D e. _V -> ( KRt ` D ) = %s )" % RTp)], "( KRt ` D ) = %s" % RTp)
    c.st("mpbird", [crt, nm_eq(p, c, kr, "( KRt ` D )", RTp, "M")], NM("( KRt ` D )", "M"))
    p.done()


if __name__ == "__main__":
    gen_knmmn()
    gen_knmrt()
    open("k19b.msrc", "w").write("\n".join(kh.L) + "\n")
