#!/usr/bin/env python3
"""Step 4c, M4 (k41, first part): the level list of a mutual block's
recursors ( kmexus ), the binders of a constructor's minor premise in
` KMrt ` (its telescope lifted over the motives and the earlier minor
premises, ` kmmn ` , from 4a's kmn), and induction over the coherent trees
( kmcoind , from k25a).  Writes k41a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up
from k13c import XT, CU, AW, ral_intro, rsp_at
from k16a import BD, DM, LIFT, INSL, RC, UL, pi_parts, SPA, RS, ARGSw, PARt, SHv, exl
from k15b import R0
from k41h import Pp, NF, Mm, CSs, Cs, Fs, Ks, Os, Qe, USp, Cp, Lj, LGs
from k40a import MLB as LB_, MBR as BR, MRX as RX, MCX as CX, MWT as WT, MCO as CO, MCObody as CObody, MCLO as CLO
from k24a import ROOT
from k40e import co_val

US1 = "( i' e. _om |-> <. 4o , i' >. )"
US2 = "( i' e. _om |-> <. 4o , suc i' >. )"
assert USp == "if ( %s = (/) , %s , %s )" % (LGs, US1, US2)
KLO = "( ( KLv ` _om ) ^m _om )"
Qq = Qe(Os("J"))
Bs = lambda j: BD(Cs(j), "( %s +o %s )" % (Pp, Fs(j)))
LB = lambda j: LIFT(INSL(Bs(j), USp), "( %s +o %s )" % (NF, j), Fs(j))


def gen_kmexus():
    p = P("kmexus", "The level list of the recursor's use of the declaration is a list of levels.")
    omp = p.st("pwidg", [], "( _om e. _V -> _om e. ~P _om )")
    omp2 = p.st("ax-mp", [p.st("omex", [], "_om e. _V"), omp], "_om e. ~P _om")

    def fl(F, sucq):
        arg = "suc i'" if sucq else "i'"
        c = Ctx(p, "i' e. _om")
        io = c.get("i' e. _om")
        ao = c.st("syl", [io, p.st("peano2", [], "( i' e. _om -> suc i' e. _om )")], "suc i' e. _om") if sucq else io
        v = c.st("syl2anc", [c.st("a1i", [omp2], "_om e. ~P _om"), ao, p.st("kulvp", [], "( ( _om e. ~P _om /\\ %s e. _om ) -> <. 4o , %s >. e. ( KLv ` _om ) )" % (arg, arg))], "<. 4o , %s >. e. ( KLv ` _om )" % arg)
        f = p.st("fmpti", [p.st("eqid", [], "%s = %s" % (F, F)), v], "%s : _om --> ( KLv ` _om )" % F)
        m = p.st("elmapg", [], "( ( ( KLv ` _om ) e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> ( KLv ` _om ) ) )" % (F, KLO, F))
        m2 = p.st("mp2an", [p.st("fvex", [], "( KLv ` _om ) e. _V"), p.st("omex", [], "_om e. _V"), m], "( %s e. %s <-> %s : _om --> ( KLv ` _om ) )" % (F, KLO, F))
        return p.st("mpbir", [f, m2], "%s e. %s" % (F, KLO))
    p.st("ifcli", [fl(US1, False), fl(US2, True)], "%s e. %s" % (USp, KLO))
    p.done()


def gen_kmmn():
    p = P("kmmn", "The minor premise of constructor ` J ` in the recursor type: its binder types, its codomain spine, and that it is an expression.")
    J = "J"
    HJ_t = (("S e. %s" % D1, "T e. %s" % D3), ("D e. _V", ("%s e. _om" % Pp, "%s e. _om" % NF), "%s e. _om" % Qq), (("J e. _om", "%s e. KEx" % Cs(J), "%s e. _om" % Fs(J)), ("%s e. _om" % Ks(J), KPS(Cs(J), "( %s +o %s )" % (Pp, Fs(J))), SPA(Bs(J), Qq))))
    c = Ctx(p, HJ_t)
    g = c.get
    sP, sQ, sJ, sC, sF, sK, kpC, spB = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("J e. _om"), g("%s e. KEx" % Cs(J)), g("%s e. _om" % Fs(J)), g("%s e. _om" % Ks(J)), g(KPS(Cs(J), "( %s +o %s )" % (Pp, Fs(J)))), g(SPA(Bs(J), Qq))
    NJ = "( %s +o %s )" % (Pp, Fs(J))
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    nj = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Fs(J), NJ))], "%s e. _om" % NJ)
    KI1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (Cp(J), KPS(Cp(J), NJ), NJ, DM(Cp(J), "k"), INSL(DM(Cs(J), "k"), USp), BD(Cp(J), NJ), INSL(Bs(J), USp))
    ki = c.st("syl2anc", [c.st("3jca", [sC, nj, kpC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Cs(J), NJ, KPS(Cs(J), NJ))), us,
                          p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (Cs(J), NJ, KPS(Cs(J), NJ), USp, KLO, KI1))], KI1)
    cpK, kpCp = c.st("simp1d", [ki], "%s e. KEx" % Cp(J)), c.st("simp2d", [ki], KPS(Cp(J), NJ))
    bdCp = c.st("simprd", [c.st("simp3d", [ki], "( A. k e. %s %s = %s /\\ %s = %s )" % (NJ, DM(Cp(J), "k"), INSL(DM(Cs(J), "k"), USp), BD(Cp(J), NJ), INSL(Bs(J), USp)))], "%s = %s" % (BD(Cp(J), NJ), INSL(Bs(J), USp)))
    ss = c.st("syl2anc", [sP, sF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs(J), Pp, NJ))], "%s C_ %s" % (Pp, NJ))
    kpP = c.st("mpd", [kpCp, c.st("syl", [ss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NJ, KPS(Cp(J), NJ), KPS(Cp(J), Pp)))], "( %s -> %s )" % (KPS(Cp(J), NJ), KPS(Cp(J), Pp)))], KPS(Cp(J), Pp))
    bK = c.st("syl3anc", [cpK, sP, kpP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cp(J), Pp, KPS(Cp(J), Pp), BD(Cp(J), Pp)))], "%s e. KEx" % BD(Cp(J), Pp))
    kpb = c.st("syl2anc", [c.st("jca", [cpK, kpCp], "( %s e. KEx /\\ %s )" % (Cp(J), KPS(Cp(J), NJ))), c.st("jca", [sP, sF], "( %s e. _om /\\ %s e. _om )" % (Pp, Fs(J))),
                           p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (Cp(J), KPS(Cp(J), NJ), Pp, Fs(J), KPS(BD(Cp(J), Pp), Fs(J))))], KPS(BD(Cp(J), Pp), Fs(J)))
    sj = c.st("syl2anc", [g("%s e. _om" % NF), sJ, p.st("nnacl", [], "( ( %s e. _om /\\ J e. _om ) -> ( %s +o J ) e. _om )" % (NF, NF))], "( %s +o J ) e. _om" % NF)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (Lj(J), KPS(Lj(J), Fs(J)), Fs(J), DM(Lj(J), "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "( dom ( 1st ` D ) +o J )", "( (/) +o k )"), BD(Lj(J), Fs(J)), LIFT(BD(BD(Cp(J), Pp), Fs(J)), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % Fs(J)))
    kl = c.st("syl2anc", [c.st("3jca", [bK, sF, kpb], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BD(Cp(J), Pp), Fs(J), KPS(BD(Cp(J), Pp), Fs(J)))), c.st("jca", [sj, z0], "( ( dom ( 1st ` D ) +o J ) e. _om /\\ (/) e. _om )"),
                          p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( ( dom ( 1st ` D ) +o J ) e. _om /\\ (/) e. _om ) ) -> %s )" % (BD(Cp(J), Pp), Fs(J), KPS(BD(Cp(J), Pp), Fs(J)), KL))], KL)
    lK, kpL = c.st("simp1d", [kl], "%s e. KEx" % Lj(J)), c.st("simp2d", [kl], KPS(Lj(J), Fs(J)))
    kl3 = c.st("simp3d", [kl], "( A. k e. %s %s = %s /\\ %s = %s )" % (Fs(J), DM(Lj(J), "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "( dom ( 1st ` D ) +o J )", "( (/) +o k )"), BD(Lj(J), Fs(J)), LIFT(BD(BD(Cp(J), Pp), Fs(J)), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % Fs(J))))
    dmL = c.st("simpld", [kl3], "A. k e. %s %s = %s" % (Fs(J), DM(Lj(J), "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "( dom ( 1st ` D ) +o J )", "( (/) +o k )")))
    bL0 = c.st("simprd", [kl3], "%s = %s" % (BD(Lj(J), Fs(J)), LIFT(BD(BD(Cp(J), Pp), Fs(J)), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % Fs(J))))
    bc = c.st("syl2anc", [c.st("jca", [cpK, kpP], "( %s e. KEx /\\ %s )" % (Cp(J), KPS(Cp(J), Pp))), c.st("jca", [sP, sF], "( %s e. _om /\\ %s e. _om )" % (Pp, Fs(J))),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s = %s )" % (Cp(J), KPS(Cp(J), Pp), Pp, Fs(J), BD(BD(Cp(J), Pp), Fs(J)), BD(Cp(J), NJ)))], "%s = %s" % (BD(BD(Cp(J), Pp), Fs(J)), BD(Cp(J), NJ)))
    bc2 = c.st("eqtrd", [bc, bdCp], "%s = %s" % (BD(BD(Cp(J), Pp), Fs(J)), INSL(Bs(J), USp)))
    f0 = c.st("syl", [sF, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (Fs(J), Fs(J), Fs(J)))], "( (/) +o %s ) = %s" % (Fs(J), Fs(J)))
    t1 = c.st("syl", [bc2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BD(BD(Cp(J), Pp), Fs(J)), INSL(Bs(J), USp), LIFT(BD(BD(Cp(J), Pp), Fs(J)), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % Fs(J)), LIFT(INSL(Bs(J), USp), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % Fs(J))))],
              "%s = %s" % (LIFT(BD(BD(Cp(J), Pp), Fs(J)), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % Fs(J)), LIFT(INSL(Bs(J), USp), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % Fs(J))))
    t2 = c.st("syl", [f0, p.st("!cong", [], "( ( (/) +o %s ) = %s -> %s = %s )" % (Fs(J), Fs(J), LIFT(INSL(Bs(J), USp), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % Fs(J)), LB(J)))], "%s = %s" % (LIFT(INSL(Bs(J), USp), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % Fs(J)), LB(J)))
    bL = c.st("eqtrd", [c.st("eqtrd", [bL0, t1], "%s = %s" % (BD(Lj(J), Fs(J)), LIFT(INSL(Bs(J), USp), "( dom ( 1st ` D ) +o J )", "( (/) +o %s )" % Fs(J)))), t2], "%s = %s" % (BD(Lj(J), Fs(J)), LB(J)))
    # spines
    bjK = c.st("syl3anc", [sC, nj, kpC, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs(J), NJ, KPS(Cs(J), NJ), Bs(J)))], "%s e. KEx" % Bs(J))
    ITI = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (INSL(Bs(J), USp), o, INSL(Bs(J), USp), o, INSL("( %s KAg %s )" % (Bs(J), o), USp))
    SI = "( A. o e. %s %s /\\ ( %s KSp %s ) = %s )" % (Qq, ITI("o"), INSL(Bs(J), USp), Qq, INSL("( %s KSp %s )" % (Bs(J), Qq), USp))
    si = c.st("syl2anc", [us, c.st("3jca", [bjK, sQ, spB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Bs(J), Qq, SPA(Bs(J), Qq))), p.st("kspis", [], "( ( %s e. %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (USp, KLO, Bs(J), Qq, SPA(Bs(J), Qq), SI))], SI)
    sia = c.st("simpld", [si], "A. o e. %s %s" % (Qq, ITI("o")))
    spI = ral_intro(p, c, "o", "a", Qq, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (INSL(Bs(J), USp), o),
                    lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", "a", Qq, ITI, up(p, sia, "A. o e. %s %s" % (Qq, ITI("o")), [c.H, c2.H]), c2.get("a e. %s" % Qq))], "( 1st ` ( %s KSp a ) ) = 3o" % INSL(Bs(J), USp)))
    ibK = c.st("syl2anc", [bjK, us, p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (Bs(J), USp, KLO, INSL(Bs(J), USp)))], "%s e. KEx" % INSL(Bs(J), USp))
    ITL = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (LB(J), o, LB(J), o, LIFT("( %s KAg %s )" % (INSL(Bs(J), USp), o), "( dom ( 1st ` D ) +o J )", Fs(J)))
    SL = "( A. o e. %s %s /\\ ( %s KSp %s ) = %s )" % (Qq, ITL("o"), LB(J), Qq, LIFT("( %s KSp %s )" % (INSL(Bs(J), USp), Qq), "( dom ( 1st ` D ) +o J )", Fs(J)))
    sl = c.st("syl2anc", [c.st("jca", [sj, sF], "( ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om )" % Fs(J)), c.st("3jca", [ibK, sQ, spI], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (INSL(Bs(J), USp), Qq, SPA(INSL(Bs(J), USp), Qq))),
                          p.st("kspls", [], "( ( ( ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (Fs(J), INSL(Bs(J), USp), Qq, SPA(INSL(Bs(J), USp), Qq), SL))], SL)
    sla = c.st("simpld", [sl], "A. o e. %s %s" % (Qq, ITL("o")))
    IT2 = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (BD(Lj(J), Fs(J)), o, BD(Lj(J), Fs(J)), o, LIFT(INSL("( %s KAg %s )" % (Bs(J), o), USp), "( dom ( 1st ` D ) +o J )", Fs(J)))

    def it2(c2):
        ch2 = [c.H, c2.H]
        aQ = c2.get("a e. %s" % Qq)
        l1 = rsp_at(p, c2, "o", "a", Qq, ITL, up(p, sla, "A. o e. %s %s" % (Qq, ITL("o")), ch2), aQ)
        i1 = rsp_at(p, c2, "o", "a", Qq, ITI, up(p, sia, "A. o e. %s %s" % (Qq, ITI("o")), ch2), aQ)
        bLu = up(p, bL, "%s = %s" % (BD(Lj(J), Fs(J)), LB(J)), ch2)
        x1 = c2.st("eqtrd", [c2.st("fveq2d", [c2.st("oveq1d", [bLu], "( %s KSp a ) = ( %s KSp a )" % (BD(Lj(J), Fs(J)), LB(J)))], "( 1st ` ( %s KSp a ) ) = ( 1st ` ( %s KSp a ) )" % (BD(Lj(J), Fs(J)), LB(J))),
                              c2.st("simpld", [l1], "( 1st ` ( %s KSp a ) ) = 3o" % LB(J))], "( 1st ` ( %s KSp a ) ) = 3o" % BD(Lj(J), Fs(J)))
        y1 = c2.st("eqtrd", [c2.st("oveq1d", [bLu], "( %s KAg a ) = ( %s KAg a )" % (BD(Lj(J), Fs(J)), LB(J))), c2.st("simprd", [l1], "( %s KAg a ) = %s" % (LB(J), LIFT("( %s KAg a )" % INSL(Bs(J), USp), "( dom ( 1st ` D ) +o J )", Fs(J))))],
                    "( %s KAg a ) = %s" % (BD(Lj(J), Fs(J)), LIFT("( %s KAg a )" % INSL(Bs(J), USp), "( dom ( 1st ` D ) +o J )", Fs(J))))
        y2 = c2.st("syl", [c2.st("simprd", [i1], "( %s KAg a ) = %s" % (INSL(Bs(J), USp), INSL("( %s KAg a )" % Bs(J), USp))),
                           p.st("!cong", [], "( ( %s KAg a ) = %s -> %s = %s )" % (INSL(Bs(J), USp), INSL("( %s KAg a )" % Bs(J), USp), LIFT("( %s KAg a )" % INSL(Bs(J), USp), "( dom ( 1st ` D ) +o J )", Fs(J)), LIFT(INSL("( %s KAg a )" % Bs(J), USp), "( dom ( 1st ` D ) +o J )", Fs(J))))],
                   "%s = %s" % (LIFT("( %s KAg a )" % INSL(Bs(J), USp), "( dom ( 1st ` D ) +o J )", Fs(J)), LIFT(INSL("( %s KAg a )" % Bs(J), USp), "( dom ( 1st ` D ) +o J )", Fs(J))))
        return c2.st("jca", [x1, c2.st("eqtrd", [y1, y2], "( %s KAg a ) = %s" % (BD(Lj(J), Fs(J)), LIFT(INSL("( %s KAg a )" % Bs(J), USp), "( dom ( 1st ` D ) +o J )", Fs(J))))], IT2("a"))
    sp2 = ral_intro(p, c, "o", "a", Qq, IT2, it2)
    sp2a = ral_intro(p, c, "o", "a", Qq, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (BD(Lj(J), Fs(J)), o),
                     lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", "a", Qq, IT2, up(p, sp2, "A. o e. %s %s" % (Qq, IT2("o")), [c.H, c2.H]), c2.get("a e. %s" % Qq))], "( 1st ` ( %s KSp a ) ) = 3o" % BD(Lj(J), Fs(J))))
    O1 = "( %s e. KEx /\\ %s )" % (Lj(J), KPS(Lj(J), Fs(J)))
    O2 = "( %s = %s /\\ A. o e. %s %s )" % (BD(Lj(J), Fs(J)), LB(J), Qq, IT2("o"))
    O3 = "A. k e. %s %s = %s" % (Fs(J), DM(Lj(J), "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "( dom ( 1st ` D ) +o J )", "( (/) +o k )"))
    c.st("3jca", [c.st("jca", [lK, kpL], O1), c.st("jca", [bL, sp2], O2), dmL], "( %s /\\ %s /\\ %s )" % (O1, O2, O3))
    p.done()


def kmmn_out(J):
    IT2 = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (BD(Lj(J), Fs(J)), o, BD(Lj(J), Fs(J)), o, LIFT(INSL("( %s KAg %s )" % (Bs(J), o), USp), "( %s +o %s )" % (NF, J), Fs(J)))
    O1 = "( %s e. KEx /\\ %s )" % (Lj(J), KPS(Lj(J), Fs(J)))
    O2 = "( %s = %s /\\ A. o e. %s %s )" % (BD(Lj(J), Fs(J)), LB(J), Qe(Os(J)), IT2("o"))
    O3 = "A. k e. %s %s = %s" % (Fs(J), DM(Lj(J), "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "( %s +o %s )" % (NF, J), "( (/) +o k )"))
    return "( %s /\\ %s /\\ %s )" % (O1, O2, O3)


def kmmn_hyp(J):
    return (("S e. %s" % D1, "T e. %s" % D3), ("D e. _V", ("%s e. _om" % Pp, "%s e. _om" % NF), "%s e. _om" % Qe(Os(J))), (("%s e. _om" % J, "%s e. KEx" % Cs(J), "%s e. _om" % Fs(J)), ("%s e. _om" % Ks(J), KPS(Cs(J), "( %s +o %s )" % (Pp, Fs(J))), SPA(Bs(J), Qe(Os(J))))))


def kmmn_at(p, c, J, Jl_om, gcj):
    """( H -> kmmn_out(J) ) from J e. _om and GCo(J) labels; needs S, T, D, P, Q in context"""
    t = kmmn_hyp(J)
    a1 = c.st("jca", [c.get("S e. %s" % D1), c.get("T e. %s" % D3)], tstr(t[0]))
    a2 = c.st("3jca", [c.get("D e. _V"), c.st("jca", [c.get("%s e. _om" % Pp), c.get("%s e. _om" % NF)], "( %s e. _om /\\ %s e. _om )" % (Pp, NF)), c.get("%s e. _om" % Qe(Os(J)))], tstr(t[1]))
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), Fs(J)))
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), "( %s +o %s )" % (Pp, Fs(J))), SPA(Bs(J), Qe(Os(J)))))
    a3 = c.st("jca", [c.st("3jca", [Jl_om, c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % Fs(J))], tstr(t[2][0])), g2], tstr(t[2]))
    return c.st("syl3anc", [a1, a2, a3, p.st("kmmn", [], "( %s -> %s )" % (tstr(t), kmmn_out(J)))], kmmn_out(J))


HC = ("S e. %s" % D1, "T e. %s" % D3, "D e. _V")


COt, WTt = CO("D", "S", "T", "Z"), WT("D", "S", "T", "Z")


CH = "( %s i^i H )" % COt


KCOIND_H = ((HC, "Z e. %s" % D2), CLO("D", "S", "T", "Z", CH))


KCOIND_C = "%s C_ H" % COt


def gen_kmcoind():
    p = P("kmcoind", "Induction over the coherent trees: a class closed under the constructor for coherent children in it contains every coherent tree.")
    c = Ctx(p, KCOIND_H)
    g = c.get
    cl = g(CLO("D", "S", "T", "Z", CH))
    cv = co_val(p, c)
    cob = CObody("D", "S", "T", "Z")
    css = c.st("eqsstrd", [cv, c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (cob, WTt))], "%s C_ %s" % (cob, WTt))], "%s C_ %s" % (COt, WTt))
    chs = c.st("sstrd", [c.st("a1i", [p.st("inss1", [], "%s C_ %s" % (CH, COt))], "%s C_ %s" % (CH, COt)), css], "%s C_ %s" % (CH, WTt))
    chV = c.st("a1i", [p.st("inex1", [p.st("fvex", [], "%s e. _V" % COt)], "%s e. _V" % CH)], "%s e. _V" % CH)
    chP = c.st("mpbird", [chs, c.st("syl", [chV, p.st("elpwg", [], "( %s e. _V -> ( %s e. ~P %s <-> %s C_ %s ) )" % (CH, CH, WTt, CH, WTt))], "( %s e. ~P %s <-> %s C_ %s )" % (CH, WTt, CH, WTt))],
               "%s e. ~P %s" % (CH, WTt))
    c2 = Ctx(p, (c.t, "t e. %s" % COt))
    ch2 = [c.H, c2.H]
    tC = c2.get("t e. %s" % COt)
    tB = c2.st("eleqtrd", [tC, up(p, cv, "%s = %s" % (COt, cob), ch2)], "t e. %s" % cob)
    BODY = lambda u: "( %s -> t e. %s )" % (CLO("D", "S", "T", "Z", u), u)
    assert cob == "{ t e. %s | A. u e. ~P %s %s }" % (WTt, WTt, BODY("u"))
    el = p.st("rabid", [], "( t e. %s <-> ( t e. %s /\\ A. u e. ~P %s %s ) )" % (cob, WTt, WTt, BODY("u")))
    al = c2.st("simprd", [c2.st("sylib", [tB, el], "( t e. %s /\\ A. u e. ~P %s %s )" % (WTt, WTt, BODY("u")))], "A. u e. ~P %s %s" % (WTt, BODY("u")))
    bi = rsp_at(p, c2, "u", CH, "~P %s" % WTt, BODY, al, up(p, chP, "%s e. ~P %s" % (CH, WTt), ch2))
    tin = c2.st("mpd", [up(p, cl, CLO("D", "S", "T", "Z", CH), ch2), bi], "t e. %s" % CH)
    th = c2.st("elin2d", [tin], "t e. H")
    p.st("ssd", [th], "( %s -> %s )" % (c.H, KCOIND_C))
    p.done()


if __name__ == "__main__":
    gen_kmexus()
    gen_kmmn()
    gen_kmcoind()
    open("k41a.msrc", "w").write("\n".join(kh.L) + "\n")
