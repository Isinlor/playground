#!/usr/bin/env python3
"""Step 4c, M4 (k41, fifth part): the index telescope of the recursor of
former ` E ` of a mutual block and the motive type of ` E ` in ` df-kmrt `
( kmidx , from 4a's kidx): the parameters' types, the index telescope lifted
over the motives and the minor premises, whose body applies motive ` E `
( ` KSb ` <. n , suc E >. ` binders before the minor premises), and motive
` E ` 's type, the former's index telescope lifted over the ` E ` motives
before it.  Writes k41e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import KPS, trep, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM, LIFT, INSL, RC, pi_parts
import k12tpl as T
import k39tpl as M
from k41h import Pp, NF, Mm, Ae, Qe, Ie, USp, MOFF, LGs, tpr

KLO = "( ( KLv ` _om ) ^m _om )"
As, Qq, Is = Ae("E"), Qe("E"), Ie("E")
A1p = INSL(As, USp)
KBA = BD(A1p, Pp)
NFM = "( %s +o %s )" % (NF, Mm)
LA = LIFT(KBA, NFM, "(/)")
LM = LIFT(KBA, "E", "(/)")
ICs = "<. 2o , <. %s , %s >. >." % (Is, USp)
KB = lambda h, cc, s_: "( ( KBa ` <. %s , %s >. ) ` %s )" % (h, cc, s_)
QNM = "( ( %s +o %s ) +o %s )" % (Qq, NF, Mm)
MAJs = KB(KB(ICs, Pp, QNM), Qq, "(/)")
SQM = "( suc %s +o %s )" % (Qq, Mm)
HDM = "( %s +o %s )" % (SQM, MOFF("E"))
BAQ = KB("<. (/) , %s >." % HDM, Qq, "1o")
BODYs = "<. 3o , <. %s , <. (/) , (/) >. >. >." % BAQ
PMB = "<. 5o , <. %s , %s >. >." % (MAJs, BODYs)
IDXp = RC(LA, Qq, PMB)
assert IDXp == trep(tpr(M.IDXTEL), "t", "E"), "idx"
QE = "( %s +o E )" % Qq
MAJ2s = KB(KB(ICs, Pp, QE), Qq, "(/)")
VLs = "if ( %s = (/) , <. (/) , (/) >. , <. 4o , (/) >. )" % LGs
SVL = "<. 1o , %s >." % VLs
MTp = RC(LM, Qq, "<. 5o , <. %s , %s >. >." % (MAJ2s, SVL))
assert MTp == trep(tpr(M.MT(T.V("EE"))), "EE", "E"), "mt"
NN = "( %s +o %s )" % (Pp, Qq)
KMIDX_H = (("D e. _V", ("%s e. KEx" % As, "%s e. _om" % Pp, "%s e. _om" % Qq)), ("%s e. _om" % Mm, KPS(As, NN), "%s e. _om" % Is),
           ("%s e. _om" % NF, "E e. _om", "%s e. _om" % MOFF("E")))


def kmidx_out():
    O1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (A1p, KPS(A1p, NN), NN, DM(A1p, "k"), INSL(DM(As, "k"), USp), BD(A1p, NN), INSL(BD(As, NN), USp))
    O2 = "( %s e. KEx /\\ %s /\\ %s )" % (KBA, KPS(KBA, Qq), KPS(A1p, Pp))
    O3 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LA, KPS(LA, Qq), Qq, DM(LA, "k"), LIFT(DM(KBA, "k"), NFM, "( (/) +o k )"), BD(LA, Qq), LIFT(BD(KBA, Qq), NFM, "( (/) +o %s )" % Qq))
    O4 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (IDXp, KPS(IDXp, Qq), Qq, DM(IDXp, "k"), DM(LA, "k"), BD(IDXp, Qq), PMB)
    O5 = "( %s e. KEx /\\ %s /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (MTp, KPS(IDXp, "suc %s" % Qq), MAJ2s, SVL)
    return O1, O2, O3, O4, O5


def gen_kmidx():
    p = P("kmidx", "The parameters, the motive type of former ` E ` and the index telescope of the recursor of former ` E ` of a mutual block.")
    c = Ctx(p, KMIDX_H)
    g = c.get
    sA, sP, sQ, sM, kpA, sI = g("%s e. KEx" % As), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g(KPS(As, NN)), g("%s e. _om" % Is)
    sN, sE, sO = g("%s e. _om" % NF), g("E e. _om"), g("%s e. _om" % MOFF("E"))
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    O1, O2, O3, O4, O5 = kmidx_out()
    o1 = c.st("syl2anc", [c.st("3jca", [sA, nn, kpA], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, NN, KPS(As, NN))), us,
                          p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (As, NN, KPS(As, NN), USp, KLO, O1))], O1)
    a1K, kpA1 = c.st("simp1d", [o1], "%s e. KEx" % A1p), c.st("simp2d", [o1], KPS(A1p, NN))
    ss = c.st("syl2anc", [sP, sQ, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN))
    kpP = c.st("mpd", [kpA1, c.st("syl", [ss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NN, KPS(A1p, NN), KPS(A1p, Pp)))], "( %s -> %s )" % (KPS(A1p, NN), KPS(A1p, Pp)))], KPS(A1p, Pp))
    kbK = c.st("syl3anc", [a1K, sP, kpP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (A1p, Pp, KPS(A1p, Pp), KBA))], "%s e. KEx" % KBA)
    kpKB = c.st("syl2anc", [c.st("jca", [a1K, kpA1], "( %s e. KEx /\\ %s )" % (A1p, KPS(A1p, NN))), c.st("jca", [sP, sQ], "( %s e. _om /\\ %s e. _om )" % (Pp, Qq)),
                            p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (A1p, KPS(A1p, NN), Pp, Qq, KPS(KBA, Qq)))], KPS(KBA, Qq))
    o2 = c.st("3jca", [kbK, kpKB, kpP], O2)
    nm = c.st("syl2anc", [sN, sM, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (NF, Mm, NFM))], "%s e. _om" % NFM)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    o3 = c.st("syl2anc", [c.st("3jca", [kbK, sQ, kpKB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (KBA, Qq, KPS(KBA, Qq))), c.st("jca", [nm, z0], "( %s e. _om /\\ (/) e. _om )" % NFM),
                          p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. _om /\\ (/) e. _om ) ) -> %s )" % (KBA, Qq, KPS(KBA, Qq), NFM, O3))], O3)
    laK, kpLA = c.st("simp1d", [o3], "%s e. KEx" % LA), c.st("simp2d", [o3], KPS(LA, Qq))
    # the motive's lift over E motives
    O3m = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LM, KPS(LM, Qq), Qq, DM(LM, "k"), LIFT(DM(KBA, "k"), "E", "( (/) +o k )"), BD(LM, Qq), LIFT(BD(KBA, Qq), "E", "( (/) +o %s )" % Qq))
    o3m = c.st("syl2anc", [c.st("3jca", [kbK, sQ, kpKB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (KBA, Qq, KPS(KBA, Qq))), c.st("jca", [sE, z0], "( E e. _om /\\ (/) e. _om )"),
                           p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( E e. _om /\\ (/) e. _om ) ) -> %s )" % (KBA, Qq, KPS(KBA, Qq), O3m))], O3m)
    lmK, kpLM = c.st("simp1d", [o3m], "%s e. KEx" % LM), c.st("simp2d", [o3m], KPS(LM, Qq))
    icK = c.st("syl2anc", [sI, us, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Is, USp, KLO, ICs))], "%s e. KEx" % ICs)
    qn = c.st("syl2anc", [sQ, sN, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) e. _om )" % (Qq, NF, Qq, NF))], "( %s +o %s ) e. _om" % (Qq, NF))
    qnm = c.st("syl2anc", [qn, sM, p.st("nnacl", [], "( ( ( %s +o %s ) e. _om /\\ %s e. _om ) -> %s e. _om )" % (Qq, NF, Mm, QNM))], "%s e. _om" % QNM)
    kbe = lambda hl, h, cl, cc, sl, s_: c.st("syl3anc", [hl, cl, sl, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (h, cc, s_, KB(h, cc, s_)))], "%s e. KEx" % KB(h, cc, s_))
    in1 = kbe(icK, ICs, sP, Pp, qnm, QNM)
    majK = kbe(in1, KB(ICs, Pp, QNM), sQ, Qq, z0, "(/)")
    one = p.st("eqeltri", [p.st("df-1o", [], "1o = suc (/)"), p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("peano2", [], "( (/) e. _om -> suc (/) e. _om )")], "suc (/) e. _om")], "1o e. _om")
    sq1 = c.st("syl", [sQ, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Qq, Qq))], "suc %s e. _om" % Qq)
    sqm = c.st("syl2anc", [sq1, sM, p.st("nnacl", [], "( ( suc %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Qq, Mm, SQM))], "%s e. _om" % SQM)
    hdm = c.st("syl2anc", [sqm, sO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (SQM, MOFF("E"), HDM))], "%s e. _om" % HDM)
    bvK = c.st("syl", [hdm, p.st("kexbv", [], "( %s e. _om -> <. (/) , %s >. e. KEx )" % (HDM, HDM))], "<. (/) , %s >. e. KEx" % HDM)
    baqK = kbe(bvK, "<. (/) , %s >." % HDM, sQ, Qq, c.st("a1i", [one], "1o e. _om"), "1o")
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> <. (/) , (/) >. e. KEx )")], "<. (/) , (/) >. e. KEx")], "<. (/) , (/) >. e. KEx")
    BIN = lambda a_, b_: "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a_, b_, a_, b_, a_, b_)
    kb3 = lambda al, a_, bl, b_: c.st("syl2anc", [al, bl, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (a_, b_, BIN(a_, b_)))], BIN(a_, b_))
    bodK = c.st("simp1d", [kb3(baqK, BAQ, b0K, "<. (/) , (/) >.")], "%s e. KEx" % BODYs)
    pmbK = c.st("simp3d", [kb3(majK, MAJs, bodK, BODYs)], "%s e. KEx" % PMB)
    o4 = c.st("syl2anc", [c.st("3jca", [laK, sQ, kpLA], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (LA, Qq, KPS(LA, Qq))), pmbK,
                          p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (LA, Qq, KPS(LA, Qq), PMB, O4))], O4)
    # motive type
    qe = c.st("syl2anc", [sQ, sE, p.st("nnacl", [], "( ( %s e. _om /\\ E e. _om ) -> %s e. _om )" % (Qq, QE))], "%s e. _om" % QE)
    in2 = kbe(icK, ICs, sP, Pp, qe, QE)
    maj2K = kbe(in2, KB(ICs, Pp, QE), sQ, Qq, z0, "(/)")
    omp = p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("pwidg", [], "( _om e. _V -> _om e. ~P _om )")], "_om e. ~P _om")
    vz = p.st("ax-mp", [omp, p.st("kulvz", [], "( _om e. ~P _om -> <. (/) , (/) >. e. ( KLv ` _om ) )")], "<. (/) , (/) >. e. ( KLv ` _om )")
    v4 = p.st("mp2an", [omp, p.st("peano1", [], "(/) e. _om"), p.st("kulvp", [], "( ( _om e. ~P _om /\\ (/) e. _om ) -> <. 4o , (/) >. e. ( KLv ` _om ) )")], "<. 4o , (/) >. e. ( KLv ` _om )")
    vl = p.st("ifcli", [vz, v4], "%s e. ( KLv ` _om )" % VLs)
    svK = c.st("a1i", [p.st("ax-mp", [vl, p.st("kexso", [], "( %s e. ( KLv ` _om ) -> %s e. KEx )" % (VLs, SVL))], "%s e. KEx" % SVL)], "%s e. KEx" % SVL)
    pmK = c.st("simp3d", [kb3(maj2K, MAJ2s, svK, SVL)], "<. 5o , <. %s , %s >. >. e. KEx" % (MAJ2s, SVL))
    mtK = c.st("syl2anc", [c.st("3jca", [lmK, sQ, kpLM], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (LM, Qq, KPS(LM, Qq))), pmK,
                           p.st("krcex", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ <. 5o , <. %s , %s >. >. e. KEx ) -> %s e. KEx )" % (LM, Qq, KPS(LM, Qq), MAJ2s, SVL, MTp))], "%s e. KEx" % MTp)
    # KPS ( IDX , suc Q )
    idK, kpI = c.st("simp1d", [o4], "%s e. KEx" % IDXp), c.st("simp2d", [o4], KPS(IDXp, Qq))
    bI = c.st("simprd", [c.st("simp3d", [o4], "( A. k e. %s %s = %s /\\ %s = %s )" % (Qq, DM(IDXp, "k"), DM(LA, "k"), BD(IDXp, Qq), PMB))], "%s = %s" % (BD(IDXp, Qq), PMB))
    o1p, _ = pi_parts(p, c, PMB, MAJs, BODYs)
    bIK = c.st("eqeltrd", [bI, pmbK], "%s e. KEx" % BD(IDXp, Qq))

    def k1a(c2):
        a1 = c2.st("syl", [c2.get("a e. 1o"), p.st("biimpi", [p.st("el1o", [], "( a e. 1o <-> a = (/) )")], "( a e. 1o -> a = (/) )")], "a = (/)")
        e1 = c2.st("fveq2d", [a1], "%s = %s" % (BD(BD(IDXp, Qq), "a"), BD(BD(IDXp, Qq), "(/)")))
        e2 = c2.st("syl", [up(p, bIK, "%s e. KEx" % BD(IDXp, Qq), [c.H, c2.H]), p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (BD(IDXp, Qq), BD(BD(IDXp, Qq), "(/)"), BD(IDXp, Qq)))], "%s = %s" % (BD(BD(IDXp, Qq), "(/)"), BD(IDXp, Qq)))
        e3 = c2.st("eqtrd", [c2.st("eqtrd", [e1, e2], "%s = %s" % (BD(BD(IDXp, Qq), "a"), BD(IDXp, Qq))), up(p, bI, "%s = %s" % (BD(IDXp, Qq), PMB), [c.H, c2.H])], "%s = %s" % (BD(BD(IDXp, Qq), "a"), PMB))
        return c2.st("eqtrd", [c2.st("fveq2d", [e3], "( 1st ` %s ) = ( 1st ` %s )" % (BD(BD(IDXp, Qq), "a"), PMB)), c2.st("a1i", [o1p], "( 1st ` %s ) = 5o" % PMB)], "( 1st ` %s ) = 5o" % BD(BD(IDXp, Qq), "a"))
    kp1 = ral_intro(p, c, "k", "a", "1o", lambda k: "( 1st ` %s ) = 5o" % BD(BD(IDXp, Qq), k), k1a)
    kq1 = c.st("syl2anc", [c.st("3jca", [idK, sQ, kpI], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (IDXp, Qq, KPS(IDXp, Qq))), c.st("jca", [c.st("a1i", [one], "1o e. _om"), kp1], "( 1o e. _om /\\ %s )" % KPS(BD(IDXp, Qq), "1o")),
                           p.st("kpscmp", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( 1o e. _om /\\ %s ) ) -> %s )" % (IDXp, Qq, KPS(IDXp, Qq), KPS(BD(IDXp, Qq), "1o"), KPS(IDXp, "( %s +o 1o )" % Qq)))], KPS(IDXp, "( %s +o 1o )" % Qq))
    q1 = c.st("eqtrd", [c.st("a1i", [p.st("oveq2i", [p.st("df-1o", [], "1o = suc (/)")], "( %s +o 1o ) = ( %s +o suc (/) )" % (Qq, Qq))], "( %s +o 1o ) = ( %s +o suc (/) )" % (Qq, Qq)),
                        c.st("eqtrd", [c.st("syl2anc", [sQ, z0, p.st("nnasuc", [], "( ( %s e. _om /\\ (/) e. _om ) -> ( %s +o suc (/) ) = suc ( %s +o (/) ) )" % (Qq, Qq, Qq))], "( %s +o suc (/) ) = suc ( %s +o (/) )" % (Qq, Qq)),
                                       c.st("suceqd", [c.st("syl", [sQ, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (Qq, Qq, Qq))], "( %s +o (/) ) = %s" % (Qq, Qq))], "suc ( %s +o (/) ) = suc %s" % (Qq, Qq))], "( %s +o suc (/) ) = suc %s" % (Qq, Qq))],
              "( %s +o 1o ) = suc %s" % (Qq, Qq))
    kqs, _ = rw(p, c, kq1, KPS(IDXp, "( %s +o 1o )" % Qq), q1, "( %s +o 1o )" % Qq, "suc %s" % Qq)
    c.st("jca", [c.st("3jca", [o1, o2, o3], "( %s /\\ %s /\\ %s )" % (O1, O2, O3)), c.st("jca", [o4, c.st("3jca", [mtK, kqs, pmK], O5)], "( %s /\\ %s )" % (O4, O5))],
         "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5))
    p.done()


if __name__ == "__main__":
    gen_kmidx()
    open("k41e.msrc", "w").write("\n".join(kh.L) + "\n")
