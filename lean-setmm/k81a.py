#!/usr/bin/env python3
"""Step 4d (k81, first part): krtel, the binder facts of the rule
telescope ` T0 ` of constructor ` J ` that ` krmiorsth ` assumes of ` E `
(v1: no parameters, formers without indices): ` T0 ` is an expression with
` NFM +o F_J ` binders, the motive types ` <. 5o , <. I_t , Sort >. >. ` of
the formers, the minor premises ` ( MNRF ` j ) ` , then the fields of ` J `
lifted over the motives and minor premises; its binders below ` NFM ` are
the recursor type's of every former.  From ` kmtel ` (the telescope is the
owner's recursor type with the fields and ` B0 ` after the minor premises),
` kmrtrg ` , ` kmrtz ` at the owner and at every former, ` kbdcmp ` .
Writes k81a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, up, rw
from k13c import ral_intro, rsp_at
from k16a import BD, DM, LIFT
from k41h import Pp, NF, Mm, Os, Fs, Ae, Qe, Ie, Cs, USp
from k41g import MNRF, RTG2
from k40b import FORM
from k43e import INM
from k69a import VNI
from k68b import VNP
import k44b
import k44f
import k72a
from k72a import MOTz, KMRTZ_H, KMRTZ_C
import k79v
from k79v import T0, B0
from k44m import grp
del kh.L[:]

J = "J"
OJ = Os(J)
fJ = Fs(J)
NFM = "( %s +o %s )" % (NF, Mm)
SPM = k44b.SPM
TBf = k44f.TB
CPJ = "( ( KInsL ` %s ) ` %s )" % (Cs(J), USp)
LFJz = LIFT(CPJ, NFM, "(/)")
RTO = "( D KMrt %s )" % OJ
OJN = "%s e. %s" % (OJ, NF)
KRTEL_H = grp(list(k79v._KT) + [FORM, INM, VNI, VNP, OJN, "%s e. KEx" % CPJ, "%s e. _om" % fJ])
Q8 = "%s e. KEx" % T0
Q9 = KPS(T0, "( %s +o %s )" % (NFM, fJ))
Q10 = "A. t e. %s %s = %s" % (NF, DM(T0, "t"), MOTz("t"))
Q11 = "A. j e. %s %s = ( %s ` j )" % (Mm, DM(T0, "( %s +o j )" % NF), MNRF)
Q12 = "A. t e. %s %s = %s" % (fJ, DM(T0, "( %s +o t )" % NFM), DM(LFJz, "t"))
Q35 = "%s e. KEx" % BD(T0, NFM)
Q37 = "A. t1 e. %s A. k e. %s %s = %s" % (NF, NFM, DM(T0, "k"), DM("( D KMrt t1 )", "k"))
KRTEL_L = [Q8, Q9, Q10, Q11, Q12, Q35, Q37]
KRTEL_C = tstr(((Q8, Q9, Q35), (Q10, Q11), (Q12, Q37)))
_SV = list("abcdfghilmnpqruwxyz") + ["%s'" % x for x in "abcdfghilmnpqruwxyz"] + "d0 d1 e0 e1 f1 g0 g1 h0 h1 i0 i1 j0 j1 k0 k1 l0 l1 m0 m1 n1 p0 p1 q0 q1 r0 r1 s0 s1 t0 t1 u0 u1 v0 v1 w0 w1 x0 x1 y0 y1 z0 z1".split()


def gen_krtel():
    p = P("krtel", "v1: the binders of rule ` J ` 's telescope: the motive types over the formers' constants, the minor premises, the fields of ` J ` lifted over them, and the recursor type's binders below the motives and minor premises.")
    c = Ctx(p, KRTEL_H)
    g = c.get
    used = set(c.H.split()) | set(KRTEL_C.split()) | set(tstr(KMRTZ_H).split()) | set(KMRTZ_C.split())
    FV = [v for v in _SV if v not in used]
    TV, JV, T1V, KV, JJ = FV[:5]
    om = lambda x: "%s e. _om" % x
    sD, sP, sN, sM, sF = g("D e. _V"), g(om(Pp)), g(om(NF)), g(om(Mm)), g(om(fJ))
    vnp = g(VNP)
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)], "%s e. KEx" % B0)
    KMH = tinst(TBf(k44b.KMTEL_H), {"Y": B0})
    KMC = tinst(TBf(k44b.TLOUT), {"Y": B0})
    TL1, TL2, TL3 = [tinst(TBf(x), {"Y": B0}) for x in (k44b.TL1, k44b.TL2, k44b.TL3)]
    assert KMC == "( %s /\\ %s /\\ %s )" % (TL1, TL2, TL3) and tinst(TBf(k44b.TEL("Y")), {"Y": B0}) == T0
    km = kasm.apply(p, c, "kmtel", KMH, KMC, {"%s e. KEx" % B0: b0K})
    t1, t2, t3 = c.st("simp1d", [km], TL1), c.st("simp2d", [km], TL2), c.st("simp3d", [km], TL3)
    RTp = TBf(k44b.RT)
    X3p = tinst(TBf(k44b.X3("Y")), {"Y": B0})
    LFJp = TBf(k44b.LFJ)
    NLs = "( %s +o %s )" % (SPM, fJ)
    assert TL2 == "( %s e. KEx /\\ %s /\\ %s = %s )" % (T0, KPS(T0, NLs), BD(T0, NLs), B0)
    assert TL3 == "( A. k e. %s %s = %s /\\ %s = %s /\\ A. k e. %s %s = %s )" % (SPM, DM(T0, "k"), DM(RTp, "k"), BD(T0, SPM), X3p, fJ, DM(X3p, "k"), DM(LFJp, "k"))
    assert TL1.startswith("( %s = " % T0) and TL1.endswith(" /\\ %s e. KEx /\\ %s )" % (X3p, KPS(X3p, fJ)))
    q8 = c.st("simp1d", [t2], Q8)
    kpNL = c.st("simp2d", [t2], KPS(T0, NLs))
    dmR = c.st("simp1d", [t3], "A. k e. %s %s = %s" % (SPM, DM(T0, "k"), DM(RTp, "k")))
    bdX = c.st("simp2d", [t3], "%s = %s" % (BD(T0, SPM), X3p))
    dmX = c.st("simp3d", [t3], "A. k e. %s %s = %s" % (fJ, DM(X3p, "k"), DM(LFJp, "k")))
    x3K = c.st("simp2d", [t1], "%s e. KEx" % X3p)
    # SPM = NFM
    pn = c.st("eqtrd", [c.st("oveq1d", [vnp], "( %s +o %s ) = ( (/) +o %s )" % (Pp, NF, NF)), c.st("syl", [sN, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (NF, NF, NF))], "( (/) +o %s ) = %s" % (NF, NF))],
               "( %s +o %s ) = %s" % (Pp, NF, NF))
    assert SPM == "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
    spm = c.st("oveq1d", [pn], "%s = %s" % (SPM, NFM))
    nfmO = c.st("syl2anc", [sN, sM, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (NF, Mm, NFM))], om(NFM))
    spmO = c.st("eqeltrd", [spm, nfmO], om(SPM))
    q9, Q9t = rw(p, c, kpNL, KPS(T0, NLs), spm, SPM, NFM)
    assert Q9t == Q9
    q35a = c.st("eqeltrd", [bdX, x3K], "%s e. KEx" % BD(T0, SPM))
    q35, Q35t = rw(p, c, q35a, "%s e. KEx" % BD(T0, SPM), spm, SPM, NFM)
    assert Q35t == Q35
    # the owner's recursor type
    oN = g(OJN)
    oO = c.st("syl2anc", [oN, sN, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (OJ, NF, NF, OJ))], om(OJ))
    rtg = c.st("syl2anc", [sD, oO, p.st("kmrtrg", [], "( ( D e. _V /\\ %s e. _om ) -> %s = %s )" % (OJ, RTO, RTp))], "%s = %s" % (RTO, RTp))
    assert tinst(RTG2, {"E": OJ}) == RTp
    kzO = kasm.apply(p, c, "kmrtz", tinst(KMRTZ_H, {"E": OJ}), tinst(KMRTZ_C, {"E": OJ}), {})
    Z2b = lambda e: "A. t e. %s %s = %s" % (NF, DM("( D KMrt %s )" % e, "t"), MOTz("t"))
    Z3b = lambda e: "A. j e. %s %s = ( %s ` j )" % (Mm, DM("( D KMrt %s )" % e, "( %s +o j )" % NF), MNRF)
    ZC = tinst(KMRTZ_C, {"E": OJ})
    assert ZC.split(" /\\ ( ", 1)[1].startswith("%s /\\ %s ) /\\ " % (Z2b(OJ), Z3b(OJ))), ZC[:300]
    ZC2 = "( %s /\\ %s )" % (Z2b(OJ), Z3b(OJ))
    z2O = c.st("simpld", [c.st("simp2d", [kzO], ZC2)], Z2b(OJ))
    z3O = c.st("simprd", [c.st("simp2d", [kzO], ZC2)], Z3b(OJ))
    nfss = c.st("syl2anc", [sN, sM, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (NF, Mm, NF, NFM))], "%s C_ %s" % (NF, NFM))
    nfsp = c.st("sseqtrrd", [nfss, spm], "%s C_ %s" % (NF, SPM))

    def dm_rto(cc, chain, k, kSPM):
        """( cc.H -> DM ( T0 , k ) = DM ( RTO , k ) ) from k e. SPM"""
        d1 = rsp_at(p, cc, "k", k, SPM, lambda x: "%s = %s" % (DM(T0, x), DM(RTp, x)), up(p, dmR, "A. k e. %s %s = %s" % (SPM, DM(T0, "k"), DM(RTp, "k")), chain), kSPM)
        d2 = cc.st("fveq2d", [cc.st("fveq2d", [cc.st("fveq1d", [cc.st("fveq2d", [up(p, rtg, "%s = %s" % (RTO, RTp), chain)], "( KBd ` %s ) = ( KBd ` %s )" % (RTO, RTp))],
                                                         "%s = %s" % (BD(RTO, k), BD(RTp, k)))], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(RTO, k), BD(RTp, k)))], "%s = %s" % (DM(RTO, k), DM(RTp, k)))
        return cc.st("eqtr4d", [d1, d2], "%s = %s" % (DM(T0, k), DM(RTO, k)))

    # Q10
    def p10(c2):
        ch = [c.H, c2.H]
        tN = c2.get("%s e. %s" % (TV, NF))
        tS = c2.st("sseldd", [up(p, nfsp, "%s C_ %s" % (NF, SPM), ch), tN], "%s e. %s" % (TV, SPM))
        m = rsp_at(p, c2, "t", TV, NF, lambda t: "%s = %s" % (DM(RTO, t), MOTz(t)), up(p, z2O, Z2b(OJ), ch), tN)
        return c2.st("eqtrd", [dm_rto(c2, ch, TV, tS), m], "%s = %s" % (DM(T0, TV), MOTz(TV)))
    q10 = ral_intro(p, c, "t", TV, NF, lambda t: "%s = %s" % (DM(T0, t), MOTz(t)), p10)

    def nfj(cc, chain, j, jM):
        """( cc.H -> ( NF +o j ) e. NFM )"""
        jO = cc.st("syl2anc", [jM, up(p, sM, om(Mm), chain), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (j, Mm, Mm, j))], om(j))
        o = p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. %s ) )" % (j, Mm, NF, j, Mm, NF, j, NFM))
        return cc.st("mpbid", [jM, cc.st("syl3anc", [jO, up(p, sM, om(Mm), chain), up(p, sN, om(NF), chain), o], "( %s e. %s <-> ( %s +o %s ) e. %s )" % (j, Mm, NF, j, NFM))], "( %s +o %s ) e. %s" % (NF, j, NFM))

    # Q11
    def p11(c2):
        ch = [c.H, c2.H]
        jM = c2.get("%s e. %s" % (JV, Mm))
        NJ = "( %s +o %s )" % (NF, JV)
        jS = c2.st("eleqtrrd", [nfj(c2, ch, JV, jM), up(p, spm, "%s = %s" % (SPM, NFM), ch)], "%s e. %s" % (NJ, SPM))
        m = rsp_at(p, c2, "j", JV, Mm, lambda j: "%s = ( %s ` %s )" % (DM(RTO, "( %s +o %s )" % (NF, j)), MNRF, j), up(p, z3O, Z3b(OJ), ch), jM)
        return c2.st("eqtrd", [dm_rto(c2, ch, NJ, jS), m], "%s = ( %s ` %s )" % (DM(T0, NJ), MNRF, JV))
    q11 = ral_intro(p, c, "j", JV, Mm, lambda j: "%s = ( %s ` %s )" % (DM(T0, "( %s +o %s )" % (NF, j)), MNRF, j), p11)

    # Q12
    cpK = g("%s e. KEx" % CPJ)
    bc0 = c.st("eqtrd", [c.st("fveq2d", [vnp], "%s = %s" % (BD(CPJ, Pp), BD(CPJ, "(/)"))), c.st("syl", [cpK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (CPJ, BD(CPJ, "(/)"), CPJ))], "%s = %s" % (BD(CPJ, "(/)"), CPJ))],
                "%s = %s" % (BD(CPJ, Pp), CPJ))
    assert LFJp == LIFT(BD(CPJ, Pp), NFM, "(/)")
    lf = c.st("fveq1d", [c.st("fveq2d", [bc0], "( KLift ` %s ) = ( KLift ` %s )" % (BD(CPJ, Pp), CPJ))], "%s = %s" % (LFJp, LFJz))
    spss = c.st("syl2anc", [spmO, sF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (SPM, fJ, SPM, NLs))], "%s C_ %s" % (SPM, NLs))
    kpS = c.st("mpd", [kpNL, c.st("syl", [spss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (SPM, NLs, KPS(T0, NLs), KPS(T0, SPM)))], "( %s -> %s )" % (KPS(T0, NLs), KPS(T0, SPM)))], KPS(T0, SPM))

    def p12(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        tF = c2.get("%s e. %s" % (TV, fJ))
        tO = c2.st("syl2anc", [tF, L(sF, om(fJ)), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (TV, fJ, fJ, TV))], om(TV))
        HC = "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) )" % (T0, KPS(T0, SPM), SPM, TV)
        hc = c2.st("jca", [c2.st("jca", [L(q8, Q8), L(kpS, KPS(T0, SPM))], "( %s e. KEx /\\ %s )" % (T0, KPS(T0, SPM))), c2.st("jca", [L(spmO, om(SPM)), tO], "( %s e. _om /\\ %s e. _om )" % (SPM, TV))], HC)
        ST = "( %s +o %s )" % (SPM, TV)
        cm = c2.st("syl", [hc, p.st("kbdcmp", [], "( %s -> ( ( KBd ` %s ) ` %s ) = ( ( KBd ` %s ) ` %s ) )" % (HC, BD(T0, SPM), TV, T0, ST))], "( ( KBd ` %s ) ` %s ) = ( ( KBd ` %s ) ` %s )" % (BD(T0, SPM), TV, T0, ST))
        DMf = lambda lab, a, b: c2.st("fveq2d", [c2.st("fveq2d", [lab], "( 2nd ` %s ) = ( 2nd ` %s )" % (a, b))], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` ( 2nd ` %s ) )" % (a, b))
        d1 = DMf(cm, "( ( KBd ` %s ) ` %s )" % (BD(T0, SPM), TV), "( ( KBd ` %s ) ` %s )" % (T0, ST))
        d2 = DMf(c2.st("fveq1d", [c2.st("fveq2d", [L(bdX, "%s = %s" % (BD(T0, SPM), X3p))], "( KBd ` %s ) = ( KBd ` %s )" % (BD(T0, SPM), X3p))], "( ( KBd ` %s ) ` %s ) = ( ( KBd ` %s ) ` %s )" % (BD(T0, SPM), TV, X3p, TV)),
                 "( ( KBd ` %s ) ` %s )" % (BD(T0, SPM), TV), "( ( KBd ` %s ) ` %s )" % (X3p, TV))
        d3 = rsp_at(p, c2, "k", TV, fJ, lambda k: "%s = %s" % (DM(X3p, k), DM(LFJp, k)), L(dmX, "A. k e. %s %s = %s" % (fJ, DM(X3p, "k"), DM(LFJp, "k"))), tF)
        d4 = DMf(c2.st("fveq1d", [c2.st("fveq2d", [L(lf, "%s = %s" % (LFJp, LFJz))], "( KBd ` %s ) = ( KBd ` %s )" % (LFJp, LFJz))], "( ( KBd ` %s ) ` %s ) = ( ( KBd ` %s ) ` %s )" % (LFJp, TV, LFJz, TV)),
                 "( ( KBd ` %s ) ` %s )" % (LFJp, TV), "( ( KBd ` %s ) ` %s )" % (LFJz, TV))
        e1 = c2.st("eqtr3d", [d1, d2], "%s = %s" % (DM(T0, ST), DM(X3p, TV)))
        e2 = c2.st("eqtrd", [c2.st("eqtrd", [e1, d3], "%s = %s" % (DM(T0, ST), DM(LFJp, TV))), d4], "%s = %s" % (DM(T0, ST), DM(LFJz, TV)))
        e3, E3 = rw(p, c2, e2, "%s = %s" % (DM(T0, ST), DM(LFJz, TV)), L(spm, "%s = %s" % (SPM, NFM)), SPM, NFM)
        assert E3 == "%s = %s" % (DM(T0, "( %s +o %s )" % (NFM, TV)), DM(LFJz, TV))
        return e3
    q12 = ral_intro(p, c, "t", TV, fJ, lambda t: "%s = %s" % (DM(T0, "( %s +o %s )" % (NFM, t)), DM(LFJz, t)), p12)

    # Q37
    PERF = lambda e: "( %s e. KEx /\\ %s e. _om /\\ A. k e. ( %s +o %s ) ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o )" % (Ae(e), Qe(e), Pp, Qe(e), Ae(e))
    assert FORM == "A. e e. %s %s" % (NF, PERF("e"))

    def p37(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        tN = c2.get("%s e. %s" % (T1V, NF))
        tO = c2.st("syl2anc", [tN, L2(sN, om(NF)), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (T1V, NF, NF, T1V))], om(T1V))
        pf = rsp_at(p, c2, "e", T1V, NF, PERF, c2.get(FORM), tN)
        im = rsp_at(p, c2, "e", T1V, NF, lambda e: "%s e. _om" % Ie(e), c2.get(INM), tN)
        MO1 = "( KSb ` <. %s , suc %s >. )" % (NF, T1V)
        kr = c2.st("syl2anc", [L2(sN, om(NF)), tN, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (NF, T1V, NF, MO1, NF, NF, MO1, T1V))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (MO1, NF, NF, MO1, T1V))
        moO = c2.st("syl2anc", [c2.st("simpld", [kr], "%s e. %s" % (MO1, NF)), L2(sN, om(NF)), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (MO1, NF, NF, MO1))], om(MO1))
        facts = {"%s e. KEx" % Ae(T1V): c2.st("simp1d", [pf], "%s e. KEx" % Ae(T1V)), om(Qe(T1V)): c2.st("simp2d", [pf], om(Qe(T1V))),
                 KPS(Ae(T1V), "( %s +o %s )" % (Pp, Qe(T1V))): c2.st("simp3d", [pf], KPS(Ae(T1V), "( %s +o %s )" % (Pp, Qe(T1V)))),
                 om(Ie(T1V)): im, om(T1V): tO, om(MO1): moO, "%s e. %s" % (T1V, NF): tN}
        kz = kasm.apply(p, c2, "kmrtz", tinst(KMRTZ_H, {"E": T1V}), tinst(KMRTZ_C, {"E": T1V}), facts)
        ZC2t = "( %s /\\ %s )" % (Z2b(T1V), Z3b(T1V))
        z2 = c2.st("simpld", [c2.st("simp2d", [kz], ZC2t)], Z2b(T1V))
        z3 = c2.st("simprd", [c2.st("simp2d", [kz], ZC2t)], Z3b(T1V))
        RT1 = "( D KMrt %s )" % T1V

        def p37k(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, st: up(p, lab, st, ch3)
            L23 = lambda lab, st: up(p, lab, st, [c2.H, c3.H])
            kN = c3.get("%s e. %s" % (KV, NFM))
            kO = c3.st("syl2anc", [kN, L3(nfmO, om(NFM)), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KV, NFM, NFM, KV))], om(KV))
            GOAL = "%s = %s" % (DM(RTO, KV), DM(RT1, KV))
            # case k e. NF
            cA = Ctx(p, (c3.t, "%s e. %s" % (KV, NF)))
            chA = [c2.H, c3.H, cA.H]
            kA = cA.get("%s e. %s" % (KV, NF))
            mA = rsp_at(p, cA, "t", KV, NF, lambda t: "%s = %s" % (DM(RTO, t), MOTz(t)), up(p, z2O, Z2b(OJ), [c.H] + chA), kA)
            mB = rsp_at(p, cA, "t", KV, NF, lambda t: "%s = %s" % (DM(RT1, t), MOTz(t)), up(p, z2, Z2b(T1V), chA), kA)
            gA = cA.st("eqtr4d", [mA, mB], GOAL)
            iA = p.st("ex", [gA], "( %s -> ( %s e. %s -> %s ) )" % (c3.H, KV, NF, GOAL))
            # case -. k e. NF : k = NF +o j
            cB = Ctx(p, (c3.t, "-. %s e. %s" % (KV, NF)))
            chB = ch3 + [cB.H]
            LB = lambda lab, st: up(p, lab, st, chB)
            nO = LB(sN, om(NF))
            on1 = cB.st("syl", [nO, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (NF, NF))], "%s e. On" % NF)
            on2 = cB.st("syl", [up(p, kO, om(KV), [c3.H, cB.H]), p.st("nnon", [], "( %s e. _om -> %s e. On )" % (KV, KV))], "%s e. On" % KV)
            ss = cB.st("mpbird", [cB.get("-. %s e. %s" % (KV, NF)), cB.st("syl2anc", [on1, on2, p.st("ontri1", [], "( ( %s e. On /\\ %s e. On ) -> ( %s C_ %s <-> -. %s e. %s ) )" % (NF, KV, NF, KV, KV, NF))],
                                                                                  "( %s C_ %s <-> -. %s e. %s )" % (NF, KV, KV, NF))], "%s C_ %s" % (NF, KV))
            EXJ = "E. %s e. _om ( %s +o %s ) = %s" % (JJ, NF, JJ, KV)
            ex = cB.st("mpbid", [ss, cB.st("syl2anc", [nO, up(p, kO, om(KV), [c3.H, cB.H]), p.st("nnawordex", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s C_ %s <-> %s ) )" % (NF, KV, NF, KV, EXJ))],
                                            "( %s C_ %s <-> %s )" % (NF, KV, EXJ))], EXJ)
            cJ = Ctx(p, (cB.t, om(JJ)))
            cE = Ctx(p, (cJ.t, "( %s +o %s ) = %s" % (NF, JJ, KV)))
            chE = chB + [cJ.H, cE.H]
            LE = lambda lab, st: up(p, lab, st, chE)
            jO = up(p, cJ.get(om(JJ)), om(JJ), [cJ.H, cE.H])
            NJ = "( %s +o %s )" % (NF, JJ)
            eqk = cE.get("%s = %s" % (NJ, KV))
            nk = cE.st("eqeltrd", [eqk, up(p, kN, "%s e. %s" % (KV, NFM), [c3.H, cB.H, cJ.H, cE.H])], "%s e. %s" % (NJ, NFM))
            o = p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> %s e. %s ) )" % (JJ, Mm, NF, JJ, Mm, NJ, NFM))
            jM = cE.st("mpbird", [nk, cE.st("syl3anc", [jO, LE(sM, om(Mm)), LE(sN, om(NF)), o], "( %s e. %s <-> %s e. %s )" % (JJ, Mm, NJ, NFM))], "%s e. %s" % (JJ, Mm))
            nA = rsp_at(p, cE, "j", JJ, Mm, lambda j: "%s = ( %s ` %s )" % (DM(RTO, "( %s +o %s )" % (NF, j)), MNRF, j), LE(z3O, Z3b(OJ)), jM)
            nB = rsp_at(p, cE, "j", JJ, Mm, lambda j: "%s = ( %s ` %s )" % (DM(RT1, "( %s +o %s )" % (NF, j)), MNRF, j), up(p, z3, Z3b(T1V), [c2.H, c3.H, cB.H, cJ.H, cE.H]), jM)
            gE = cE.st("eqtr4d", [nA, nB], "%s = %s" % (DM(RTO, NJ), DM(RT1, NJ)))
            gE2, GE2 = rw(p, cE, gE, "%s = %s" % (DM(RTO, NJ), DM(RT1, NJ)), eqk, NJ, KV)
            assert GE2 == GOAL
            im1 = p.st("ex", [gE2], "( %s -> ( %s = %s -> %s ) )" % (cJ.H, NJ, KV, GOAL))
            rl = p.st("rexlimdva", [im1], "( %s -> ( %s -> %s ) )" % (cB.H, EXJ, GOAL))
            gB = cB.st("mpd", [ex, rl], GOAL)
            iB = p.st("ex", [gB], "( %s -> ( -. %s e. %s -> %s ) )" % (c3.H, KV, NF, GOAL))
            g37 = c3.st("pm2.61d", [iA, iB], GOAL)
            kS = c3.st("eleqtrrd", [kN, L3(spm, "%s = %s" % (SPM, NFM))], "%s e. %s" % (KV, SPM))
            return c3.st("eqtrd", [dm_rto(c3, ch3, KV, kS), g37], "%s = %s" % (DM(T0, KV), DM(RT1, KV)))
        return ral_intro(p, c2, "k", KV, NFM, lambda k: "%s = %s" % (DM(T0, k), DM(RT1, k)), p37k)
    q37 = ral_intro(p, c, "t1", T1V, NF, lambda t: "A. k e. %s %s = %s" % (NFM, DM(T0, "k"), DM("( D KMrt %s )" % t, "k")), p37)
    a1 = c.st("3jca", [q8, q9, q35], "( %s /\\ %s /\\ %s )" % (Q8, Q9, Q35))
    a2 = c.st("jca", [q10, q11], "( %s /\\ %s )" % (Q10, Q11))
    a3 = c.st("jca", [q12, q37], "( %s /\\ %s )" % (Q12, Q37))
    c.st("3jca", [a1, a2, a3], KRTEL_C)
    p.done()


if __name__ == "__main__":
    gen_krtel()
    open("k81a.msrc", "w").write("\n".join(kh.L) + "\n")
