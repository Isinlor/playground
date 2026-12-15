#!/usr/bin/env python3
"""Step 4c, M5 (k45, third part): ` kmclmnr ` : minor premise ` J ` of
` df-kmrt ` is closed below ` ( P + n ) + J ` (the parameters, the motives
and the earlier minor premises) when the constructor's type is closed
( k30y's ` kclmnr ` for a mutual block: the lifted fields through ` kmmn ` ,
the induction hypotheses through ` kmihs ` and ` kmclseq ` , the body
through ` kmmnr ` with the owner's motive offset below ` n ` ).
Writes k45c.msrc."""
import kh
from kh import P, D1, D3
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import KPS, up, rw
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC, RS, LIFT, INSL, SPA
from k16d import kps_le_n, elnn_l
from k17c import bdex_at
from k18a import BA, kcltel_at, kclrc_at, kclba_at, kclrs_at, node_split, TELR, cl_eq
from k18b import vx, cl_depth, cl_bv, ex_ba, ex_bv
import k41h as H
from k41h import Pp, NF, Mm, Cs, Fs, Ks, Os, Qe, USp, Cp, Lj, MOFF
from k41a import kmmn_hyp, kmmn_out, Bs
import k41b
import k41d
import k42h
import k42k
import k43b
import k44f
import k44m
import k44s
from k40c import G3, G3R
from k42d import SPKp
from k42c import RPJ
from k44b import NJc
from k45a import cl_inslm, cl_com, ex_com
import k45b
from k45b import I1, KF, KIHS_H, KIHS_C, KCLSEQ_H, KCLSEQ_C, pick
from karith import Arith

grp = k44m.grp
conj_split = k44m.conj_split
J = "J"
F_ = Fs(J)
GC, GCo, OWN = k43b.GC, k43b.GCo, k43b.OWN
FORM, TGF = k42h.FORM, k42h.TGF
QO, MO = Qe(Os(J)), MOFF(Os(J))
KCLMNR_L = ["S e. %s" % D1, "T e. %s" % D3, "D e. _V", "%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Mm, GC, OWN, FORM, TGF, G3R, SPKp, "J e. %s" % Mm, CL(Cs(J), "(/)")]
KCLMNR_H = grp(KCLMNR_L)
KCLMNR_C = "( %s e. KEx /\\ %s )" % (H.MNRk(J), CL(H.MNRk(J), I1))


def gen_kmclmnr():
    p = P("kmclmnr", "Minor premise ` J ` of ` df-kmrt ` is closed below the parameters, the motives and the earlier minor premises when the constructor's type is closed.")
    c = Ctx(p, KCLMNR_H)
    g = c.get
    sP, sNF, sM, jM, clC = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("%s e. _om" % Mm), g("J e. %s" % Mm), g(CL(Cs(J), "(/)"))
    gcj = rsp_at(p, c, "j'", J, Mm, GCo, g(GC), jM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), F_))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % F_)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), QO)))
    sK, kpC, spBJ = c.st("simp1d", [g2], "%s e. _om" % Ks(J)), c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), QO))
    jo = elnn_l(p, c, J, jM, Mm, sM)
    own = rsp_at(p, c, "o", J, Mm, lambda o: "%s e. %s" % (Os(o), NF), g(OWN), jM)
    A_, Q_ = k42h.Dq["A"], k42h.Dq["Q"]
    bd = lambda v: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (A_(v), Q_(v), KPS(A_(v), "( %s +o %s )" % (Pp, Q_(v))))
    assert Q_(Os(J)) == QO
    sQ = c.st("simp2d", [rsp_at(p, c, "e", Os(J), NF, bd, g(FORM), own)], "%s e. _om" % QO)
    KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (MO, NF, NF, MO, Os(J))
    moN = c.st("simpld", [c.st("syl2anc", [sNF, own, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (NF, Os(J), NF, KR))], KR)], "%s e. %s" % (MO, NF))
    moO = elnn_l(p, c, MO, moN, NF, sNF)
    # the lifted fields ( kmmn )
    fm = {"%s e. _om" % QO: sQ, "J e. _om": jo, "%s e. KEx" % Cs(J): sC, "%s e. _om" % F_: sF, "%s e. _om" % Ks(J): sK, KPS(Cs(J), NJc): kpC, SPA(Bs(J), QO): spBJ}
    assert NJc == "( %s +o %s )" % (Pp, F_)
    km = kasm.apply(p, c, "kmmn", kmmn_hyp(J), kmmn_out(J), fm)
    O1, O2, O3 = conj_split(kmmn_out(J))
    L_ = Lj(J)
    BL = BD(L_, F_)
    o1 = c.st("simp1d", [km], O1)
    ljK, kpL = c.st("simpld", [o1], "%s e. KEx" % L_), c.st("simprd", [o1], KPS(L_, F_))
    IT2 = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (BL, o, BL, o, LIFT(INSL("( %s KAg %s )" % (Bs(J), o), USp), "( %s +o %s )" % (NF, J), F_))
    assert conj_split(O2)[1] == "A. o e. %s %s" % (QO, IT2("o"))
    sp0 = c.st("simprd", [c.st("simp2d", [km], O2)], "A. o e. %s %s" % (QO, IT2("o")))
    A3 = lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (BL, o)
    spa = c.st("syl", [sp0, p.st("ralimi", [p.st("simpl", [], "( %s -> %s )" % (IT2("o"), A3("o")))], "( A. o e. %s %s -> %s )" % (QO, IT2("o"), SPA(BL, QO)))], SPA(BL, QO))
    A = Arith(p, c, {Pp: sP, NF: sNF, QO: sQ, J: jo, F_: sF, MO: moO})
    z0 = A.mem("(/)")
    kpCP = kps_le_n(p, c, Cs(J), Pp, NJc, None, None, A.le(Pp, NJc), kpC)
    di = k44f.kdminsl_m(p, c, Cs(J), sC, Pp, sP, kpCP)
    clCp = cl_inslm(p, c, Cs(J), sC, "(/)", z0, clC)
    assert Cp(J) == INSL(Cs(J), USp)
    bcK = bdex_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"])
    clbd = c.st("syl3anc", [di["K"], c.st("jca", [sP, di["kps"]], "( %s e. _om /\\ %s )" % (Pp, KPS(Cp(J), Pp))), clCp,
                            p.st("kclbd", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ %s ) /\\ %s ) -> %s )" % (Cp(J), Pp, KPS(Cp(J), Pp), CL(Cp(J), "(/)"), CL(BD(Cp(J), Pp), Pp)))], CL(BD(Cp(J), Pp), Pp))
    NJ2 = "( %s +o %s )" % (NF, J)
    assert L_ == LIFT(BD(Cp(J), Pp), NJ2, "(/)")
    SJP = "( %s +o %s )" % (NJ2, Pp)
    cll = c.st("syl3anc", [c.st("jca", [bcK, A.mem(NJ2)], "( %s e. KEx /\\ %s e. _om )" % (BD(Cp(J), Pp), NJ2)), c.st("jca", [z0, sP], "( (/) e. _om /\\ %s e. _om )" % Pp), clbd,
                           p.st("kcllift", [], "( ( ( %s e. KEx /\\ %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (BD(Cp(J), Pp), NJ2, Pp, CL(BD(Cp(J), Pp), Pp), CL(L_, SJP)))], CL(L_, SJP))
    clL = cl_depth(p, c, L_, SJP, I1, A.eq(SJP, I1), cll)
    iL = A.mem(I1)
    tv = c.st("mpbid", [clL, kcltel_at(p, c, L_, ljK, F_, sF, kpL, I1, iL)], TELR(L_, I1, F_))
    DMS = "A. o e. %s %s" % (F_, CL(DM(L_, "o"), "( %s +o o )" % I1))
    dms = c.st("simpld", [tv], DMS)
    K = KF
    clB = c.st("simprd", [tv], CL(BL, K))
    kK = A.mem(K)
    # the induction hypotheses: expressions, closed below the fields and the earlier ones ( kmihs )
    tok = set(tstr(c.t).split()) | set(tstr(KIHS_H).split()) | set(KIHS_C.split())
    g3v, va, vb = pick(tok, 3)
    g3 = k44s.g3_from_gc2(p, c, g(GC), g3v)
    MKCK = lambda e, r: "( -. %s -> ( %s e. KEx /\\ %s ) )" % (H.NOREC(J, e), H.IHm(J, e, r), CL(H.IHm(J, e, r), "( %s +o %s )" % (K, r)))

    def pe(c2):
        ch2 = [c.H, c2.H]
        aF = c2.get("%s e. %s" % (va, F_))

        def pr(c3):
            ch3 = ch2 + [c3.H]
            bO = c3.get("%s e. _om" % vb)
            c4 = Ctx(p, (c3.t, "-. %s" % H.NOREC(J, va)))
            ch4 = ch3 + [c4.H]
            L4 = lambda lab, st: up(p, lab, st, ch4)
            aF4 = up(p, aF, "%s e. %s" % (va, F_), [c2.H, c3.H, c4.H])
            b4 = {"J e. _om": L4(jo, "J e. _om"), "%s e. KEx" % Cs(J): L4(sC, "%s e. KEx" % Cs(J)), KPS(Cs(J), NJc): L4(kpC, KPS(Cs(J), NJc)), "%s e. _om" % F_: L4(sF, "%s e. _om" % F_),
                  "%s e. %s" % (va, F_): aF4}
            kr = kasm.apply(p, c4, "kmnrrp", tinst(k42k.KNRRP_H, {"K": va}), tsub(k42k.KNRRP_C, {"K": va}), b4)
            aR = c4.st("mpd", [c4.get("-. %s" % H.NOREC(J, va)), kr], "%s e. %s" % (va, RPJ))
            dma = rsp_at(p, c4, "o", va, F_, lambda o: CL(DM(L_, o), "( %s +o %s )" % (I1, o)), L4(dms, DMS), aF4)
            mI = {"K": va, "R": vb}
            assert H.DML(J, va) == DM(L_, va)
            fx = {"%s e. %s" % (va, RPJ): aR, "%s e. %s" % (va, F_): aF4, "%s e. _om" % vb: up(p, bO, "%s e. _om" % vb, [c3.H, c4.H]), CL(H.DML(J, va), "( %s +o %s )" % (I1, va)): dma,
                  G3: L4(g3, G3), "%s e. KEx" % Cs(J): L4(sC, "%s e. KEx" % Cs(J)), KPS(Cs(J), NJc): L4(kpC, KPS(Cs(J), NJc))}
            ks = kasm.apply(p, c4, "kmihs", tinst(KIHS_H, mI), tsub(KIHS_C, mI), fx)
            KE = conj_split(tsub(KIHS_C, mI))[0]
            ke = c4.st("simpld", [ks], KE)
            e1 = c4.st("simp1d", [ke], conj_split(KE)[0])
            ihK = c4.st("simp1d", [e1], "%s e. KEx" % H.IHm(J, va, vb))
            ihC = c4.st("simprd", [ks], CL(H.IHm(J, va, vb), "( %s +o %s )" % (K, vb)))
            r = c4.st("jca", [ihK, ihC], "( %s e. KEx /\\ %s )" % (H.IHm(J, va, vb), CL(H.IHm(J, va, vb), "( %s +o %s )" % (K, vb))))
            return p.st("ex", [r], "( %s -> %s )" % (c3.H, MKCK(va, vb)))
        return ral_intro(p, c2, "r", vb, "_om", lambda r: MKCK(va, r), pr)
    mkc = ral_intro(p, c, "e", va, F_, lambda e: "A. r e. _om %s" % MKCK(e, "r"), pe)
    MKCF = "A. e e. %s A. r e. _om %s" % (F_, MKCK("e", "r"))
    assert MKCF == tsub(k45b.MKC(F_), {"X": K})
    # the chain is closed ( kmclseq )
    CHJ, NRJ, RESJ = H.CHJ(J), H.NRJ(J), H.RESJ(J)
    mX = {"X": K, "N": F_}
    sMN = c.st("sylc", [c.st("syl", [sNF, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NF, NF))], "Ord %s" % NF), moN, p.st("ordsucss", [], "( Ord %s -> ( %s e. %s -> suc %s C_ %s ) )" % (NF, MO, NF, MO, NF))], "suc %s C_ %s" % (MO, NF))
    z1 = c.st("syl", [c.st("syl", [moO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (MO, MO))], "Ord %s" % MO), p.st("0elsuc", [], "( Ord %s -> (/) e. suc %s )" % (MO, MO))], "(/) e. suc %s" % MO)
    z0K = c.st("sseldd", [A.le(NF, K), c.st("sseldd", [sMN, z1], "(/) e. %s" % NF)], "(/) e. %s" % K)
    ccq = kasm.apply(p, c, "kmclseq", tinst(KCLSEQ_H, mX), tsub(KCLSEQ_C, mX), {"%s e. _om" % K: kK, "(/) e. %s" % K: z0K, "%s e. _om" % F_: sF, MKCF: mkc})
    assert tsub(KCLSEQ_C, mX) == CL(CHJ, K)
    # kmmnr
    MKb = lambda e, r: "( -. %s -> %s e. KEx )" % (H.NOREC(J, e), H.IHm(J, e, r))
    im = p.st("imim2i", [p.st("simpl", [], "( ( %s e. KEx /\\ %s ) -> %s e. KEx )" % (H.IHm(J, "e", "r"), CL(H.IHm(J, "e", "r"), "( %s +o r )" % K), H.IHm(J, "e", "r")))],
               "( %s -> %s )" % (MKCK("e", "r"), MKb("e", "r")))
    mk = c.st("syl", [mkc, p.st("ralimi", [p.st("ralimi", [im], "( A. r e. _om %s -> A. r e. _om %s )" % (MKCK("e", "r"), MKb("e", "r")))], "( %s -> %s )" % (MKCF, k41b.MK(F_)))], k41b.MK(F_))
    fk = dict(fm)
    fk[k41b.MK(F_)] = mk
    fk["%s e. _om" % MO] = moO
    kmr = kasm.apply(p, c, "kmmnr", k41d.KMNR_H, k41d.KMNR_C, fk)
    RC1 = k41d.RC1
    M1, M2, _M3 = conj_split(k41d.KMNR_C)
    m1, m2 = c.st("simp1d", [kmr], M1), c.st("simp2d", [kmr], M2)
    nrO, chK, kpCH = c.st("simp1d", [m1], "%s e. _om" % NRJ), c.st("simp2d", [m1], "%s e. KEx" % CHJ), c.st("simp3d", [m1], KPS(CHJ, NRJ))
    resK, rc1K, mnK = c.st("simp1d", [m2], "%s e. KEx" % RESJ), c.st("simp2d", [m2], "%s e. KEx" % RC1), c.st("simp3d", [m2], "%s e. KEx" % H.MNRk(J))
    A.labs[NRJ] = nrO
    # the chain's binder types
    tch = c.st("mpbid", [ccq, kcltel_at(p, c, CHJ, chK, NRJ, nrO, kpCH, K, kK)], TELR(CHJ, K, NRJ))
    DMC = "A. o e. %s %s" % (NRJ, CL(DM(CHJ, "o"), "( %s +o o )" % K))
    dmc = c.st("simpld", [tch], DMC)
    # the body: the owner's motive at the codomain's arguments and at the constructor applied to the fields
    KN = "( %s +o %s )" % (K, NRJ)
    kKN = A.mem(KN)
    bLK = bdex_at(p, c, L_, ljK, F_, sF, kpL)
    X1 = LIFT(BL, NRJ, "(/)")
    x1K = c.st("syl3anc", [bLK, nrO, z0, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (BL, NRJ, X1))], "%s e. KEx" % X1)
    cx0 = c.st("syl3anc", [c.st("jca", [bLK, nrO], "( %s e. KEx /\\ %s e. _om )" % (BL, NRJ)), c.st("jca", [z0, kK], "( (/) e. _om /\\ %s e. _om )" % K), clB,
                           p.st("kcllift", [], "( ( ( %s e. KEx /\\ %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (BL, NRJ, K, CL(BL, K), CL(X1, "( %s +o %s )" % (NRJ, K))))],
               CL(X1, "( %s +o %s )" % (NRJ, K)))
    cx1 = cl_depth(p, c, X1, "( %s +o %s )" % (NRJ, K), KN, A.eq("( %s +o %s )" % (NRJ, K), KN), cx0)
    LQ = lambda x: LIFT(x, NRJ, "(/)")
    SPC = "( A. o e. %s ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s ) /\\ ( %s KSp %s ) = %s )" % (QO, X1, X1, LQ("( %s KAg o )" % BL), X1, QO, LQ("( %s KSp %s )" % (BL, QO)))
    sp = c.st("simpld", [c.st("syl2anc", [c.st("jca", [nrO, z0], "( %s e. _om /\\ (/) e. _om )" % NRJ), c.st("3jca", [bLK, sQ, spa], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BL, QO, SPA(BL, QO))),
                                          p.st("kspls", [], "( ( ( %s e. _om /\\ (/) e. _om ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (NRJ, BL, QO, SPA(BL, QO), SPC))], SPC)],
                  "A. o e. %s ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s )" % (QO, X1, X1, LQ("( %s KAg o )" % BL)))
    B3 = "( 1st ` ( %s KSp o ) ) = 3o" % X1
    BG = "( %s KAg o ) = %s" % (X1, LQ("( %s KAg o )" % BL))
    spX = c.st("syl", [sp, p.st("ralimi", [p.st("simpl", [], "( ( %s /\\ %s ) -> %s )" % (B3, BG, B3))], "( A. o e. %s ( %s /\\ %s ) -> %s )" % (QO, B3, BG, SPA(X1, QO)))], SPA(X1, QO))
    HD0 = "( ( %s +o %s ) +o %s )" % (F_, J, NRJ)
    HDn = "( %s +o %s )" % (HD0, MO)
    hd = "<. (/) , %s >." % HDn
    hd0 = A.mem(HD0)
    ho = c.st("mpbid", [moN, c.st("syl3anc", [moO, sNF, hd0, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (MO, NF, HD0, MO, NF, HD0, MO, HD0, NF))],
                                    "( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) )" % (MO, NF, HD0, MO, HD0, NF))], "%s e. ( %s +o %s )" % (HDn, HD0, NF))
    hlt = c.st("sseldd", [A.le("( %s +o %s )" % (HD0, NF), KN), ho], "%s e. %s" % (HDn, KN))
    crs = kclrs_at(p, c, X1, x1K, QO, sQ, spX, hd, ex_bv(p, c, HDn, A.mem(HDn)), KN, kKN, cx1, cl_bv(p, c, HDn, KN, hlt, kKN))
    ICp = "<. 2o , <. %s , %s >. >." % (Ks(J), USp)
    kcK = ex_com(p, c, Ks(J), sK)
    S1 = "( ( ( %s +o %s ) +o %s ) +o %s )" % (F_, J, NF, NRJ)
    in1 = kclba_at(p, c, ICp, kcK, Pp, sP, S1, A.mem(S1), KN, kKN, cl_com(p, c, Ks(J), KN, kKN), A.le("( %s +o %s )" % (S1, Pp), KN))
    B1 = BA(ICp, Pp, S1)
    in2 = kclba_at(p, c, B1, ex_ba(p, c, ICp, kcK, Pp, sP, S1, A.mem(S1)), F_, sF, NRJ, nrO, KN, kKN, in1, A.le("( %s +o %s )" % (NRJ, F_), KN))
    MAJ = BA(B1, F_, NRJ)
    RSX = RS(X1, QO, hd)
    assert RESJ == "<. 3o , <. %s , %s >. >." % (RSX, MAJ), RESJ[:200]
    cres = c.st("mpbird", [c.st("jca", [crs, in2], "( %s /\\ %s )" % (CL(RSX, KN), CL(MAJ, KN))), node_split(p, c, "3o", RSX, MAJ, KN, kKN, vx(p, RSX), vx(p, MAJ))], CL(RESJ, KN))
    # assemble
    assert RC1 == RC(CHJ, NRJ, RESJ) and H.MNRk(J) == RC(L_, F_, RC1)
    r1 = kclrc_at(p, c, CHJ, chK, NRJ, nrO, kpCH, RESJ, resK, K, kK)
    crc1 = c.st("mpbird", [c.st("jca", [dmc, cres], "( %s /\\ %s )" % (DMC, CL(RESJ, KN))), r1], CL(RC1, K))
    r2 = kclrc_at(p, c, L_, ljK, F_, sF, kpL, RC1, rc1K, I1, iL)
    cm = c.st("mpbird", [c.st("jca", [dms, crc1], "( %s /\\ %s )" % (DMS, CL(RC1, K))), r2], CL(H.MNRk(J), I1))
    c.st("jca", [mnK, cm], KCLMNR_C)
    p.done()


if __name__ == "__main__":
    gen_kmclmnr()
    open("k45c.msrc", "w").write("\n".join(kh.L) + "\n")
