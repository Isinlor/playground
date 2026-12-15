#!/usr/bin/env python3
"""Step 4c, M5 (k46, first part): the names of a mutual block's minor
premises and recursor types ( k31b for a mutual block).  ` kmnmih ` : an
induction hypothesis of a recursive field in minor premise ` J ` of
` df-kmrt ` mentions only the names of the field's domain ( k41c's
` kmihex ` ); ` kmihn ` : the same from the block's shape ( k42k's
` kmihk ` ); ` kmnmseq ` : the chain of induction hypotheses; ` kmnmmnr ` :
minor premise ` J ` mentions only the names of the constructor's type and
the constructor's name; ` kmnmmt ` : the motive type of former ` E ` , only
the names of the former's type and the former's name; ` kmnmrtg ` : a
recursor type with motive types ` ( H ` k ) ` and minor premises
` ( G ` k ) ` ; ` kmnmrtr ` : at ` MTF ` , ` MNRF ` .  Writes k46a.msrc."""
import inspect
import kh
from kh import P, D1, D3
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import KPS, up, trep, rw
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC, RS, LIFT, INSL, SPA
from k16d import kps_le_n, elnn_l
from k17c import bdex_at
from k18a import BA
from k18b import vx, ex_ba, ex_bv
from k19a import NM, NMv, PM, nm_eq, nm_split, knmtel_at, knmrc_at, knmba_at, knmrs_at, NTELR
from k19b import nm_lift, nm_bv
import k31b
import k41b
import k41c
import k41d
import k41h as H
from k41h import Pp, NF, Mm, Cs, Fs, Ks, Os, Qe, USp, Cp, Lj, MOFF, SB
from k41a import kmmn_hyp, kmmn_out, Bs
from k41e import KMIDX_H, kmidx_out, IDXp, A1p, KBA, LA, ICs, QNM, MAJs, SQM, HDM, BAQ, BODYs, PMB, Is, As, Qq, NFM, MTp, MAJ2s, SVL, VLs, QE, LM
from k41f import RTGm, MOTH, CHG, NRm, NQ, MQ, A1z, HM, GM, GG, GH, KMRTGSH_H, KMRTGSH_C, R1, R2, R3, R4
import k41g
import k42h
import k42k
import k43b
import k44f
import k44m
import k44s
import k45b
import k45d
from k40c import G3, G3R
from k42d import SPKp
from k42c import RPJ
from k42g import NYKK
from k44b import NJc
from k45a import us_lwm, vxm, ex_com, KLO
from k45b import pick
from karith import Arith

grp, conj_split = k44m.grp, k44m.conj_split
J = "J"
F_ = Fs(J)
MS = "M e. %s" % PM


def nm_inslm(p, c, E, El, M, Ml, nE):
    """( H -> NM(INSL(E, USp), M) ) from NM(E, M) at the block's levels"""
    e = c.st("syl2anc", [c.st("jca", [us_lwm(p, c), Ml], "( %s e. ( LW ^m _om ) /\\ %s e. %s )" % (USp, M, PM)), El,
                         p.st("knminsl", [], "( ( ( %s e. ( LW ^m _om ) /\\ %s e. %s ) /\\ %s e. KEx ) -> %s = %s )" % (USp, M, PM, E, NMv(INSL(E, USp), M), NMv(E, M)))],
             "%s = %s" % (NMv(INSL(E, USp), M), NMv(E, M)))
    return c.st("mpbird", [nE, c.st("eqeq1d", [e], "( %s <-> %s )" % (NM(INSL(E, USp), M), NM(E, M)))], NM(INSL(E, USp), M))


def nm_com(p, c, C_, M, Ml, inl):
    """( H -> NM(<. 2o , <. C , USp >. >., M) ) from ( H -> C e. M )"""
    X = "<. 2o , <. %s , %s >. >." % (C_, USp)
    IF = "if ( %s e. %s , 1o , (/) )" % (C_, M)
    a = c.st("syl", [Ml, p.st("knmcv", [vx(p, C_), vxm(p, USp)], "( %s e. %s -> %s = %s )" % (M, PM, NMv(X, M), IF))], "%s = %s" % (NMv(X, M), IF))
    b = c.st("syl", [inl, p.st("iftrue", [], "( %s e. %s -> %s = 1o )" % (C_, M, IF))], "%s = 1o" % IF)
    return c.st("eqtrd", [a, b], NM(X, M))


# ------------------------------------------------------------------ kmnmih
DMLE, IHE, BKE, NYE = k41c.DMLE, k41c.IHE, k41c.BKE, k41c.NYE
KMNMIH_H = (k41c.KIHEX_H, (MS, NM(DMLE, "M")))
KMNMIH_C = NM(IHE, "M")
assert "M" not in set(tstr(k41c.KIHEX_H).split()) | set(IHE.split())


def _tail_kmnmih(p, c, v):
    g = c.get
    sMM, nD = g(MS), g(NM(DMLE, "M"))
    sN, sQ, z0 = v["sN"], v["sQ"], v["z0"]
    LS = "( %s +o R )" % SB(F_, "E")
    assert BKE == LIFT(DMLE, LS, "(/)")
    nB = nm_lift(p, c, DMLE, v["dK"], LS, v["lso"], "(/)", z0, "M", sMM, nD)
    bkK, kpB, bdK, spB, codN, CODN = v["bkK"], v["kpB"], v["bdK"], v["spB"], v["codN"], v["CODN"]
    tel = c.st("mpbid", [nB, knmtel_at(p, c, BKE, bkK, "N", sN, kpB, "M", sMM)], NTELR(BKE, "M", "N"))
    DMS = "A. o e. N %s" % NM(DM(BKE, "o"), "M")
    dms = c.st("simpld", [tel], DMS)
    nb = c.st("simprd", [tel], NM(BD(BKE, "N"), "M"))
    HD = v["HD"]
    nrs = knmrs_at(p, c, BD(BKE, "N"), bdK, k41c.Qq, sQ, spB, "<. (/) , %s >." % HD, v["hdK"], "M", sMM, nb, nm_bv(p, c, HD, "M", sMM))
    FLX = "<. (/) , %s >." % v["FL"]
    RSN, BAN = v["RSN"], v["BAN"]
    assert BAN == BA(FLX, "N", "(/)")
    nba = knmba_at(p, c, FLX, v["flK"], "N", sN, "(/)", z0, "M", sMM, nm_bv(p, c, v["FL"], "M", sMM))
    ncod = c.st("mpbird", [c.st("jca", [nrs, nba], "( %s /\\ %s )" % (NM(RSN, "M"), NM(BAN, "M"))), nm_split(p, c, "3o", RSN, BAN, "M", sMM, vx(p, RSN), vx(p, BAN))], NM(CODN, "M"))
    IHN = RC(BKE, "N", CODN)
    rc = knmrc_at(p, c, BKE, bkK, "N", sN, kpB, CODN, codN, "M", sMM)
    nn = c.st("mpbird", [c.st("jca", [dms, ncod], "( %s /\\ %s )" % (DMS, NM(CODN, "M"))), rc], NM(IHN, "M"))
    assert trep(IHE, NYE, "N") == IHN
    ie = c.st("syl", [v["nye"], p.st("!cong", [], "( %s = N -> %s = %s )" % (NYE, IHE, IHN))], "%s = %s" % (IHE, IHN))
    c.st("mpbird", [nn, nm_eq(p, c, ie, IHE, IHN, "M")], KMNMIH_C)


def gen_kmnmih():
    src = inspect.getsource(k41c.gen_kmihex)
    src = src.replace("def gen_kmihex():", "def gen_kmnmih():", 1)
    a = src[src.index('    p = P("kmihex"'):src.index("    c = Ctx(p, KIHEX_H)")]
    src = src.replace(a, '    p = P("kmnmih", "The induction hypothesis of a recursive field ` E ` in minor premise ` J ` of ` df-kmrt ` mentions only the names that the field\'s domain mentions.")\n', 1)
    src = src.replace("    c = Ctx(p, KIHEX_H)", "    c = Ctx(p, KMNMIH_H)", 1)
    i = src.rindex("    p.done()")
    src = src[:i] + "    _tail_kmnmih(p, c, locals())\n" + src[i:]
    ns = dict(vars(k41c))
    ns.update({"KMNMIH_H": KMNMIH_H, "_tail_kmnmih": _tail_kmnmih})
    exec(src, ns)
    ns["gen_kmnmih"]()


# ------------------------------------------------------------------ kmihn
KIHN_L = [l for l in k45b.KIHS_L if not l.startswith("( ( KCl ")] + [MS, NM(H.DML(J, "K"), "M")]
assert len(KIHN_L) == len(k45b.KIHS_L) + 1
KIHN_H = grp(KIHN_L)
KIHN_C = "( %s /\\ %s )" % (tsub(k41c.KIHEX_C, {"E": "K", "N": NYKK}), NM(H.IHm(J, "K", "R"), "M"))


def gen_kmihn():
    src = k45b._src_kmihs()
    src = src.replace("def gen_kmihs():", "def gen_kmihn():", 1)
    a = src[src.index('    p = P("kmihs"'):src.index("    c = Ctx(p, KIHS_H)")]
    src = src.replace(a, '    p = P("kmihn", "The induction hypothesis of recursive field ` K ` of constructor ` J ` in a minor premise of ` df-kmrt ` is an expression of ` kmihex ` \'s shape that mentions only the names of the field\'s domain, from the shape of the block.")\n', 1)
    old = '''    mnN, MNN = rw(p, c, c.st("simpld", [smk], "%s e. %s" % (MOK, NF)), "%s e. %s" % (MOK, NF), tgr, TGK_, TGNK)
    _f2 = dict(facts)
    _f2["%s e. _om" % Pp] = sP
    _f2[MNN] = mnN
    _cl = kasm.apply(p, c, "kmclih", tinst(KCLIH_H, mE), tsub(KCLIH_C, mE), _f2)
    c.st("jca", [ke, _cl], KIHS_C)
'''
    assert src.count(old) == 1
    src = src.replace(old, '''    _cl = kasm.apply(p, c, "kmnmih", tinst(KMNMIH_H, mE), tsub(KMNMIH_C, mE), dict(facts))
    c.st("jca", [ke, _cl], KIHN_C)
''', 1)
    src = src.replace("    c = Ctx(p, KIHS_H)", "    c = Ctx(p, KIHN_H)", 1)
    ns = dict(vars(k42k))
    ns.update({"KMNMIH_H": KMNMIH_H, "KMNMIH_C": KMNMIH_C, "KIHN_C": KIHN_C, "KIHN_H": KIHN_H, "_q_at": k45b._q_at, "tg_in": k42h.tg_in})
    exec(src, ns)
    ns["gen_kmihn"]()


# ------------------------------------------------------------------ kmnmseq
MKNb = lambda e, r: "( -. %s -> ( %s e. KEx /\\ %s ) )" % (H.NOREC(J, e), H.IHm(J, e, r), NM(H.IHm(J, e, r), "M"))
MKN = lambda m: "A. e e. %s A. r e. _om %s" % (m, MKNb("e", "r"))
PHN = lambda m: "( %s -> ( %s -> %s ) )" % (MS, MKN(m), NM(H.CHF(J, m), "M"))
KMNMSEQ_H = (MS, ("N e. _om", MKN("N")))
KMNMSEQ_C = NM(H.CHF(J, "N"), "M")
assert "M" not in H.IHm(J, "e", "r").split() and "M" not in H.SQF(J, "n").split()


def gen_kmnmseq():
    src = inspect.getsource(k31b.gen_knmseq)
    src = src.replace("def gen_knmseq():", "def gen_kmnmseq():", 1)
    R = [('p = P("knmseq", "The chain of induction hypotheses of minor premise ` J ` after', 'p = P("kmnmseq", "The chain of induction hypotheses of minor premise ` J ` of ` df-kmrt ` after', 1),
         ('p.st("kseqf", []', 'p.st("kmseqf", []', 1), ('p.st("kseqfs", []', 'p.st("kmseqfs", []', 1), ("KNMSEQ_H", "KMNMSEQ_H", 1), ("KNMSEQ_C", "KMNMSEQ_C", 2)]
    for old, new, n in R:
        assert src.count(old) == n, (old[:60], src.count(old))
        src = src.replace(old, new)
    assert '"kseqf' not in src
    ns = dict(vars(k31b))
    ns.update(P=P, H=H, k27a=k41b, SQF=H.SQF, CHF=H.CHF, RR=H.RR, NOREC=H.NOREC, IHm=H.IHm, PIN=H.PIN, B0=H.B0, S0=H.S0, SEQF=H.SEQF, XK=k41b.XK,
              MKNb=MKNb, MKN=MKN, PHN=PHN, KMNMSEQ_H=KMNMSEQ_H, KMNMSEQ_C=KMNMSEQ_C, MS=MS, J=J)
    exec(src, ns)
    ns["gen_kmnmseq"]()


# ------------------------------------------------------------------ kmnmmnr
GC, GCo, OWN = k43b.GC, k43b.GCo, k43b.OWN
FORM, TGF = k42h.FORM, k42h.TGF
QO, MO = Qe(Os(J)), MOFF(Os(J))
KMNMMNR_L = ["S e. %s" % D1, "T e. %s" % D3, "D e. _V", "%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Mm, GC, OWN, FORM, TGF, G3R, SPKp, "J e. %s" % Mm, MS, NM(Cs(J), "M"), "%s e. M" % Ks(J)]
KMNMMNR_H = grp(KMNMMNR_L)
KMNMMNR_C = "( %s e. KEx /\\ %s )" % (H.MNRk(J), NM(H.MNRk(J), "M"))


def gen_kmnmmnr():
    p = P("kmnmmnr", "Minor premise ` J ` of ` df-kmrt ` is an expression that mentions only the names of the constructor's type and the constructor's name.")
    c = Ctx(p, KMNMMNR_H)
    g = c.get
    sP, sNF, sM, jM, sMM, nC, kM = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("%s e. _om" % Mm), g("J e. %s" % Mm), g(MS), g(NM(Cs(J), "M")), g("%s e. M" % Ks(J))
    gcj = rsp_at(p, c, "j'", J, Mm, GCo, g(GC), jM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), F_))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % F_)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), QO)))
    sK, kpC, spBJ = c.st("simp1d", [g2], "%s e. _om" % Ks(J)), c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), QO))
    jo = elnn_l(p, c, J, jM, Mm, sM)
    own = rsp_at(p, c, "o", J, Mm, lambda o: "%s e. %s" % (Os(o), NF), g(OWN), jM)
    sQ = c.st("simp2d", [rsp_at(p, c, "e", Os(J), NF, k45d.BDF, g(FORM), own)], "%s e. _om" % QO)
    KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (MO, NF, NF, MO, Os(J))
    moN = c.st("simpld", [c.st("syl2anc", [sNF, own, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (NF, Os(J), NF, KR))], KR)], "%s e. %s" % (MO, NF))
    moO = elnn_l(p, c, MO, moN, NF, sNF)
    fm = {"%s e. _om" % QO: sQ, "J e. _om": jo, "%s e. KEx" % Cs(J): sC, "%s e. _om" % F_: sF, "%s e. _om" % Ks(J): sK, KPS(Cs(J), NJc): kpC, SPA(Bs(J), QO): spBJ}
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
    nCp = nm_inslm(p, c, Cs(J), sC, "M", sMM, nC)
    nbd = c.st("simprd", [c.st("mpbid", [nCp, knmtel_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"], "M", sMM)], NTELR(Cp(J), "M", Pp))], NM(BD(Cp(J), Pp), "M"))
    bcK = bdex_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"])
    NJ2 = "( %s +o %s )" % (NF, J)
    assert L_ == LIFT(BD(Cp(J), Pp), NJ2, "(/)")
    nL = nm_lift(p, c, BD(Cp(J), Pp), bcK, NJ2, A.mem(NJ2), "(/)", z0, "M", sMM, nbd)
    tv = c.st("mpbid", [nL, knmtel_at(p, c, L_, ljK, F_, sF, kpL, "M", sMM)], NTELR(L_, "M", F_))
    DMS = "A. o e. %s %s" % (F_, NM(DM(L_, "o"), "M"))
    dms = c.st("simpld", [tv], DMS)
    nB = c.st("simprd", [tv], NM(BL, "M"))
    tok = set(tstr(c.t).split()) | set(tstr(KIHN_H).split()) | set(KIHN_C.split())
    g3v, va, vb = pick(tok, 3)
    g3 = k44s.g3_from_gc2(p, c, g(GC), g3v)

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
            dma = rsp_at(p, c4, "o", va, F_, lambda o: NM(DM(L_, o), "M"), L4(dms, DMS), aF4)
            mI = {"K": va, "R": vb}
            fx = {"%s e. %s" % (va, RPJ): aR, "%s e. %s" % (va, F_): aF4, "%s e. _om" % vb: up(p, bO, "%s e. _om" % vb, [c3.H, c4.H]), NM(H.DML(J, va), "M"): dma,
                  G3: L4(g3, G3), "%s e. KEx" % Cs(J): L4(sC, "%s e. KEx" % Cs(J)), KPS(Cs(J), NJc): L4(kpC, KPS(Cs(J), NJc))}
            ks = kasm.apply(p, c4, "kmihn", tinst(KIHN_H, mI), tsub(KIHN_C, mI), fx)
            KE = conj_split(tsub(KIHN_C, mI))[0]
            ke = c4.st("simpld", [ks], KE)
            e1 = c4.st("simp1d", [ke], conj_split(KE)[0])
            ihK = c4.st("simp1d", [e1], "%s e. KEx" % H.IHm(J, va, vb))
            ihN = c4.st("simprd", [ks], NM(H.IHm(J, va, vb), "M"))
            r = c4.st("jca", [ihK, ihN], "( %s e. KEx /\\ %s )" % (H.IHm(J, va, vb), NM(H.IHm(J, va, vb), "M")))
            return p.st("ex", [r], "( %s -> %s )" % (c3.H, MKNb(va, vb)))
        return ral_intro(p, c2, "r", vb, "_om", lambda r: MKNb(va, r), pr)
    mkc = ral_intro(p, c, "e", va, F_, lambda e: "A. r e. _om %s" % MKNb(e, "r"), pe)
    MKF = MKN(F_)
    CHJ, NRJ, RESJ = H.CHJ(J), H.NRJ(J), H.RESJ(J)
    nsq = kasm.apply(p, c, "kmnmseq", tinst(KMNMSEQ_H, {"N": F_}), tsub(KMNMSEQ_C, {"N": F_}), {"%s e. _om" % F_: sF, MKF: mkc})
    MKb = lambda e, r: "( -. %s -> %s e. KEx )" % (H.NOREC(J, e), H.IHm(J, e, r))
    im = p.st("imim2i", [p.st("simpl", [], "( ( %s e. KEx /\\ %s ) -> %s e. KEx )" % (H.IHm(J, "e", "r"), NM(H.IHm(J, "e", "r"), "M"), H.IHm(J, "e", "r")))],
               "( %s -> %s )" % (MKNb("e", "r"), MKb("e", "r")))
    mk = c.st("syl", [mkc, p.st("ralimi", [p.st("ralimi", [im], "( A. r e. _om %s -> A. r e. _om %s )" % (MKNb("e", "r"), MKb("e", "r")))], "( %s -> %s )" % (MKF, k41b.MK(F_)))], k41b.MK(F_))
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
    tch = c.st("mpbid", [nsq, knmtel_at(p, c, CHJ, chK, NRJ, nrO, kpCH, "M", sMM)], NTELR(CHJ, "M", NRJ))
    DMC = "A. o e. %s %s" % (NRJ, NM(DM(CHJ, "o"), "M"))
    dmc = c.st("simpld", [tch], DMC)
    bLK = bdex_at(p, c, L_, ljK, F_, sF, kpL)
    X1 = LIFT(BL, NRJ, "(/)")
    x1K = c.st("syl3anc", [bLK, nrO, z0, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (BL, NRJ, X1))], "%s e. KEx" % X1)
    nX1 = nm_lift(p, c, BL, bLK, NRJ, nrO, "(/)", z0, "M", sMM, nB)
    LQ = lambda x: LIFT(x, NRJ, "(/)")
    SPC = "( A. o e. %s ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s ) /\\ ( %s KSp %s ) = %s )" % (QO, X1, X1, LQ("( %s KAg o )" % BL), X1, QO, LQ("( %s KSp %s )" % (BL, QO)))
    sp = c.st("simpld", [c.st("syl2anc", [c.st("jca", [nrO, z0], "( %s e. _om /\\ (/) e. _om )" % NRJ), c.st("3jca", [bLK, sQ, spa], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BL, QO, SPA(BL, QO))),
                                          p.st("kspls", [], "( ( ( %s e. _om /\\ (/) e. _om ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (NRJ, BL, QO, SPA(BL, QO), SPC))], SPC)],
                  "A. o e. %s ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s )" % (QO, X1, X1, LQ("( %s KAg o )" % BL)))
    B3 = "( 1st ` ( %s KSp o ) ) = 3o" % X1
    BG = "( %s KAg o ) = %s" % (X1, LQ("( %s KAg o )" % BL))
    spX = c.st("syl", [sp, p.st("ralimi", [p.st("simpl", [], "( ( %s /\\ %s ) -> %s )" % (B3, BG, B3))], "( A. o e. %s ( %s /\\ %s ) -> %s )" % (QO, B3, BG, SPA(X1, QO)))], SPA(X1, QO))
    HDn = "( ( ( %s +o %s ) +o %s ) +o %s )" % (F_, J, NRJ, MO)
    hd = "<. (/) , %s >." % HDn
    crs = knmrs_at(p, c, X1, x1K, QO, sQ, spX, hd, ex_bv(p, c, HDn, A.mem(HDn)), "M", sMM, nX1, nm_bv(p, c, HDn, "M", sMM))
    ICp = "<. 2o , <. %s , %s >. >." % (Ks(J), USp)
    kcK = ex_com(p, c, Ks(J), sK)
    S1 = "( ( ( %s +o %s ) +o %s ) +o %s )" % (F_, J, NF, NRJ)
    in1 = knmba_at(p, c, ICp, kcK, Pp, sP, S1, A.mem(S1), "M", sMM, nm_com(p, c, Ks(J), "M", sMM, kM))
    B1 = BA(ICp, Pp, S1)
    in2 = knmba_at(p, c, B1, ex_ba(p, c, ICp, kcK, Pp, sP, S1, A.mem(S1)), F_, sF, NRJ, nrO, "M", sMM, in1)
    MAJ = BA(B1, F_, NRJ)
    RSX = RS(X1, QO, hd)
    assert RESJ == "<. 3o , <. %s , %s >. >." % (RSX, MAJ), RESJ[:200]
    nres = c.st("mpbird", [c.st("jca", [crs, in2], "( %s /\\ %s )" % (NM(RSX, "M"), NM(MAJ, "M"))), nm_split(p, c, "3o", RSX, MAJ, "M", sMM, vx(p, RSX), vx(p, MAJ))], NM(RESJ, "M"))
    assert RC1 == RC(CHJ, NRJ, RESJ) and H.MNRk(J) == RC(L_, F_, RC1)
    r1 = knmrc_at(p, c, CHJ, chK, NRJ, nrO, kpCH, RESJ, resK, "M", sMM)
    nrc1 = c.st("mpbird", [c.st("jca", [dmc, nres], "( %s /\\ %s )" % (DMC, NM(RESJ, "M"))), r1], NM(RC1, "M"))
    r2 = knmrc_at(p, c, L_, ljK, F_, sF, kpL, RC1, rc1K, "M", sMM)
    nm_ = c.st("mpbird", [c.st("jca", [dms, nrc1], "( %s /\\ %s )" % (DMS, NM(RC1, "M"))), r2], NM(H.MNRk(J), "M"))
    c.st("jca", [mnK, nm_], KMNMMNR_C)
    p.done()


# ------------------------------------------------------------------ kmnmmt : the motive type of former E
NMAE = NM(As, "M")
KMNMMT_H = (KMIDX_H, (MS, NMAE, "%s e. M" % Is))
KMNMMT_C = "( %s e. KEx /\\ %s )" % (MTp, NM(MTp, "M"))
assert "M" not in set(tstr(KMIDX_H).split()) | set(MTp.split())


def gen_kmnmmt():
    p = P("kmnmmt", "The motive type of former ` E ` of a mutual block in its recursor type mentions only the names of the former's type and the former's name.")
    c = Ctx(p, KMNMMT_H)
    g = c.get
    sP, sQ, sE, sI, aK, sMM, nA, iM = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("E e. _om"), g("%s e. _om" % Is), g("%s e. KEx" % As), g(MS), g(NMAE), g("%s e. M" % Is)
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
    nA1p = nm_inslm(p, c, As, aK, "M", sMM, nA)
    assert A1p == INSL(As, USp) and KBA == BD(A1p, Pp)
    nKB = c.st("simprd", [c.st("mpbid", [nA1p, knmtel_at(p, c, A1p, a1pK, Pp, sP, kpA1pP, "M", sMM)], NTELR(A1p, "M", Pp))], NM(KBA, "M"))
    assert LM == LIFT(KBA, "E", "(/)") and MTp == RC(LM, Qq, MB)
    O3m = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LM, KPS(LM, Qq), Qq, DM(LM, "k"), LIFT(DM(KBA, "k"), "E", "( (/) +o k )"), BD(LM, Qq), LIFT(BD(KBA, Qq), "E", "( (/) +o %s )" % Qq))
    o3m = c.st("syl2anc", [c.st("3jca", [kbaK, sQ, kpKBA], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (KBA, Qq, KPS(KBA, Qq))), c.st("jca", [sE, z0], "( E e. _om /\\ (/) e. _om )"),
                           p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( E e. _om /\\ (/) e. _om ) ) -> %s )" % (KBA, Qq, KPS(KBA, Qq), O3m))], O3m)
    lmK, kpLM = c.st("simp1d", [o3m], "%s e. KEx" % LM), c.st("simp2d", [o3m], KPS(LM, Qq))
    nLM = nm_lift(p, c, KBA, kbaK, "E", sE, "(/)", z0, "M", sMM, nKB)
    dLM = c.st("simpld", [c.st("mpbid", [nLM, knmtel_at(p, c, LM, lmK, Qq, sQ, kpLM, "M", sMM)], NTELR(LM, "M", Qq))], "A. o e. %s %s" % (Qq, NM(DM(LM, "o"), "M")))
    icK = ex_com(p, c, Is, sI)
    B2 = BA(ICs, Pp, QE)
    i1 = knmba_at(p, c, ICs, icK, Pp, sP, QE, A.mem(QE), "M", sMM, nm_com(p, c, Is, "M", sMM, iM))
    assert MAJ2s == BA(B2, Qq, "(/)")
    i2 = knmba_at(p, c, B2, ex_ba(p, c, ICs, icK, Pp, sP, QE, A.mem(QE)), Qq, sQ, "(/)", z0, "M", sMM, i1)
    sv = c.st("syl", [sMM, p.st("knmsv", [vxm(p, VLs)], "( M e. %s -> %s = 1o )" % (PM, NMv(SVL, "M")))], NM(SVL, "M"))
    nmb = c.st("mpbird", [c.st("jca", [i2, sv], "( %s /\\ %s )" % (NM(MAJ2s, "M"), NM(SVL, "M"))), nm_split(p, c, "5o", MAJ2s, SVL, "M", sMM, vx(p, MAJ2s), vx(p, SVL))], NM(MB, "M"))
    rcm = knmrc_at(p, c, LM, lmK, Qq, sQ, kpLM, MB, mbK, "M", sMM)
    nmt = c.st("mpbird", [c.st("jca", [dLM, nmb], "( A. o e. %s %s /\\ %s )" % (Qq, NM(DM(LM, "o"), "M"), NM(MB, "M"))), rcm], NM(MTp, "M"))
    c.st("jca", [mtK, nmt], KMNMMT_C)
    p.done()


# ------------------------------------------------------------------ kmnmrtg
NMA1 = NM(A1z, "M")
NMHm = "A. k e. %s %s" % (NF, NM(HM("k"), "M"))
NMGm = "A. k e. %s %s" % (Mm, NM(GM("k"), "M"))
KMNMRTG_H = (KMRTGSH_H, (MS, NMA1, NMAE), (NMHm, NMGm, "%s e. M" % Is))
KMNMRTG_C = NM(RTGm, "M")
assert "M" not in set(tstr(KMRTGSH_H).split()) | set(RTGm.split())


def gen_kmnmrtg():
    p = P("kmnmrtg", "The recursor type of former ` E ` of a mutual block with motive types ` ( H ` k ) ` and minor premises ` ( G ` k ) ` mentions only the names of the "
          "parameters' telescope, the former's type, the former's name and the names that the motive types and minor premises mention.")
    c = Ctx(p, KMNMRTG_H)
    g = c.get
    sP, sQ, sM, sN, sI = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("%s e. _om" % NF), g("%s e. _om" % Is)
    aK, a1K, kpA1 = g("%s e. KEx" % As), g("%s e. KEx" % A1z), g(KPS(A1z, Pp))
    sMM, nA1, nAE, nH, nG, iM = g(MS), g(NMA1), g(NMAE), g(NMHm), g(NMGm), g("%s e. M" % Is)
    kr = kasm.apply(p, c, "kmrtgsh", KMRTGSH_H, KMRTGSH_C, {})
    r1, r2 = c.st("simp1d", [kr], R1), c.st("simp2d", [kr], R2)
    r34 = c.st("simp3d", [kr], "( %s /\\ %s )" % (R3, R4))
    r3, r4 = c.st("simpld", [r34], R3), c.st("simprd", [r34], R4)
    RT, MOT, CH = RTGm, MOTH, CHG
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RT), c.st("simprd", [r1], KPS(RT, NRm))
    R2p = conj_split(R2)
    dmR, bdR = c.st("simpld", [r2], R2p[0]), c.st("simprd", [r2], R2p[1])
    R3p = conj_split(R3)
    mK, kpM = c.st("simp1d", [r3], R3p[0]), c.st("simp2d", [r3], R3p[1])
    r33 = c.st("simp3d", [r3], R3p[2])
    dmM, bdM = c.st("simpld", [r33], "A. k e. %s %s = %s" % (NF, DM(MOT, "k"), HM("k"))), c.st("simprd", [r33], "%s = %s" % (BD(MOT, NF), CH))
    R4p = conj_split(R4)
    chK, kpCH = c.st("simp1d", [r4], R4p[0]), c.st("simp2d", [r4], R4p[1])
    r43 = c.st("simp3d", [r4], R4p[2])
    dmC, bdC = c.st("simpld", [r43], "A. k e. %s %s = %s" % (Mm, DM(CH, "k"), GM("k"))), c.st("simprd", [r43], "%s = %s" % (BD(CH, Mm), IDXp))
    O1, O2, O3, O4, O5 = kmidx_out()
    ko = kasm.apply(p, c, "kmidx", KMIDX_H, "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5), {})
    o123 = c.st("simpld", [ko], "( %s /\\ %s /\\ %s )" % (O1, O2, O3))
    o45 = c.st("simprd", [ko], "( %s /\\ %s )" % (O4, O5))
    o1, o2, o3, o4 = c.st("simp1d", [o123], O1), c.st("simp2d", [o123], O2), c.st("simp3d", [o123], O3), c.st("simpld", [o45], O4)
    a1pK = c.st("simp1d", [o1], "%s e. KEx" % A1p)
    kbaK, kpA1pP = c.st("simp1d", [o2], "%s e. KEx" % KBA), c.st("simp3d", [o2], KPS(A1p, Pp))
    laK, kpLA = c.st("simp1d", [o3], "%s e. KEx" % LA), c.st("simp2d", [o3], KPS(LA, Qq))
    idK, kpID = c.st("simp1d", [o4], "%s e. KEx" % IDXp), c.st("simp2d", [o4], KPS(IDXp, Qq))
    bdID = c.st("simprd", [c.st("simp3d", [o4], conj_split(O4)[2])], "%s = %s" % (BD(IDXp, Qq), PMB))
    KSB = MOFF("E")
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM, NF: sN, KSB: g("%s e. _om" % KSB)})
    z0 = A.mem("(/)")
    # the parameters
    tv1 = c.st("mpbid", [nA1, knmtel_at(p, c, A1z, a1K, Pp, sP, kpA1, "M", sMM)], NTELR(A1z, "M", Pp))
    dA1 = c.st("simpld", [tv1], "A. o e. %s %s" % (Pp, NM(DM(A1z, "o"), "M")))
    # former E's own parameters and indices
    nA1p = nm_inslm(p, c, As, aK, "M", sMM, nAE)
    nKB = c.st("simprd", [c.st("mpbid", [nA1p, knmtel_at(p, c, A1p, a1pK, Pp, sP, kpA1pP, "M", sMM)], NTELR(A1p, "M", Pp))], NM(KBA, "M"))
    pmbK = c.st("eqeltrd", [c.st("eqcomd", [bdID], "%s = %s" % (PMB, BD(IDXp, Qq))), bdex_at(p, c, IDXp, idK, Qq, sQ, kpID)], "%s e. KEx" % PMB)
    assert IDXp == RC(LA, Qq, PMB) and LA == LIFT(KBA, NFM, "(/)")
    rci = knmrc_at(p, c, LA, laK, Qq, sQ, kpLA, PMB, pmbK, "M", sMM)
    nLA = nm_lift(p, c, KBA, kbaK, NFM, A.mem(NFM), "(/)", z0, "M", sMM, nKB)
    dLA = c.st("simpld", [c.st("mpbid", [nLA, knmtel_at(p, c, LA, laK, Qq, sQ, kpLA, "M", sMM)], NTELR(LA, "M", Qq))], "A. o e. %s %s" % (Qq, NM(DM(LA, "o"), "M")))
    icK = ex_com(p, c, Is, sI)
    B3 = BA(ICs, Pp, QNM)
    j1 = knmba_at(p, c, ICs, icK, Pp, sP, QNM, A.mem(QNM), "M", sMM, nm_com(p, c, Is, "M", sMM, iM))
    assert MAJs == BA(B3, Qq, "(/)")
    j2 = knmba_at(p, c, B3, ex_ba(p, c, ICs, icK, Pp, sP, QNM, A.mem(QNM)), Qq, sQ, "(/)", z0, "M", sMM, j1)
    HQ = "<. (/) , %s >." % HDM
    assert BAQ == BA(HQ, Qq, "1o")
    j3 = knmba_at(p, c, HQ, ex_bv(p, c, HDM, A.mem(HDM)), Qq, sQ, "1o", A.mem("1o"), "M", sMM, nm_bv(p, c, HDM, "M", sMM))
    c00 = nm_bv(p, c, "(/)", "M", sMM)
    assert BODYs == "<. 3o , <. %s , <. (/) , (/) >. >. >." % BAQ and PMB == "<. 5o , <. %s , %s >. >." % (MAJs, BODYs)
    nbod = c.st("mpbird", [c.st("jca", [j3, c00], "( %s /\\ %s )" % (NM(BAQ, "M"), NM("<. (/) , (/) >.", "M"))), nm_split(p, c, "3o", BAQ, "<. (/) , (/) >.", "M", sMM, vx(p, BAQ), vx(p, "<. (/) , (/) >."))], NM(BODYs, "M"))
    npmb = c.st("mpbird", [c.st("jca", [j2, nbod], "( %s /\\ %s )" % (NM(MAJs, "M"), NM(BODYs, "M"))), nm_split(p, c, "5o", MAJs, BODYs, "M", sMM, vx(p, MAJs), vx(p, BODYs))], NM(PMB, "M"))
    nidx = c.st("mpbird", [c.st("jca", [dLA, npmb], "( A. o e. %s %s /\\ %s )" % (Qq, NM(DM(LA, "o"), "M"), NM(PMB, "M"))), rci], NM(IDXp, "M"))
    # the chain of the minor premises
    kpCHm = kps_le_n(p, c, CH, Mm, MQ, None, None, A.le(Mm, MQ), kpCH)
    tch = knmtel_at(p, c, CH, chK, Mm, sM, kpCHm, "M", sMM)
    av = "a"
    assert av not in tstr(c.t).split()

    def prove_g(c2):
        ch = [c.H, c2.H]
        aM = c2.get("%s e. %s" % (av, Mm))
        e = rsp_at(p, c2, "k", av, Mm, lambda k: "%s = %s" % (DM(CH, k), GM(k)), up(p, dmC, "A. k e. %s %s = %s" % (Mm, DM(CH, "k"), GM("k")), ch), aM)
        m = rsp_at(p, c2, "k", av, Mm, lambda k: NM(GM(k), "M"), up(p, nG, NMGm, ch), aM)
        return c2.st("mpbird", [m, nm_eq(p, c2, e, DM(CH, av), GM(av), "M")], NM(DM(CH, av), "M"))
    dch = ral_intro(p, c, "o", av, Mm, lambda o: NM(DM(CH, o), "M"), prove_g)
    nbc = c.st("mpbird", [nidx, nm_eq(p, c, bdC, BD(CH, Mm), IDXp, "M")], NM(BD(CH, Mm), "M"))
    nch = c.st("mpbird", [c.st("jca", [dch, nbc], NTELR(CH, "M", Mm)), tch], NM(CH, "M"))
    # the chain of the motive types
    kpMN = kps_le_n(p, c, MOT, NF, NQ, None, None, A.le(NF, NQ), kpM)
    tmo = knmtel_at(p, c, MOT, mK, NF, sN, kpMN, "M", sMM)

    def prove_h(c2):
        ch = [c.H, c2.H]
        aN = c2.get("%s e. %s" % (av, NF))
        e = rsp_at(p, c2, "k", av, NF, lambda k: "%s = %s" % (DM(MOT, k), HM(k)), up(p, dmM, "A. k e. %s %s = %s" % (NF, DM(MOT, "k"), HM("k")), ch), aN)
        m = rsp_at(p, c2, "k", av, NF, lambda k: NM(HM(k), "M"), up(p, nH, NMHm, ch), aN)
        return c2.st("mpbird", [m, nm_eq(p, c2, e, DM(MOT, av), HM(av), "M")], NM(DM(MOT, av), "M"))
    dmo = ral_intro(p, c, "o", av, NF, lambda o: NM(DM(MOT, o), "M"), prove_h)
    nbm = c.st("mpbird", [nch, nm_eq(p, c, bdM, BD(MOT, NF), CH, "M")], NM(BD(MOT, NF), "M"))
    nmo = c.st("mpbird", [c.st("jca", [dmo, nbm], NTELR(MOT, "M", NF)), tmo], NM(MOT, "M"))
    # the whole type
    kpRTP = kps_le_n(p, c, RT, Pp, NRm, None, None, A.le(Pp, NRm), kpRT)
    trt = knmtel_at(p, c, RT, rtK, Pp, sP, kpRTP, "M", sMM)

    def prove_d(c2):
        ch = [c.H, c2.H]
        aP = c2.get("%s e. %s" % (av, Pp))
        e = rsp_at(p, c2, "k", av, Pp, lambda k: "%s = %s" % (DM(RT, k), DM(A1z, k)), up(p, dmR, R2p[0], ch), aP)
        d = rsp_at(p, c2, "o", av, Pp, lambda o: NM(DM(A1z, o), "M"), up(p, dA1, "A. o e. %s %s" % (Pp, NM(DM(A1z, "o"), "M")), ch), aP)
        return c2.st("mpbird", [d, nm_eq(p, c2, e, DM(RT, av), DM(A1z, av), "M")], NM(DM(RT, av), "M"))
    drt = ral_intro(p, c, "o", av, Pp, lambda o: NM(DM(RT, o), "M"), prove_d)
    nbp = c.st("mpbird", [nmo, nm_eq(p, c, bdR, BD(RT, Pp), MOT, "M")], NM(BD(RT, Pp), "M"))
    c.st("mpbird", [c.st("jca", [drt, nbp], NTELR(RT, "M", Pp)), trt], KMNMRTG_C)
    p.done()


# ------------------------------------------------------------------ kmnmrtr
TB2, SHm = k45d.TB2, k45d.SHm
MTF, MNRF = k41g.MTF, k41g.MNRF
JA, EA = k45d.JA, k45d.EA
TGFA, SPKA, IXA = k45d.TGFA, k45d.SPKA, k45d.IXA
NMAA, NMCA, ISA, KSA = EA(NMAE), JA(NM(Cs("J"), "M")), EA("%s e. M" % Is), JA("%s e. M" % Ks("J"))
KMNMRTR_L = ["S e. %s" % D1, "T e. %s" % D3, "D e. _V", "%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Mm, GC, OWN, FORM, G3R, TGFA, SPKA, IXA, "E e. %s" % NF,
             MS, NMAA, NMCA, ISA, KSA]
KMNMRTR_H = grp(KMNMRTR_L)
KMNMRTR_C = "( %s /\\ %s )" % (SHm, NM(TB2(RTGm), "M"))


def gen_kmnmrtr():
    p = P("kmnmrtr", "The recursor type of former ` E ` of a mutual block with the motive types ` MTF ` and the minor premises with induction hypotheses ` MNRF ` mentions only "
          "the names of the formers' types and constructors' types and the formers' and constructors' names, and its shape hypotheses ( ` kmrtgsh ` ) hold.")
    c = Ctx(p, KMNMRTR_H)
    g = c.get
    sP, sNF, sM, sMM = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("%s e. _om" % Mm), g(MS)
    tok = set(tstr(c.t).split()) | set(tstr(KMNMMNR_H).split()) | set(KMNMMNR_C.split()) | set(tstr(KMNMMT_H).split()) | set(KMNMMT_C.split()) | set(MNRF.split()) | set(MTF.split())
    va = pick(tok)[0]
    MT = lambda k: "( %s ` %s )" % (MTF, k)
    BH = lambda k: "( %s e. KEx /\\ %s )" % (MT(k), NM(MT(k), "M"))

    def ph(c2):
        ch = [c.H, c2.H]
        L = lambda x: up(p, g(x), x, ch)
        aN = c2.get("%s e. %s" % (va, NF))
        fx = k45d.kmidx_at(p, c2, va, aN, L)
        mE = {"E": va}
        fx[MS] = L(MS)
        fx[tsub(NMAE, mE)] = rsp_at(p, c2, "e", va, NF, lambda e: tsub(NMAE, {"E": e}), L(NMAA), aN)
        fx[tsub("%s e. M" % Is, mE)] = rsp_at(p, c2, "e", va, NF, lambda e: tsub("%s e. M" % Is, {"E": e}), L(ISA), aN)
        km = kasm.apply(p, c2, "kmnmmt", tinst(KMNMMT_H, mE), tsub(KMNMMT_C, mE), fx)
        MV = tsub(MTp, mE)
        fv = p.st("fvmpt", [p.st("!cong", [], "( c' = %s -> %s = %s )" % (va, tsub(MTp, {"E": "c'"}), MV)), p.st("eqid", [], "%s = %s" % (MTF, MTF)), p.st("fvex", [], "%s e. _V" % MV)],
                  "( %s e. _om -> %s = %s )" % (va, MT(va), MV))
        e = c2.st("syl", [fx["%s e. _om" % va], fv], "%s = %s" % (MT(va), MV))
        mk = c2.st("eqeltrd", [e, c2.st("simpld", [km], "%s e. KEx" % MV)], "%s e. KEx" % MT(va))
        cm = c2.st("mpbird", [c2.st("simprd", [km], NM(MV, "M")), nm_eq(p, c2, e, MT(va), MV, "M")], NM(MT(va), "M"))
        return c2.st("jca", [mk, cm], BH(va))
    alh = ral_intro(p, c, "k", va, NF, BH, ph)
    gh = c.st("syl", [alh, p.st("ralimi", [p.st("simpl", [], "( %s -> %s e. KEx )" % (BH("k"), MT("k")))], "( A. k e. %s %s -> %s )" % (NF, BH("k"), TB2(GH)))], TB2(GH))
    nh = c.st("syl", [alh, p.st("ralimi", [p.st("simpr", [], "( %s -> %s )" % (BH("k"), NM(MT("k"), "M")))], "( A. k e. %s %s -> %s )" % (NF, BH("k"), TB2(NMHm)))], TB2(NMHm))
    MN = lambda k: "( %s ` %s )" % (MNRF, k)
    BG = lambda k: "( %s e. KEx /\\ %s )" % (MN(k), NM(MN(k), "M"))

    def pg(c2):
        ch = [c.H, c2.H]
        L = lambda x: up(p, g(x), x, ch)
        aM = c2.get("%s e. %s" % (va, Mm))
        mJ = {"J": va}
        fx = {tinst(x, mJ): L(x) for x in KMNMMNR_L if tinst(x, mJ) == x}
        fx["%s e. %s" % (va, Mm)] = aM
        for x, A in ((TGF, TGFA), (SPKp, SPKA), (NM(Cs("J"), "M"), NMCA), ("%s e. M" % Ks("J"), KSA)):
            fx[tinst(x, mJ)] = rsp_at(p, c2, "j'", va, Mm, lambda j, x=x: tinst(x, {"J": j}), L(A), aM)
        km = kasm.apply(p, c2, "kmnmmnr", tinst(KMNMMNR_H, mJ), tsub(KMNMMNR_C, mJ), fx)
        MV = H.MNRk(va)
        fv = p.st("fvmpt", [p.st("!cong", [], "( a' = %s -> %s = %s )" % (va, H.MNRk("a'"), MV)), p.st("eqid", [], "%s = %s" % (MNRF, MNRF)), p.st("fvex", [], "%s e. _V" % MV)],
                  "( %s e. _om -> %s = %s )" % (va, MN(va), MV))
        e = c2.st("syl", [elnn_l(p, c2, va, aM, Mm, L("%s e. _om" % Mm)), fv], "%s = %s" % (MN(va), MV))
        mk = c2.st("eqeltrd", [e, c2.st("simpld", [km], "%s e. KEx" % MV)], "%s e. KEx" % MN(va))
        cm = c2.st("mpbird", [c2.st("simprd", [km], NM(MV, "M")), nm_eq(p, c2, e, MN(va), MV, "M")], NM(MN(va), "M"))
        return c2.st("jca", [mk, cm], BG(va))
    alg = ral_intro(p, c, "k", va, Mm, BG, pg)
    gg = c.st("syl", [alg, p.st("ralimi", [p.st("simpl", [], "( %s -> %s e. KEx )" % (BG("k"), MN("k")))], "( A. k e. %s %s -> %s )" % (Mm, BG("k"), TB2(GG)))], TB2(GG))
    ng = c.st("syl", [alg, p.st("ralimi", [p.st("simpr", [], "( %s -> %s )" % (BG("k"), NM(MN("k"), "M")))], "( A. k e. %s %s -> %s )" % (Mm, BG("k"), TB2(NMGm)))], TB2(NMGm))
    # the parameters' telescope: the type of former (/) with the universes inserted
    eN = g("E e. %s" % NF)
    on = c.st("syl", [sNF, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NF, NF))], "Ord %s" % NF)
    A0, Q0 = k45d.A_("(/)"), k45d.Q_("(/)")
    assert A1z == INSL(A0, USp)
    ss = c.st("sylc", [on, eN, p.st("ordsucss", [], "( Ord %s -> ( E e. %s -> suc E C_ %s ) )" % (NF, NF, NF))], "suc E C_ %s" % NF)
    eo = elnn_l(p, c, "E", eN, NF, sNF)
    z1 = c.st("syl", [c.st("syl", [eo, p.st("nnord", [], "( E e. _om -> Ord E )")], "Ord E"), p.st("0elsuc", [], "( Ord E -> (/) e. suc E )")], "(/) e. suc E")
    z0N = c.st("sseldd", [ss, z1], "(/) e. %s" % NF)
    f0 = rsp_at(p, c, "e", "(/)", NF, k45d.BDF, g(FORM), z0N)
    a0K, q0 = c.st("simp1d", [f0], "%s e. KEx" % A0), c.st("simp2d", [f0], "%s e. _om" % Q0)
    A = Arith(p, c, {Pp: sP, Q0: q0})
    kp0 = kps_le_n(p, c, A0, Pp, "( %s +o %s )" % (Pp, Q0), None, None, A.le(Pp, "( %s +o %s )" % (Pp, Q0)), c.st("simp3d", [f0], KPS(A0, "( %s +o %s )" % (Pp, Q0))))
    di = k44f.kdminsl_m(p, c, A0, a0K, Pp, sP, kp0)
    na = nm_inslm(p, c, A0, a0K, "M", sMM, rsp_at(p, c, "e", "(/)", NF, lambda e: tsub(NMAE, {"E": e}), g(NMAA), z0N))
    # the recursor type
    fx = k45d.kmidx_at(p, c, "E", eN, g)
    fx.update({TB2(GG): gg, TB2(GH): gh, "%s e. KEx" % A1z: di["K"], KPS(A1z, Pp): di["kps"], MS: sMM, NMA1: na,
               NMAE: rsp_at(p, c, "e", "E", NF, lambda e: tsub(NMAE, {"E": e}), g(NMAA), eN), TB2(NMHm): nh, TB2(NMGm): ng,
               "%s e. M" % Is: rsp_at(p, c, "e", "E", NF, lambda e: tsub("%s e. M" % Is, {"E": e}), g(ISA), eN)})
    cr = kasm.apply(p, c, "kmnmrtg", TB2(KMNMRTG_H), TB2(KMNMRTG_C), fx)
    sh = kasm.build(p, c, TB2(KMRTGSH_H), fx)
    c.st("jca", [sh, cr], KMNMRTR_C)
    p.done()


if __name__ == "__main__":
    gen_kmnmih()
    gen_kmihn()
    gen_kmnmseq()
    gen_kmnmmnr()
    gen_kmnmmt()
    gen_kmnmrtg()
    gen_kmnmrtr()
    open("k46a.msrc", "w").write("\n".join(kh.L) + "\n")
