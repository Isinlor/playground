#!/usr/bin/env python3
"""Step 4c, M5 (k46, second part): the names of the rule terms of a mutual
block ( k31c for a mutual block).  ` kmnmtl ` : the telescope of rule ` J `
ending in a body that mentions only names in ` M ` ; ` kmnmry ` ,
` kmnmrl ` : the rule's type and left side; ` kmnmihr ` : the right side's
induction hypothesis of a recursive field ( ` kmiotex ` 's construction );
` kmnmxr ` : the right side's body; ` kmnmrh ` : the right side.  The names
are those of the formers' and constructors' types, the formers' and
constructors' names and the recursors' names ` ( R ` e ) ` .  Writes
k46b.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import KPS, up, trep, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, RC, RS, LIFT, INSL, SPA
from k16d import kps_le_n, elnn_l
from k17c import bdex_at
import k18a
from k18a import BA, KPL
from k18b import vx, ex_ba, ex_bv
from k19a import NM, NMv, PM, nm_eq, nm_split, knmtel_at, knmrc_at, knmba_at, knmrs_at, knmpl_at, NTELR
from k19b import nm_lift, nm_bv
from k30e import RECt, US1, us1_klo
import k30o
from k41h import Pp, NF, Mm, Cs, Ks, Os, Qe, USp
import k41h
from k41f import KMRTGSH_H, KMRTGSH_C, R1, NRm, RTGm
import k40c
import k41a
import k42h
import k42j
import k42k
import k43b
import k44a
import k44b
import k44f
import k44i
import k44j
import k44m
import k44o
import k44s
import k44t
import k44w
import k45d
import k45e
import k45f
import k46a
from k44b import kmlfsp_at, LO1, NFM, SPM, NL, LFJ, OJ, QJ, NJc, J, fJ, X3
from k45a import ex_com
from k45b import pick
from k46a import MS, nm_inslm, nm_com, KMNMRTR_L, KMNMRTR_H, KMNMRTR_C, NMAA, NMCA, ISA, KSA, NMAE
from karith import Arith

grp, conj_split = k44m.grp, k44m.conj_split
TB = k44f.TB
Bs = k41a.Bs
GC, GCo, OWN, FORM = k43b.GC, k43b.GCo, k43b.OWN, k42h.FORM
SHJ, RT, NR, TELm = k45e.SHJ, k45e.RT, k45e.NR, k45e.TELm
CODm, MAJm, MOm, CJm, LBr, YBr, HRECm, RO = k45e.CODm, k45e.MAJm, k45e.MOm, k45e.CJm, k45e.LBr, k45e.YBr, k45e.HRECm, k45e.RO
RLm, RYm = k45e.RLm, k45e.RYm
RL_, RY_ = k45e.RL_, k45e.RY_
tel_atx = k45e.tel_atx
KMNMR_L = [x for x in KMNMRTR_L if x != "E e. %s" % NF] + ["J e. %s" % Mm]
KMNMR_H = grp(KMNMR_L)
BV = "V"
assert BV not in set(tstr(KMNMR_H).split())
KMNMTL_H = grp(KMNMR_L + ["%s e. KEx" % BV, NM(BV, "M")])
KMNMTL_C = NM(TELm(BV), "M")
KMNMRL_H = grp(KMNMR_L + ["R e. _V", "%s e. M" % RO, "%s e. _om" % RO])


def rule_n(p, c):
    """the facts of rule J in a context containing KMNMR_L"""
    g = c.get
    sP, sNF, sM, jM, sMM = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("%s e. _om" % Mm), g("J e. %s" % Mm), g(MS)
    d = dict(sP=sP, sNF=sNF, sM=sM, jM=jM, sMM=sMM)
    own = rsp_at(p, c, "o", J, Mm, lambda o: "%s e. %s" % (Os(o), NF), g(OWN), jM)
    sQ = c.st("simp2d", [rsp_at(p, c, "e", OJ, NF, k45d.BDF, g(FORM), own)], "%s e. _om" % QJ)
    d["sQ"] = sQ
    gcj = rsp_at(p, c, "j'", J, Mm, GCo, g(GC), jM)
    jo = elnn_l(p, c, J, jM, Mm, sM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), QJ)))
    sK, kpC, spB = c.st("simp1d", [g2], "%s e. _om" % Ks(J)), c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), QJ))
    d.update(jo=jo, sF=sF, sK=sK, sC=sC, kpC=kpC)
    A = Arith(p, c, {Pp: sP, QJ: sQ, Mm: sM, NF: sNF, fJ: sF, J: jo})
    d["A"] = A
    z0 = A.mem("(/)")
    d["z0"] = z0
    lf = kmlfsp_at(p, c, NFM, A.mem(NFM), [sP, sQ, sC, sF, kpC, spB])
    lo1, lo2 = c.st("simp1d", [lf], tinst(LO1, {"L": NFM})), c.st("simp2d", [lf], tinst(k44t.LO2m, {"L": NFM}))
    d["lK"], d["kpL"], d["cK"] = c.st("simp1d", [lo1], "%s e. KEx" % LFJ), c.st("simp2d", [lo1], KPS(LFJ, fJ)), c.st("simp3d", [lo1], "%s e. KEx" % CODm)
    IT2 = lambda o: tinst(k44t.IT2Lm(o), {"L": NFM})
    sp2 = c.st("simprd", [lo2], "A. o e. %s %s" % (QJ, IT2("o")))
    cv = pick(set(tstr(c.t).split()) | set(CODm.split()) | set(IT2("o").split()))[0]
    d["spa"] = ral_intro(p, c, "o", cv, QJ, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (CODm, o),
                         lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", cv, QJ, IT2, up(p, sp2, "A. o e. %s %s" % (QJ, IT2("o")), [c.H, c2.H]), c2.get("%s e. %s" % (cv, QJ)))], "( 1st ` ( %s KSp %s ) ) = 3o" % (CODm, cv)))
    # the fields' telescope mentions only names in M
    nC = rsp_at(p, c, "j'", J, Mm, lambda j: NM(Cs(j), "M"), g(NMCA), jM)
    kpCP = kps_le_n(p, c, Cs(J), Pp, NJc, None, None, A.le(Pp, NJc), kpC)
    di = k44f.kdminsl_m(p, c, Cs(J), sC, Pp, sP, kpCP)
    nCp = nm_inslm(p, c, Cs(J), sC, "M", sMM, nC)
    Cp = k44b.Cp(J)
    nbd = c.st("simprd", [c.st("mpbid", [nCp, knmtel_at(p, c, Cp, di["K"], Pp, sP, di["kps"], "M", sMM)], NTELR(Cp, "M", Pp))], NM(BD(Cp, Pp), "M"))
    bcK = bdex_at(p, c, Cp, di["K"], Pp, sP, di["kps"])
    nL = nm_lift(p, c, BD(Cp, Pp), bcK, NFM, A.mem(NFM), "(/)", z0, "M", sMM, nbd)
    kS = A.mem(SPM)
    d["kS"] = kS
    tv = c.st("mpbid", [nL, knmtel_at(p, c, LFJ, d["lK"], fJ, sF, d["kpL"], "M", sMM)], NTELR(LFJ, "M", fJ))
    d["dL"] = c.st("simpld", [tv], "A. o e. %s %s" % (fJ, NM(DM(LFJ, "o"), "M")))
    assert CODm == BD(LFJ, fJ)
    d["nCOD"] = c.st("simprd", [tv], NM(CODm, "M"))
    d["kN"] = A.mem(NL)
    # the major premise
    kM = rsp_at(p, c, "j'", J, Mm, lambda j: "%s e. M" % Ks(j), g(KSA), jM)
    cjK = ex_com(p, c, Ks(J), sK)
    K2 = "( ( %s +o %s ) +o %s )" % (fJ, Mm, NF)
    in1 = knmba_at(p, c, CJm, cjK, Pp, sP, K2, A.mem(K2), "M", sMM, nm_com(p, c, Ks(J), "M", sMM, kM))
    B1 = BA(CJm, Pp, K2)
    b1K = ex_ba(p, c, CJm, cjK, Pp, sP, K2, A.mem(K2))
    assert MAJm == BA(B1, fJ, "(/)")
    d["nMAJ"] = knmba_at(p, c, B1, b1K, fJ, sF, "(/)", z0, "M", sMM, in1)
    d["majK"] = ex_ba(p, c, B1, b1K, fJ, sF, "(/)", z0)
    # the shape hypotheses and the names of the recursor type at the owner
    mO = {"E": OJ}
    kr = kasm.apply(p, c, "kmnmrtr", tinst(KMNMRTR_H, mO), tinst(KMNMRTR_C, mO), {"%s e. %s" % (OJ, NF): own})
    d["sh"] = c.st("simpld", [kr], SHJ)
    d["nrt"] = c.st("simprd", [kr], NM(RT, "M"))
    return d


def app_body(p, c, d, H_, Hl, nH):
    """the body <. 3o , <. RS(CODm, QJ, H) , MAJm >. >. : ( H -> it e. KEx ) and ( H -> it mentions only names in M )"""
    X = "<. 3o , <. %s , %s >. >." % (RS(CODm, QJ, H_), MAJm)
    rK = k45e.rs_ex(p, c, d, H_, Hl)
    BIN = "( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (X, RS(CODm, QJ, H_), MAJm, RS(CODm, QJ, H_), MAJm)
    xK = c.st("simp1d", [c.st("syl2anc", [rK, d["majK"], p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (RS(CODm, QJ, H_), MAJm, BIN))], BIN)], "%s e. KEx" % X)
    nrs = knmrs_at(p, c, CODm, d["cK"], QJ, d["sQ"], d["spa"], H_, Hl, "M", d["sMM"], d["nCOD"], nH)
    nx = c.st("mpbird", [c.st("jca", [nrs, d["nMAJ"]], "( %s /\\ %s )" % (NM(RS(CODm, QJ, H_), "M"), NM(MAJm, "M"))), nm_split(p, c, "3o", RS(CODm, QJ, H_), MAJm, "M", d["sMM"], vx(p, RS(CODm, QJ, H_)), vx(p, MAJm))], NM(X, "M"))
    return xK, nx


def tel_nm(p, c, Y, Yl, nY):
    return kasm.apply(p, c, "kmnmtl", tinst(KMNMTL_H, {BV: Y}), NM(TELm(Y), "M"), {"%s e. KEx" % Y: Yl, NM(Y, "M"): nY})


def gen_kmnmtl():
    p = P("kmnmtl", "The telescope of rule ` J ` of a mutual block ending in a body that mentions only names in ` M ` mentions only names in ` M ` .")
    c = Ctx(p, KMNMTL_H)
    g = c.get
    d = rule_n(p, c)
    A, kS, sMM = d["A"], d["kS"], d["sMM"]
    sY = g("%s e. KEx" % BV)
    t = tel_atx(p, c, d, BV, sY)
    kr = kasm.apply(p, c, "kmrtgsh", TB(KMRTGSH_H), TB(KMRTGSH_C), {SHJ: d["sh"]})
    r1 = c.st("simp1d", [kr], TB(R1))
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RT), c.st("simprd", [r1], KPS(RT, NR))
    kpRS = kps_le_n(p, c, RT, SPM, NR, None, None, A.le(SPM, NR), kpRT)
    tvr = c.st("mpbid", [d["nrt"], knmtel_at(p, c, RT, rtK, SPM, kS, kpRS, "M", sMM)], NTELR(RT, "M", SPM))
    drt = c.st("simpld", [tvr], "A. o e. %s %s" % (SPM, NM(DM(RT, "o"), "M")))
    rcx = knmrc_at(p, c, LFJ, d["lK"], fJ, d["sF"], d["kpL"], BV, sY, "M", sMM)
    nx3 = c.st("mpbird", [c.st("jca", [d["dL"], g(NM(BV, "M"))], "( A. o e. %s %s /\\ %s )" % (fJ, NM(DM(LFJ, "o"), "M"), NM(BV, "M"))), rcx], NM(X3(BV), "M"))
    rct = knmrc_at(p, c, RT, rtK, SPM, kS, kpRS, X3(BV), t["x3K"], "M", sMM)
    nrc = c.st("mpbird", [c.st("jca", [drt, nx3], "( A. o e. %s %s /\\ %s )" % (SPM, NM(DM(RT, "o"), "M"), NM(X3(BV), "M"))), rct], NM(RC(RT, SPM, X3(BV)), "M"))
    c.st("mpbird", [nrc, nm_eq(p, c, t["teq"], TELm(BV), RC(RT, SPM, X3(BV)), "M")], KMNMTL_C)
    p.done()


def gen_kmnmry():
    p = P("kmnmry", "The type of rule ` J ` of a mutual block mentions only the names of the formers' and constructors' types and the formers' and constructors' names.")
    c = Ctx(p, KMNMR_H)
    g = c.get
    d = rule_n(p, c)
    A = d["A"]
    FMm = k44t.FMm
    KSB = k44t.KSB
    KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (KSB, NF, NF, KSB, OJ)
    own = rsp_at(p, c, "o", J, Mm, lambda o: "%s e. %s" % (Os(o), NF), g(OWN), d["jM"])
    ksN = c.st("simpld", [c.st("syl2anc", [d["sNF"], own, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (NF, OJ, NF, KR))], KR)], "%s e. %s" % (KSB, NF))
    A.labs[KSB] = elnn_l(p, c, KSB, ksN, NF, d["sNF"])
    moK = ex_bv(p, c, FMm, A.mem(FMm))
    yK, ny = app_body(p, c, d, MOm, moK, nm_bv(p, c, FMm, "M", d["sMM"]))
    t = tel_atx(p, c, d, YBr, yK)
    nt = tel_nm(p, c, YBr, yK, ny)
    e = c.st("syl2anc", [g("D e. _V"), d["jo"], p.st("kmryval", [], "( ( D e. _V /\\ J e. _om ) -> %s = %s )" % (RY_, RYm))], "%s = %s" % (RY_, RYm))
    c.st("mpbird", [nt, nm_eq(p, c, e, RY_, RYm, "M")], NM(RY_, "M"))
    p.done()


def nm_recm(p, c, R_, rM, sMM):
    """( H -> NM(RECt(R), M) ) from R e. M , R a value of a function"""
    return nm_co_us1(p, c, R_, US1, "M", sMM, rM)


def nm_co_us1(p, c, C_, U_, M, Ml, inl):
    X = "<. 2o , <. %s , %s >. >." % (C_, U_)
    IF = "if ( %s e. %s , 1o , (/) )" % (C_, M)
    u1 = p.st("elexi", [us1_klo(p)], "%s e. _V" % US1)
    a = c.st("syl", [Ml, p.st("knmcv", [vx(p, C_), u1], "( %s e. %s -> %s = %s )" % (M, PM, NMv(X, M), IF))], "%s = %s" % (NMv(X, M), IF))
    b = c.st("syl", [inl, p.st("iftrue", [], "( %s e. %s -> %s = 1o )" % (C_, M, IF))], "%s = 1o" % IF)
    return c.st("eqtrd", [a, b], NM(X, M))


def gen_kmnmrl():
    p = P("kmnmrl", "The left side of rule ` J ` of a mutual block with the recursors named ` R ` mentions only the names of the formers' and constructors' types, the formers' and "
          "constructors' names and the name of the recursor of the owner of ` J ` .")
    c = Ctx(p, KMNMRL_H)
    g = c.get
    d = rule_n(p, c)
    A, z0, sMM = d["A"], d["z0"], d["sMM"]
    sR, rV, rM = g("%s e. _om" % RO), g("R e. _V"), g("%s e. M" % RO)
    recK = c.st("syl2anc", [sR, c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, k44b.KLO)), p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (RO, US1, k44b.KLO, RECt(RO)))], "%s e. KEx" % RECt(RO))
    nrec = nm_recm(p, c, RO, rM, sMM)
    nhr = knmba_at(p, c, RECt(RO), recK, SPM, d["kS"], fJ, d["sF"], "M", sMM, nrec)
    hrK = ex_ba(p, c, RECt(RO), recK, SPM, d["kS"], fJ, d["sF"])
    lK, nl = app_body(p, c, d, HRECm, hrK, nhr)
    t = tel_atx(p, c, d, LBr, lK)
    nt = tel_nm(p, c, LBr, lK, nl)
    cp = knmpl_at(p, c, TELm(LBr), t["tK"], NL, d["kN"], t["tkp"], "M", sMM)
    nr = c.st("mpbird", [nt, c.st("eqeq1d", [cp], "( %s <-> %s )" % (NM(RLm, "M"), NM(TELm(LBr), "M")))], NM(RLm, "M"))
    e = c.st("syl3anc", [rV, g("D e. _V"), d["jo"], p.st("kmrlval", [], "( ( R e. _V /\\ D e. _V /\\ J e. _om ) -> %s = %s )" % (RL_, RLm))], "%s = %s" % (RL_, RLm))
    c.st("mpbird", [nr, nm_eq(p, c, e, RL_, RLm, "M")], NM(RL_, "M"))
    p.done()


# ------------------------------------------------------------------ kmnmihr
QE, RE, TGK, RPJ = k45f.QE, k45f.RE, k45f.TGK, k45f.RPJ
SPKp, TGF = k45f.SPKp, k45f.TGF
IHTK = k45f.IHTK
KMNMIHR_L = [l for l in k45f.KMCLIHR_L if l != CL(Cs(J), "(/)")] + [MS, NM(Cs(J), "M"), "%s e. M" % RE]
KMNMIHR_H = grp(KMNMIHR_L)
KMNMIHR_C = "( %s e. KEx /\\ %s )" % (IHTK, NM(IHTK, "M"))


def _tail_kmnmihr(p, c, v):
    from k44o import DMK, NE, SBK, BKq, CODR, HDK, RCq, KPLq, FLD, NK, CB
    g = c.get
    b = v["b"]
    A0, z0 = b["A0"], v["z0"]
    sP, sQ, sK, sF, nO = b["sP"], b["sQ"], b["sK"], b["sF"], b["nO"]
    sMM, nC = g(MS), g(NM(Cs(J), "M"))
    CJ, BCP = Cs(J), BD(Cs(J), Pp)
    nbc = c.st("simprd", [c.st("mpbid", [nC, knmtel_at(p, c, CJ, v["cK"], Pp, sP, v["kpP"], "M", sMM)], NTELR(CJ, "M", Pp))], NM(BCP, "M"))
    tb = c.st("mpbid", [nbc, knmtel_at(p, c, BCP, b["bK"], fJ, sF, b["kpb"], "M", sMM)], NTELR(BCP, "M", fJ))
    nD = rsp_at(p, c, "o", "K", fJ, lambda o: NM(DM(BCP, o), "M"), c.st("simpld", [tb], "A. o e. %s %s" % (fJ, NM(DM(BCP, "o"), "M"))), b["kF"])
    assert DM(BCP, "K") == DMK
    X0 = INSL(DMK, USp)
    nX0 = nm_inslm(p, c, DMK, b["dK"], "M", sMM, nD)
    x0K = c.st("syl2anc", [b["dK"], b["us"], p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (DMK, USp, k44b.KLO, X0))], "%s e. KEx" % X0)
    SM = NFM
    X1 = LIFT(X0, SM, "K")
    nX1 = nm_lift(p, c, X0, x0K, SM, b["sm1"], "K", sK, "M", sMM, nX0)
    x1K = c.st("syl3anc", [x0K, b["sm1"], sK, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ K e. _om ) -> %s e. KEx )" % (X0, SM, X1))], "%s e. KEx" % X1)
    assert BKq == LIFT(X1, SBK, "(/)")
    nB = nm_lift(p, c, X1, x1K, SBK, b["sB"], "(/)", z0, "M", sMM, nX1)
    bkK, kpB, codK = v["bkK"], v["kpB"], v["codK"]
    tel = c.st("mpbid", [nB, knmtel_at(p, c, BKq, bkK, NE, nO, kpB, "M", sMM)], NTELR(BKq, "M", NE))
    DMS = "A. o e. %s %s" % (NE, NM(DM(BKq, "o"), "M"))
    dms = c.st("simpld", [tel], DMS)
    assert CB == BD(BKq, NE)
    nCB = c.st("simprd", [tel], NM(CB, "M"))
    nrec = nm_recm(p, c, RE, g("%s e. M" % RE), sMM)
    NEF = "( %s +o %s )" % (NE, fJ)
    assert HDK == BA(RECt(RE), SPM, NEF)
    nhd = knmba_at(p, c, RECt(RE), v["reK"], SPM, A0.mem(SPM), NEF, A0.mem(NEF), "M", sMM, nrec)
    nrs = knmrs_at(p, c, CB, v["cbK"], QE, sQ, v["spC"], HDK, v["hdK"], "M", sMM, nCB, nhd)
    SBO = k30o.KSB(fJ, "suc K")
    assert NK == "( %s +o %s )" % (NE, SBO)
    FX = "<. (/) , %s >." % NK
    assert FLD == BA(FX, NE, "(/)")
    nfl = knmba_at(p, c, FX, v["flK0"], NE, nO, "(/)", z0, "M", sMM, nm_bv(p, c, NK, "M", sMM))
    RSC = v["RSC"]
    assert CODR == "<. 3o , <. %s , %s >. >." % (RSC, FLD)
    ncod = c.st("mpbird", [c.st("jca", [nrs, nfl], "( %s /\\ %s )" % (NM(RSC, "M"), NM(FLD, "M"))), nm_split(p, c, "3o", RSC, FLD, "M", sMM, vx(p, RSC), vx(p, FLD))], NM(CODR, "M"))
    rc = knmrc_at(p, c, BKq, bkK, NE, nO, kpB, CODR, codK, "M", sMM)
    nrq = c.st("mpbird", [c.st("jca", [dms, ncod], "( %s /\\ %s )" % (DMS, NM(CODR, "M"))), rc], NM(RCq, "M"))
    cp = knmpl_at(p, c, RCq, v["rcK"], NE, nO, v["kpR"], "M", sMM)
    npl = c.st("mpbird", [nrq, c.st("eqeq1d", [cp], "( %s <-> %s )" % (NM(KPLq, "M"), NM(RCq, "M")))], NM(KPLq, "M"))
    nih = c.st("mpbird", [npl, nm_eq(p, c, v["tq"], IHTK, KPLq, "M")], NM(IHTK, "M"))
    c.st("jca", [v["ihK"], nih], KMNMIHR_C)


def gen_kmnmihr():
    src = k45f._src_kmclihr()
    src = src.replace("def gen_kmclihr():", "def gen_kmnmihr():", 1)
    a = src.index('p = P("kmclihr"')
    old = src[a:src.index("\n", a)]
    src = src.replace(old, 'p = P("kmnmihr", "The right side\'s induction hypothesis of a recursive field ` K ` of rule ` J ` of a mutual block with target former ` E ` is an expression that mentions only the names of the constructor\'s type and the name of the recursor of ` E ` .")', 1)
    R = [("    c = Ctx(p, KMCLIHR_H)", "    c = Ctx(p, KMNMIHR_H)"), ("    _tail_kmclihr(p, c, locals())\n", "    _tail_kmnmihr(p, c, locals())\n")]
    for old, new in R:
        assert src.count(old) == 1, old
        src = src.replace(old, new, 1)
    ns = dict(vars(k44o))
    ns.update(P=P, R0=R0, KPLEX=k18a.KPLEX, KMNMIHR_H=KMNMIHR_H, KIOTEX_C=k44w.KIOTEX_C, _tail_kmnmihr=_tail_kmnmihr)
    exec(k45f._src_basics3(), ns)
    exec(src, ns)
    ns["gen_kmnmihr"]()


# ------------------------------------------------------------------ kmnmxr
XS, TR, APP, X0R, SEQR, MINt, FK = k44i.XS, k44i.TR, k44i.APP, k44i.X0R, k44i.SEQR, k44i.MINt, k44i.FK
XRm = k44i.XRm
RA = k45f.RA
RAM = "A. e e. %s ( R ` e ) e. M" % NF
KMNMXR_L = KMNMR_L + [RA, RAM]
KMNMXR_H = grp(KMNMXR_L)
KMNMXR_C = "( %s e. KEx /\\ %s )" % (XRm, NM(XRm, "M"))


def gen_kmnmxr():
    p = P("kmnmxr", "The right side's body of rule ` J ` of a mutual block with the recursors named ` R ` is an expression that mentions only the names of the formers' and constructors' types, "
          "the formers' and constructors' names and the recursors' names.")
    TOK = set(tstr(KMNMXR_H).split()) | set(k44i.IHTe.split()) | set(k44i.TRe.split()) | set(XRm.split()) | {"a", "m", "e"}
    tv = pick(TOK)[0]
    XC = lambda m: "( %s e. KEx /\\ %s )" % (XS(m), NM(XS(m), "M"))
    IHC = lambda t: "( %s e. KEx /\\ %s )" % (k44i.IHT(t), NM(k44i.IHT(t), "M"))
    IB = lambda t: "( -. %s -> %s )" % (TR(t), IHC(t))
    IQ = lambda m: "A. %s e. %s %s" % (tv, m, IB(tv))
    CT_t = (("%s e. _om" % fJ, "%s e. KEx" % MINt), (MS, NM(X0R, "M")))
    CT = tstr(CT_t)
    PX = lambda m: "( ( %s /\\ %s ) -> %s )" % (CT, IQ(m), XC(m))
    for v_ in ("m", "a"):
        assert v_ not in set(PX("(/)").split()), v_
    fcong = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PX("m"), PX(v))) for v in ("(/)", "a", "suc a", fJ)]
    c0 = Ctx(p, (CT_t, IQ("(/)")))
    xs0 = c0.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % X0R), p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQR, SEQR))], "( %s e. _V -> %s = %s )" % (X0R, XS("(/)"), X0R))],
                              "%s = %s" % (XS("(/)"), X0R))], "%s = %s" % (XS("(/)"), X0R))
    z0 = c0.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    assert X0R == BA(MINt, fJ, "(/)")
    x0K = c0.st("syl3anc", [c0.get("%s e. KEx" % MINt), c0.get("%s e. _om" % fJ), z0, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (MINt, fJ, X0R))], "%s e. KEx" % X0R)
    cg0 = c0.st("syl", [xs0, p.st("!cong", [], "( %s = %s -> ( %s <-> ( %s e. KEx /\\ %s ) ) )" % (XS("(/)"), X0R, XC("(/)"), X0R, NM(X0R, "M")))], "( %s <-> ( %s e. KEx /\\ %s ) )" % (XC("(/)"), X0R, NM(X0R, "M")))
    base = c0.st("mpbird", [c0.st("jca", [x0K, c0.get(NM(X0R, "M"))], "( %s e. KEx /\\ %s )" % (X0R, NM(X0R, "M"))), cg0], XC("(/)"))
    c = Ctx(p, (("a e. _om", PX("a")), (CT_t, IQ("suc a"))))
    g = c.get
    sa, pa = g("a e. _om"), g(PX("a"))
    iq1 = g(IQ("suc a"))
    im = p.st("ax-mp", [p.st("sssucid", [], "a C_ suc a"), p.st("ssralv", [], "( a C_ suc a -> ( %s -> %s ) )" % (IQ("suc a"), IQ("a")))], "( %s -> %s )" % (IQ("suc a"), IQ("a")))
    iqa = c.st("mpd", [iq1, c.st("a1i", [im], "( %s -> %s )" % (IQ("suc a"), IQ("a")))], IQ("a"))
    ct = c.st("jca", [c.st("jca", [g("%s e. _om" % fJ), g("%s e. KEx" % MINt)], tstr(CT_t[0])), c.st("jca", [g(MS), g(NM(X0R, "M"))], tstr(CT_t[1]))], CT)
    xa = c.st("mpd", [c.st("jca", [ct, iqa], "( %s /\\ %s )" % (CT, IQ("a"))), pa], XC("a"))
    Tx = "if ( %s , %s , %s )" % (TR("a"), XS("a"), APP(XS("a"), "a"))
    xsu = c.st("syl", [sa, p.st("kmxrsuc", [], "( a e. _om -> %s = %s )" % (XS("suc a"), Tx))], "%s = %s" % (XS("suc a"), Tx))
    asn = c.st("syl", [sa, p.st("sucidg", [], "( a e. _om -> a e. suc a )")], "a e. suc a")
    iba = rsp_at(p, c, tv, "a", "suc a", IB, iq1, asn)
    ca = Ctx(p, (c.t, TR("a")))
    cha = [c.H, ca.H]
    ea = ca.st("eqtrd", [up(p, xsu, "%s = %s" % (XS("suc a"), Tx), cha), ca.st("syl", [ca.get(TR("a")), p.st("iftrue", [], "( %s -> %s = %s )" % (TR("a"), Tx, XS("a")))], "%s = %s" % (Tx, XS("a")))],
                 "%s = %s" % (XS("suc a"), XS("a")))
    ga = ca.st("mpbird", [up(p, xa, XC("a"), cha), ca.st("syl", [ea, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (XS("suc a"), XS("a"), XC("suc a"), XC("a")))], "( %s <-> %s )" % (XC("suc a"), XC("a")))], XC("suc a"))
    cb = Ctx(p, (c.t, "-. %s" % TR("a")))
    chb = [c.H, cb.H]
    AP = APP(XS("a"), "a")
    a_, b_ = XS("a"), k44i.IHT("a")
    assert AP == "<. 3o , <. %s , %s >. >." % (a_, b_)
    ihc = cb.st("mpd", [cb.get("-. %s" % TR("a")), up(p, iba, IB("a"), chb)], IHC("a"))
    ihK, ihN = cb.st("simpld", [ihc], "%s e. KEx" % b_), cb.st("simprd", [ihc], NM(b_, "M"))
    xa2 = up(p, xa, XC("a"), chb)
    xaK, xaN = cb.st("simpld", [xa2], "%s e. KEx" % a_), cb.st("simprd", [xa2], NM(a_, "M"))
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a_, b_, a_, b_, a_, b_)
    lb = cb.st("simp1d", [cb.st("syl2anc", [xaK, ihK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (a_, b_, BIN))], BIN)], "%s e. KEx" % AP)
    sMb = up(p, g(MS), MS, chb)
    nap = cb.st("mpbird", [cb.st("jca", [xaN, ihN], "( %s /\\ %s )" % (NM(a_, "M"), NM(b_, "M"))), nm_split(p, cb, "3o", a_, b_, "M", sMb, vx(p, a_), vx(p, b_))], NM(AP, "M"))
    eb = cb.st("eqtrd", [up(p, xsu, "%s = %s" % (XS("suc a"), Tx), chb), cb.st("syl", [cb.get("-. %s" % TR("a")), p.st("iffalse", [], "( -. %s -> %s = %s )" % (TR("a"), Tx, AP))], "%s = %s" % (Tx, AP))],
                 "%s = %s" % (XS("suc a"), AP))
    XAP = "( %s e. KEx /\\ %s )" % (AP, NM(AP, "M"))
    gb = cb.st("mpbird", [cb.st("jca", [lb, nap], XAP), cb.st("syl", [eb, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (XS("suc a"), AP, XC("suc a"), XAP))], "( %s <-> %s )" % (XC("suc a"), XAP))], XC("suc a"))
    xs = p.st("pm2.61dan", [ga, gb], "( %s -> %s )" % (c.H, XC("suc a")))
    s1 = p.st("ex", [xs], "( ( a e. _om /\\ %s ) -> %s )" % (PX("a"), PX("suc a")))
    stp = p.st("ex", [s1], "( a e. _om -> ( %s -> %s ) )" % (PX("a"), PX("suc a")))
    fin = p.st("finds", fcong + [base, stp], "( %s e. _om -> %s )" % (fJ, PX(fJ)))
    # at fJ
    cf = Ctx(p, KMNMXR_H)
    gf = cf.get
    d = rule_n(p, cf)
    jM, sM, sF, jo, sMM = d["jM"], d["sM"], d["sF"], d["jo"], d["sMM"]
    KSJ = "( KSb ` <. %s , suc J >. )" % Mm
    KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = J )" % (KSJ, Mm, Mm, KSJ)
    kr_ = cf.st("syl2anc", [sM, jM, p.st("ksbreg", [], "( ( %s e. _om /\\ J e. %s ) -> %s )" % (Mm, Mm, KR))], KR)
    kO = elnn_l(p, cf, KSJ, cf.st("simpld", [kr_], "%s e. %s" % (KSJ, Mm)), Mm, sM)
    A = d["A"]
    A.labs[KSJ] = kO
    assert FK == "( %s +o %s )" % (fJ, KSJ)
    miK = cf.st("syl", [A.mem(FK), p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (FK, MINt))], "%s e. KEx" % MINt)
    z0 = d["z0"]
    nx0 = knmba_at(p, cf, MINt, miK, fJ, sF, "(/)", z0, "M", sMM, nm_bv(p, cf, FK, "M", sMM))
    base = {"J e. _om": jo, "%s e. KEx" % Cs("J"): d["sC"], KPS(Cs("J"), NJc): d["kpC"], "%s e. _om" % fJ: sF, "%s e. _om" % NF: d["sNF"]}
    nmq = kasm.apply(p, cf, "kmiotst", k44j.KIOTST_H, k44j.KIOTST_C, base)
    g3v = pick(TOK | {tv})[0]
    base[k40c.G3] = k44s.g3_from_gc2(p, cf, gf(GC), g3v)
    base[SPKp] = rsp_at(p, cf, "j'", J, Mm, lambda j: tinst(SPKp, {"J": j}), gf(k45d.SPKA), jM)
    base[NM(Cs(J), "M")] = rsp_at(p, cf, "j'", J, Mm, lambda j: NM(Cs(j), "M"), gf(NMCA), jM)
    tgf = rsp_at(p, cf, "j'", J, Mm, lambda j: tinst(TGF, {"J": j}), gf(k45d.TGFA), jM)
    fv = pick(TOK | {tv, g3v} | set(tstr(KMNMIHR_H).split()) | set(KMNMIHR_C.split()))[0]
    GV = "g'"
    assert GV not in TOK and GV not in set(tstr(KMNMIHR_H).split())

    def piq(c2):
        ch = [cf.H, c2.H]
        tF = c2.get("%s e. %s" % (fv, fJ))
        NOR = k41h.NOREC("J", fv)
        c3 = Ctx(p, (c2.t, "-. %s" % TR(fv)))
        ch3 = ch + [c3.H]
        L3 = lambda lab_, st: up(p, lab_, st, ch3)
        nm = rsp_at(p, c3, "t", fv, fJ, lambda t: "( %s <-> %s )" % (TR(t), k41h.NOREC("J", t)), L3(nmq, k44j.KIOTST_C), up(p, tF, "%s e. %s" % (fv, fJ), [c2.H, c3.H]))
        nn_ = c3.st("mtbid", [c3.get("-. %s" % TR(fv)), nm], "-. %s" % NOR)
        b3 = {k_: L3(v_, k_) for k_, v_ in base.items()}
        b3["%s e. %s" % (fv, fJ)] = up(p, tF, "%s e. %s" % (fv, fJ), [c2.H, c3.H])
        kr = kasm.apply(p, c3, "kmnrrp", tinst(k42k.KNRRP_H, {"K": fv}), tsub(k42k.KNRRP_C, {"K": fv}), b3)
        tR = c3.st("mpd", [nn_, kr], "%s e. %s" % (fv, RPJ))
        b3["%s e. %s" % (fv, RPJ)] = tR
        TGl = k42h.TGk(fv)
        tgl = rsp_at(p, c3, "k", fv, RPJ, lambda k_: "%s e. %s" % (k42h.TGk(k_), NF), L3(tgf, TGF), tR)
        IHC_ = tsub(KMNMIHR_C, {"K": fv})
        BG = lambda e: "( %s = %s -> %s )" % (TGl, e, IHC_)

        def pg(cg):
            gN = cg.get("%s e. %s" % (GV, NF))
            ct = Ctx(p, (cg.t, "%s = %s" % (TGl, GV)))
            cht = ch3 + [cg.H, ct.H]
            gN2 = up(p, gN, "%s e. %s" % (GV, NF), [cg.H, ct.H])
            fxg = {k_: up(p, v_, k_, [c3.H, cg.H, ct.H]) for k_, v_ in b3.items()}
            fxg["%s = %s" % (TGl, GV)] = ct.get("%s = %s" % (TGl, GV))
            fxg["( R ` %s ) e. _om" % GV] = rsp_at(p, ct, "e", GV, NF, lambda e: "( R ` %s ) e. _om" % e, up(p, gf(RA), RA, cht), gN2)
            fxg["( R ` %s ) e. M" % GV] = rsp_at(p, ct, "e", GV, NF, lambda e: "( R ` %s ) e. M" % e, up(p, gf(RAM), RAM, cht), gN2)
            QG = tsub("%s e. _om" % QE, {"E": GV})
            fxg[QG] = ct.st("simp2d", [rsp_at(p, ct, "e", GV, NF, k45d.BDF, up(p, gf(FORM), FORM, cht), gN2)], QG)
            KH = tinst(KMNMIHR_H, {"K": fv, "E": GV})
            miss = kasm.missing(ct, KH, fxg)
            assert not miss, [m_[:200] for m_ in miss]
            rr = kasm.apply(p, ct, "kmnmihr", KH, IHC_, fxg)
            return p.st("ex", [rr], "( %s -> %s )" % (cg.H, BG(GV)))
        alg = ral_intro(p, c3, GV, GV, NF, BG, pg)
        r = c3.st("mpd", [c3.st("eqidd", [], "%s = %s" % (TGl, TGl)), rsp_at(p, c3, GV, TGl, NF, BG, alg, tgl)], IHC_)
        return p.st("ex", [r], "( %s -> %s )" % (c2.H, IB(fv)))
    iq = ral_intro(p, cf, tv, fv, fJ, IB, piq)
    ctf = cf.st("jca", [cf.st("jca", [sF, miK], tstr(CT_t[0])), cf.st("jca", [sMM, nx0], tstr(CT_t[1]))], CT)
    cf.st("mpd", [cf.st("jca", [ctf, iq], "( %s /\\ %s )" % (CT, IQ(fJ))), cf.st("syl", [sF, fin], PX(fJ))], KMNMXR_C)
    p.done()


# ------------------------------------------------------------------ kmnmrh
KMNMRH_H = grp(KMNMR_L + ["R e. _V", RA, RAM])
RH_ = k45f.RH_
RHm = k45f.RHm


def gen_kmnmrh():
    p = P("kmnmrh", "The right side of rule ` J ` of a mutual block with the recursors named ` R ` mentions only the names of the formers' and constructors' types, the formers' and "
          "constructors' names and the recursors' names.")
    c = Ctx(p, KMNMRH_H)
    g = c.get
    d = rule_n(p, c)
    kN, sMM = d["kN"], d["sMM"]
    xr = kasm.apply(p, c, "kmnmxr", KMNMXR_H, KMNMXR_C, {})
    xK, xN = c.st("simpld", [xr], "%s e. KEx" % XRm), c.st("simprd", [xr], NM(XRm, "M"))
    t = tel_atx(p, c, d, XRm, xK)
    nt = tel_nm(p, c, XRm, xK, xN)
    TX = TELm(XRm)
    assert RHm == KPL(TX, NL)
    cp = knmpl_at(p, c, TX, t["tK"], NL, kN, t["tkp"], "M", sMM)
    nr = c.st("mpbird", [nt, c.st("eqeq1d", [cp], "( %s <-> %s )" % (NM(RHm, "M"), NM(TX, "M")))], NM(RHm, "M"))
    e = c.st("syl3anc", [g("R e. _V"), g("D e. _V"), d["jo"], p.st("kmrhval", [], "( ( R e. _V /\\ D e. _V /\\ J e. _om ) -> %s = %s )" % (RH_, RHm))], "%s = %s" % (RH_, RHm))
    c.st("mpbird", [nr, nm_eq(p, c, e, RH_, RHm, "M")], NM(RH_, "M"))
    p.done()


if __name__ == "__main__":
    gen_kmnmtl()
    gen_kmnmry()
    gen_kmnmrl()
    gen_kmnmihr()
    gen_kmnmxr()
    gen_kmnmrh()
    open("k46b.msrc", "w").write("\n".join(kh.L) + "\n")
