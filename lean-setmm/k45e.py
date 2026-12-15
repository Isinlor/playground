#!/usr/bin/env python3
"""Step 4c, M5 (k45, fifth part): the telescope, the type and the left side
of rule ` J ` of a mutual block are closed ( k30z's ` kcltlr ` , ` kclryr ` ,
` kclrlr ` for a mutual block).  ` kmcltl ` : the rule telescope ending in a
body closed below the rule's binders is closed ( ` kmtel ` with the shape
hypotheses and the closed recursor type from ` kmclrtr ` at the owner of
` J ` ); ` kmclry ` , ` kmclrl ` : the rule's type and left side are closed
expressions ( ` kmryval ` , ` kmrlval ` ).  Writes k45e.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import KPS, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, RC, RS, SPA
from k16c import KIl
from k16d import kps_le_n, elnn_l
from k18a import BA, KPL, CLv, cl_eq, node_split, kcltel_at, kclrc_at, kclba_at, kclrs_at, kclpl_at, kplex_at, TELR
from k18b import vx, cl_depth, cl_bv, ex_ba, ex_bv
from k30e import RECt, US1, us1_klo
from k41h import Pp, NF, Mm, Cs, Ks, Os, Qe, USp, MOFF
from k41f import KMRTGSH_H, KMRTGSH_C, R1, NRm, RTGm
import k41a
import k42h
import k43b
import k44a
import k44b
import k44f
import k44m
import k44t
import k45d
from k44b import kmlfsp_at, LO1, NFM, SPM, NL, LFJ, OJ, QJ, NJc, J, fJ, X3
from k45a import cl_com, ex_com, cl_inslm
from k17c import bdex_at
from k45b import pick
from k45d import KMCLRTR_L, KMCLRTR_H, KMCLRTR_C, SHm, TB2, kmidx_at
from karith import Arith

grp, conj_split = k44m.grp, k44m.conj_split
TB = k44f.TB
Bs = k41a.Bs
GC, GCo, OWN = k43b.GC, k43b.GCo, k43b.OWN
A_, Q_ = k42h.Dq["A"], k42h.Dq["Q"]
FORM = k42h.FORM
BDF = k45d.BDF
RT = TB(RTGm)
NR = TB(NRm)
SHJ = TB(tstr(KMRTGSH_H))
assert tinst(SHm, {"E": OJ}) == SHJ and tinst(TB2(RTGm), {"E": OJ}) == RT
TELm = lambda Y: tinst(TB(k44b.TEL("Y@")), {"Y@": Y})
KTELm_H = TB(k44b.KMTEL_H)
TL1m, TL2m, TL3m = [TB(x) for x in (k44b.TL1, k44b.TL2, k44b.TL3)]
TLOUTm = "( %s /\\ %s /\\ %s )" % (TL1m, TL2m, TL3m)
KMCLR_L = [x for x in KMCLRTR_L if x != "E e. %s" % NF] + ["J e. %s" % Mm]
KMCLR_H = grp(KMCLR_L)
BV = "V"
assert BV not in set(tstr(KMCLR_H).split())
KMCLTL_H = grp(KMCLR_L + ["%s e. KEx" % BV, CL(BV, NL)])
KMCLTL_C = CL(TELm(BV), "(/)")
RO = "( R ` %s )" % OJ
KMCLRL_H = grp(KMCLR_L + ["R e. _V", "%s e. _om" % RO])
CODm, MAJm, MOm, FMm, KSB, CJm = k44t.CODt, k44t.MAJt, k44t.MOm, k44t.FMm, k44t.KSB, k44t.CJm
LBr, YBr = k44t.LBr, k44t.YBr
HRECm = BA(RECt(RO), SPM, fJ)
assert LBr == "<. 3o , <. %s , %s >. >." % (RS(CODm, QJ, HRECm), MAJm) and YBr == "<. 3o , <. %s , %s >. >." % (RS(CODm, QJ, MOm), MAJm)
RLm, RYm = k44a.RLm, k44a.RYm
assert RLm == KPL(TELm(LBr), NL) and RYm == TELm(YBr)
RL_ = "( ( R KMrl D ) ` J )"
RY_ = "( D KMry J )"
CLE = lambda e: "( %s e. KEx /\\ %s )" % (e, CL(e, "(/)"))


def rule_m(p, c):
    """the facts of rule J in a context containing KMCLR_L"""
    g = c.get
    sP, sNF, sM, jM = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("%s e. _om" % Mm), g("J e. %s" % Mm)
    d = dict(sP=sP, sNF=sNF, sM=sM, jM=jM)
    own = rsp_at(p, c, "o", J, Mm, lambda o: "%s e. %s" % (Os(o), NF), g(OWN), jM)
    d["own"] = own
    sQ = c.st("simp2d", [rsp_at(p, c, "e", OJ, NF, BDF, g(FORM), own)], "%s e. _om" % QJ)
    d["sQ"] = sQ
    gcj = rsp_at(p, c, "j'", J, Mm, GCo, g(GC), jM)
    jo = elnn_l(p, c, J, jM, Mm, sM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), QJ)))
    sK, kpC, spB = c.st("simp1d", [g2], "%s e. _om" % Ks(J)), c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), QJ))
    d.update(jo=jo, sF=sF, sK=sK, sC=sC, kpC=kpC)
    KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (KSB, NF, NF, KSB, OJ)
    ksN = c.st("simpld", [c.st("syl2anc", [sNF, own, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (NF, OJ, NF, KR))], KR)], "%s e. %s" % (KSB, NF))
    ksO = elnn_l(p, c, KSB, ksN, NF, sNF)
    d["ksN"] = ksN
    A = Arith(p, c, {Pp: sP, QJ: sQ, Mm: sM, NF: sNF, fJ: sF, J: jo, KSB: ksO})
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
    # the fields' telescope is closed below the parameters, the motives and the minor premises
    clC = rsp_at(p, c, "j'", J, Mm, lambda j: CL(Cs(j), "(/)"), g(k45d.CLCA), jM)
    kpCP = kps_le_n(p, c, Cs(J), Pp, NJc, None, None, A.le(Pp, NJc), kpC)
    di = k44f.kdminsl_m(p, c, Cs(J), sC, Pp, sP, kpCP)
    clCp = cl_inslm(p, c, Cs(J), sC, "(/)", z0, clC)
    Cp = k44b.Cp(J)
    bcK = bdex_at(p, c, Cp, di["K"], Pp, sP, di["kps"])
    clbd = c.st("syl3anc", [di["K"], c.st("jca", [sP, di["kps"]], "( %s e. _om /\\ %s )" % (Pp, KPS(Cp, Pp))), clCp,
                            p.st("kclbd", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ %s ) /\\ %s ) -> %s )" % (Cp, Pp, KPS(Cp, Pp), CL(Cp, "(/)"), CL(BD(Cp, Pp), Pp)))], CL(BD(Cp, Pp), Pp))
    SMP = "( %s +o %s )" % (NFM, Pp)
    cll = c.st("syl3anc", [c.st("jca", [bcK, A.mem(NFM)], "( %s e. KEx /\\ %s e. _om )" % (BD(Cp, Pp), NFM)), c.st("jca", [z0, sP], "( (/) e. _om /\\ %s e. _om )" % Pp), clbd,
                           p.st("kcllift", [], "( ( ( %s e. KEx /\\ %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (BD(Cp, Pp), NFM, Pp, CL(BD(Cp, Pp), Pp), CL(LFJ, SMP)))], CL(LFJ, SMP))
    kS = A.mem(SPM)
    d["kS"] = kS
    clL = cl_depth(p, c, LFJ, SMP, SPM, A.eq(SMP, SPM), cll)
    tv = c.st("mpbid", [clL, kcltel_at(p, c, LFJ, d["lK"], fJ, sF, d["kpL"], SPM, kS)], TELR(LFJ, SPM, fJ))
    d["dL"] = c.st("simpld", [tv], "A. o e. %s %s" % (fJ, CL(DM(LFJ, "o"), "( %s +o o )" % SPM)))
    assert CODm == BD(LFJ, fJ)
    d["clCOD"] = c.st("simprd", [tv], CL(CODm, NL))
    kN = A.mem(NL)
    d["kN"] = kN
    # the major premise
    cjK = ex_com(p, c, Ks(J), sK)
    K2 = "( ( %s +o %s ) +o %s )" % (fJ, Mm, NF)
    in1 = kclba_at(p, c, CJm, cjK, Pp, sP, K2, A.mem(K2), NL, kN, cl_com(p, c, Ks(J), NL, kN), A.le("( %s +o %s )" % (K2, Pp), NL))
    B1 = BA(CJm, Pp, K2)
    b1K = ex_ba(p, c, CJm, cjK, Pp, sP, K2, A.mem(K2))
    assert MAJm == BA(B1, fJ, "(/)")
    d["cMAJ"] = kclba_at(p, c, B1, b1K, fJ, sF, "(/)", z0, NL, kN, in1, A.le("( (/) +o %s )" % fJ, NL))
    d["majK"] = ex_ba(p, c, B1, b1K, fJ, sF, "(/)", z0)
    # the shape hypotheses and the closed recursor type at the owner
    mO = {"E": OJ}
    fx = {"%s e. %s" % (OJ, NF): own}
    kr = kasm.apply(p, c, "kmclrtr", tinst(KMCLRTR_H, mO), tinst(KMCLRTR_C, mO), fx)
    d["sh"] = c.st("simpld", [kr], SHJ)
    d["crt"] = c.st("simprd", [kr], CL(RT, "(/)"))
    return d




def rs_ex(p, c, d, H_, Hl):
    """( H -> RS(CODm, QJ, H) e. KEx ) through kirs at R0"""
    SRT = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)
    srt = c.st("3jca", [c.get("S e. %s" % D1), c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), c.get("T e. %s" % D3)], SRT)
    ARG = "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (CODm, KIl("( %s KAg w )" % CODm, R0, "S", "T"))
    KR = "( %s e. KEx /\\ %s = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (RS(CODm, QJ, H_), KIl(RS(CODm, QJ, H_), R0, "S", "T"), KIl(H_, R0, "S", "T"), QJ, ARG)
    lab = c.st("syl2anc", [c.st("jca", [srt, Hl], "( %s /\\ %s e. KEx )" % (SRT, H_)), c.st("3jca", [d["cK"], d["sQ"], d["spa"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CODm, QJ, SPA(CODm, QJ))),
                           p.st("kirs", [], "( ( ( %s /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (SRT, H_, CODm, QJ, SPA(CODm, QJ), KR))], KR)
    return c.st("simpld", [lab], "%s e. KEx" % RS(CODm, QJ, H_))


def app_body(p, c, d, H_, Hl, clH):
    """the body <. 3o , <. RS(CODm, QJ, H) , MAJm >. >. : ( H -> it e. KEx ) and ( H -> it is closed below NL )"""
    X = "<. 3o , <. %s , %s >. >." % (RS(CODm, QJ, H_), MAJm)
    rK = rs_ex(p, c, d, H_, Hl)
    BIN = "( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (X, RS(CODm, QJ, H_), MAJm, RS(CODm, QJ, H_), MAJm)
    xK = c.st("simp1d", [c.st("syl2anc", [rK, d["majK"], p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (RS(CODm, QJ, H_), MAJm, BIN))], BIN)], "%s e. KEx" % X)
    crs = kclrs_at(p, c, CODm, d["cK"], QJ, d["sQ"], d["spa"], H_, Hl, NL, d["kN"], d["clCOD"], clH)
    cx = c.st("mpbird", [c.st("jca", [crs, d["cMAJ"]], "( %s /\\ %s )" % (CL(RS(CODm, QJ, H_), NL), CL(MAJm, NL))), node_split(p, c, "3o", RS(CODm, QJ, H_), MAJm, NL, d["kN"], vx(p, RS(CODm, QJ, H_)), vx(p, MAJm))], CL(X, NL))
    return xK, cx


def tel_atx(p, c, d, Y, Yl):
    """the facts of kmtel at Y in a context containing KMCLR_L"""
    lab = kasm.apply(p, c, "kmtel", tinst(KTELm_H, {"Y": Y}), tsub(TLOUTm, {"Y": Y}), {"%s e. KEx" % Y: Yl, SHJ: d["sh"]})
    T1, T2 = [tsub(x, {"Y": Y}) for x in (TL1m, TL2m)]
    t1, t2 = c.st("simp1d", [lab], T1), c.st("simp2d", [lab], T2)
    return dict(teq=c.st("simp1d", [t1], "%s = %s" % (TELm(Y), RC(RT, SPM, X3(Y)))), x3K=c.st("simp2d", [t1], "%s e. KEx" % X3(Y)), kpX3=c.st("simp3d", [t1], KPS(X3(Y), fJ)),
                tK=c.st("simp1d", [t2], "%s e. KEx" % TELm(Y)), tkp=c.st("simp2d", [t2], KPS(TELm(Y), NL)), tbd=c.st("simp3d", [t2], "%s = %s" % (BD(TELm(Y), NL), Y)))


def tel_cl(p, c, Y, Yl, clY):
    return kasm.apply(p, c, "kmcltl", tinst(KMCLTL_H, {BV: Y}), CL(TELm(Y), "(/)"), {"%s e. KEx" % Y: Yl, CL(Y, NL): clY})


def gen_kmcltl():
    p = P("kmcltl", "The telescope of rule ` J ` of a mutual block whose body is closed below the rule's binders is closed.")
    c = Ctx(p, KMCLTL_H)
    g = c.get
    d = rule_m(p, c)
    A, z0, kS = d["A"], d["z0"], d["kS"]
    sY = g("%s e. KEx" % BV)
    t = tel_atx(p, c, d, BV, sY)
    kr = kasm.apply(p, c, "kmrtgsh", TB(KMRTGSH_H), TB(KMRTGSH_C), {SHJ: d["sh"]})
    r1 = c.st("simp1d", [kr], TB(R1))
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RT), c.st("simprd", [r1], KPS(RT, NR))
    crt = d["crt"]
    A.labs[QJ] = d["sQ"]
    kpRS = kps_le_n(p, c, RT, SPM, NR, None, None, A.le(SPM, NR), kpRT)
    tvr = c.st("mpbid", [crt, kcltel_at(p, c, RT, rtK, SPM, kS, kpRS, "(/)", z0)], TELR(RT, "(/)", SPM))
    drt = c.st("simpld", [tvr], "A. o e. %s %s" % (SPM, CL(DM(RT, "o"), "( (/) +o o )")))
    rcx = kclrc_at(p, c, LFJ, d["lK"], fJ, d["sF"], d["kpL"], BV, sY, SPM, kS)
    cx3 = c.st("mpbird", [c.st("jca", [d["dL"], g(CL(BV, NL))], "( A. o e. %s %s /\\ %s )" % (fJ, CL(DM(LFJ, "o"), "( %s +o o )" % SPM), CL(BV, NL))), rcx], CL(X3(BV), SPM))
    rct = kclrc_at(p, c, RT, rtK, SPM, kS, kpRS, X3(BV), t["x3K"], "(/)", z0)
    Z0 = "( (/) +o %s )" % SPM
    cx30 = cl_depth(p, c, X3(BV), SPM, Z0, A.eq(SPM, Z0), cx3)
    crc = c.st("mpbird", [c.st("jca", [drt, cx30], "( A. o e. %s %s /\\ %s )" % (SPM, CL(DM(RT, "o"), "( (/) +o o )"), CL(X3(BV), Z0))), rct], CL(RC(RT, SPM, X3(BV)), "(/)"))
    c.st("mpbird", [crc, cl_eq(p, c, t["teq"], TELm(BV), RC(RT, SPM, X3(BV)), "(/)")], KMCLTL_C)
    p.done()


def gen_kmclry():
    p = P("kmclry", "The type of rule ` J ` of a mutual block with closed types is a closed expression.")
    c = Ctx(p, KMCLR_H)
    g = c.get
    d = rule_m(p, c)
    A = d["A"]
    FMN = "( ( %s +o %s ) +o %s )" % (fJ, Mm, NF)
    FM0 = "( %s +o %s )" % (fJ, Mm)
    fa = c.st("syl3anc", [A.mem(KSB), d["sNF"], A.mem(FM0), p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (KSB, NF, FM0, KSB, NF, FM0, KSB, FM0, NF))],
               "( %s e. %s <-> %s e. %s )" % (KSB, NF, FMm, FMN))
    fm1 = c.st("mpbid", [d["ksN"], fa], "%s e. %s" % (FMm, FMN))
    fm2 = c.st("sseldd", [A.le(FMN, NL), fm1], "%s e. %s" % (FMm, NL))
    moK = ex_bv(p, c, FMm, A.mem(FMm))
    yK, cy = app_body(p, c, d, MOm, moK, cl_bv(p, c, FMm, NL, fm2, d["kN"]))
    t = tel_atx(p, c, d, YBr, yK)
    ct = tel_cl(p, c, YBr, yK, cy)
    e = c.st("syl2anc", [g("D e. _V"), d["jo"], p.st("kmryval", [], "( ( D e. _V /\\ J e. _om ) -> %s = %s )" % (RY_, RYm))], "%s = %s" % (RY_, RYm))
    c.st("jca", [c.st("eqeltrd", [e, t["tK"]], "%s e. KEx" % RY_), c.st("mpbird", [ct, cl_eq(p, c, e, RY_, RYm, "(/)")], CL(RY_, "(/)"))], CLE(RY_))
    p.done()


def gen_kmclrl():
    p = P("kmclrl", "The left side of rule ` J ` of a mutual block with the recursors named ` R ` and closed types is a closed expression.")
    c = Ctx(p, KMCLRL_H)
    g = c.get
    d = rule_m(p, c)
    A, z0 = d["A"], d["z0"]
    sR, rV = g("%s e. _om" % RO), g("R e. _V")
    recK = c.st("syl2anc", [sR, c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, k44b.KLO)), p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (RO, US1, k44b.KLO, RECt(RO)))], "%s e. KEx" % RECt(RO))
    u1 = p.st("elexi", [us1_klo(p)], "%s e. _V" % US1)
    crec = c.st("syl", [d["kN"], p.st("kclcv", [p.st("fvex", [], "%s e. _V" % RO), u1], "( %s e. _om -> %s = 1o )" % (NL, CLv(RECt(RO), NL)))], CL(RECt(RO), NL))
    chr_ = kclba_at(p, c, RECt(RO), recK, SPM, d["kS"], fJ, d["sF"], NL, d["kN"], crec, A.le("( %s +o %s )" % (fJ, SPM), NL))
    hrK = ex_ba(p, c, RECt(RO), recK, SPM, d["kS"], fJ, d["sF"])
    lK, cl_ = app_body(p, c, d, HRECm, hrK, chr_)
    t = tel_atx(p, c, d, LBr, lK)
    ct = tel_cl(p, c, LBr, lK, cl_)
    cp = kclpl_at(p, c, TELm(LBr), t["tK"], NL, d["kN"], t["tkp"], "(/)", z0)
    cr = c.st("mpbird", [ct, c.st("eqeq1d", [cp], "( %s <-> %s )" % (CL(RLm, "(/)"), CL(TELm(LBr), "(/)")))], CL(RLm, "(/)"))
    rK = kplex_at(p, c, TELm(LBr), t["tK"], NL, d["kN"], t["tkp"])
    e = c.st("syl3anc", [rV, g("D e. _V"), d["jo"], p.st("kmrlval", [], "( ( R e. _V /\\ D e. _V /\\ J e. _om ) -> %s = %s )" % (RL_, RLm))], "%s = %s" % (RL_, RLm))
    c.st("jca", [c.st("eqeltrd", [e, rK], "%s e. KEx" % RL_), c.st("mpbird", [cr, cl_eq(p, c, e, RL_, RLm, "(/)")], CL(RL_, "(/)"))], CLE(RL_))
    p.done()


if __name__ == "__main__":
    gen_kmcltl()
    gen_kmclry()
    gen_kmclrl()
    open("k45e.msrc", "w").write("\n".join(kh.L) + "\n")
