#!/usr/bin/env python3
"""Step 4a (k18, third part): the telescope of rule ` J ` is closed when its
body is ( kcltl ); the left side, the right side and the type of rule ` J `
are closed expressions ( kclrl , kclrh , kclry ); hence by kdefcl0 the rule
holds at every tail ( kiotaf ), the model condition of ` KMod ` for the rule.
Writes k18c.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import KPS, trep, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC, SPA, RS, LIFT, INSL
from k16b import HD_t, GC, GCo, Cp, Cs, Fs, Ks, Bs, USp, KLO, Pp, Qq, Mm, RTp, NR
from k16c import KIl
from k16d import elnn_l, kps_le_n
from k15b import R0
from k17c import kdminsl_at, bdex_at, ksb_om, KSJ, us1_klo, KIOTA_H
from k17a import (J, fJ, NL, LFJ, CODt, CJt, MAJt, RECt, HREC, LBt, MOt, YBt, MINt, RBt, TEL, RLt, RHt, RYt, X3, SPM, KTEL_H,
                  klfsp_at, LO1, LO2, IT2L, NJc, rtsh_at, US1)
from k17d import RL_, RH_, RY_, W0, KIOTA
from k18a import BA, KPL, CLv, cl_eq, node_split, kcltel_at, kclrc_at, kclba_at, kclrs_at, kclpl_at, kplex_at, TELR
from k18b import CLH, KCLRT_H, vx, cl_insl, cl_depth, cl_bv, cl_co, ex_co, ex_ba, ex_bv
from karith import Arith

KCLTL_H = (KTEL_H, (CLH, CL("Y", NL)))
KCLRH_H = (KCLRT_H, "J e. %s" % Mm)
KCLRL_H = (KCLRT_H, ("J e. %s" % Mm, "R e. _om"))
CLE = lambda e: "( %s e. KEx /\\ %s )" % (e, CL(e, "(/)"))


def rule_common(p, c):
    """facts in a context containing HD_t, J e. M and CLH"""
    g = c.get
    sP, sQ, sM, gc, jM = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g(GC), g("J e. %s" % Mm)
    d = dict(sP=sP, sQ=sQ, sM=sM, jM=jM)
    gcj = rsp_at(p, c, "j'", J, Mm, GCo, gc, jM)
    jo = elnn_l(p, c, J, jM, Mm, sM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), Qq)))
    sK, kpC, spB = c.st("simp1d", [g2], "%s e. _om" % Ks(J)), c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), Qq))
    d.update(jo=jo, sF=sF, sK=sK)
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM, fJ: sF, J: jo})
    d["A"] = A
    z0 = A.mem("(/)")
    d["z0"] = z0
    lf = klfsp_at(p, c, Mm, sM, [sP, sQ, sC, sF, kpC, spB])
    lo1, lo2 = c.st("simp1d", [lf], trep(LO1, "L", Mm)), c.st("simp2d", [lf], trep(LO2, "L", Mm))
    d["lK"], d["kpL"], d["cK"] = c.st("simp1d", [lo1], "%s e. KEx" % LFJ), c.st("simp2d", [lo1], KPS(LFJ, fJ)), c.st("simp3d", [lo1], "%s e. KEx" % CODt)
    IT2 = lambda o: trep(IT2L(o), "L", Mm)
    sp2 = c.st("simprd", [lo2], "A. o e. %s %s" % (Qq, IT2("o")))
    d["spa"] = ral_intro(p, c, "o", "c", Qq, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (CODt, o),
                         lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", "c", Qq, IT2, up(p, sp2, "A. o e. %s %s" % (Qq, IT2("o")), [c.H, c2.H]), c2.get("c e. %s" % Qq))], "( 1st ` ( %s KSp c ) ) = 3o" % CODt))
    # the fields' telescope is closed below the parameters, the motive and the minor premises
    clC = rsp_at(p, c, "j'", J, Mm, lambda j: CL(Cs(j), "(/)"), g(CLH[1]), jM)
    kpCP = kps_le_n(p, c, Cs(J), Pp, NJc, None, None, A.le(Pp, NJc), kpC)
    di = kdminsl_at(p, c, Cs(J), sC, Pp, sP, kpCP)
    clCp = cl_insl(p, c, Cs(J), sC, "(/)", z0, clC)
    bcK = bdex_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"])
    clbd = c.st("syl3anc", [di["K"], c.st("jca", [sP, di["kps"]], "( %s e. _om /\\ %s )" % (Pp, KPS(Cp(J), Pp))), clCp,
                            p.st("kclbd", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ %s ) /\\ %s ) -> %s )" % (Cp(J), Pp, KPS(Cp(J), Pp), CL(Cp(J), "(/)"), CL(BD(Cp(J), Pp), Pp)))], CL(BD(Cp(J), Pp), Pp))
    assert LFJ == LIFT(BD(Cp(J), Pp), "suc %s" % Mm, "(/)")
    SMP = "( suc %s +o %s )" % (Mm, Pp)
    cll = c.st("syl3anc", [c.st("jca", [bcK, A.mem("suc %s" % Mm)], "( %s e. KEx /\\ suc %s e. _om )" % (BD(Cp(J), Pp), Mm)), c.st("jca", [z0, sP], "( (/) e. _om /\\ %s e. _om )" % Pp), clbd,
                           p.st("kcllift", [], "( ( ( %s e. KEx /\\ suc %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (BD(Cp(J), Pp), Mm, Pp, CL(BD(Cp(J), Pp), Pp), CL(LFJ, SMP)))], CL(LFJ, SMP))
    kS = A.mem(SPM)
    d["kS"] = kS
    clL = cl_depth(p, c, LFJ, SMP, SPM, A.eq(SMP, SPM), cll)
    tv = c.st("mpbid", [clL, kcltel_at(p, c, LFJ, d["lK"], fJ, sF, d["kpL"], SPM, kS)], TELR(LFJ, SPM, fJ))
    assert NL == "( %s +o %s )" % (SPM, fJ)
    d["dL"] = c.st("simpld", [tv], "A. o e. %s %s" % (fJ, CL(DM(LFJ, "o"), "( %s +o o )" % SPM)))
    d["clCOD"] = c.st("simprd", [tv], CL(CODt, NL))
    kN = A.mem(NL)
    d["kN"] = kN
    # the major premise
    cjK = ex_co(p, c, Ks(J), sK)
    K2 = "suc ( %s +o %s )" % (fJ, Mm)
    in1 = kclba_at(p, c, CJt, cjK, Pp, sP, K2, A.mem(K2), NL, kN, cl_co(p, c, Ks(J), USp, NL, kN), A.le("( %s +o %s )" % (K2, Pp), NL))
    B1 = BA(CJt, Pp, K2)
    b1K = ex_ba(p, c, CJt, cjK, Pp, sP, K2, A.mem(K2))
    assert MAJt == BA(B1, fJ, "(/)")
    d["cMAJ"] = kclba_at(p, c, B1, b1K, fJ, sF, "(/)", z0, NL, kN, in1, A.le("( (/) +o %s )" % fJ, NL))
    d["majK"] = ex_ba(p, c, B1, b1K, fJ, sF, "(/)", z0)
    return d


def rs_ex(p, c, d, H_, Hl):
    """( H -> RS(CODt, Q, H) e. KEx ) through kirs at R0"""
    SRT = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)
    srt = c.st("3jca", [c.get("S e. %s" % D1), c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), c.get("T e. %s" % D3)], SRT)
    ARG = "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (CODt, KIl("( %s KAg w )" % CODt, R0, "S", "T"))
    KR = "( %s e. KEx /\\ %s = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (RS(CODt, Qq, H_), KIl(RS(CODt, Qq, H_), R0, "S", "T"), KIl(H_, R0, "S", "T"), Qq, ARG)
    lab = c.st("syl2anc", [c.st("jca", [srt, Hl], "( %s /\\ %s e. KEx )" % (SRT, H_)), c.st("3jca", [d["cK"], d["sQ"], d["spa"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CODt, Qq, SPA(CODt, Qq))),
                           p.st("kirs", [], "( ( ( %s /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (SRT, H_, CODt, Qq, SPA(CODt, Qq), KR))], KR)
    return c.st("simpld", [lab], "%s e. KEx" % RS(CODt, Qq, H_))


def app_body(p, c, d, H_, Hl, clH):
    """the body <. 3o , <. RS(CODt, Q, H) , MAJt >. >. : ( H -> it e. KEx ) and ( H -> it is closed below NL )"""
    X = "<. 3o , <. %s , %s >. >." % (RS(CODt, Qq, H_), MAJt)
    rK = rs_ex(p, c, d, H_, Hl)
    BIN = "( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (X, RS(CODt, Qq, H_), MAJt, RS(CODt, Qq, H_), MAJt)
    xK = c.st("simp1d", [c.st("syl2anc", [rK, d["majK"], p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (RS(CODt, Qq, H_), MAJt, BIN))], BIN)], "%s e. KEx" % X)
    crs = kclrs_at(p, c, CODt, d["cK"], Qq, d["sQ"], d["spa"], H_, Hl, NL, d["kN"], d["clCOD"], clH)
    cx = c.st("mpbird", [c.st("jca", [crs, d["cMAJ"]], "( %s /\\ %s )" % (CL(RS(CODt, Qq, H_), NL), CL(MAJt, NL))), node_split(p, c, "3o", RS(CODt, Qq, H_), MAJt, NL, d["kN"], vx(p, RS(CODt, Qq, H_)), vx(p, MAJt))], CL(X, NL))
    return xK, cx


def tel_cl(p, c, Y, Yl, clY):
    """( H -> CL(TEL(Y), (/)) ) through kcltl"""
    KH = trep(tstr(KTEL_H), "Y", Y)
    H = trep(tstr(KCLTL_H), "Y", Y)
    h = c.st("jca", [c.st("jca", [c.get(tstr(HD_t)), c.st("jca", [c.get("J e. %s" % Mm), Yl], "( J e. %s /\\ %s e. KEx )" % (Mm, Y))], KH),
                     c.st("jca", [c.get(tstr(CLH)), clY], "( %s /\\ %s )" % (tstr(CLH), CL(Y, NL)))], H)
    return c.st("syl", [h, p.st("kcltl", [], "( %s -> %s )" % (H, CL(TEL(Y), "(/)")))], CL(TEL(Y), "(/)"))


def tel_facts(p, c, Y, Yl):
    from k17d import tel_at
    return tel_at(p, c, Y, Yl)


# ------------------------------------------------------------------ kcltl
def gen_kcltl():
    p = P("kcltl", "The telescope of rule ` J ` whose body is closed below the rule's binders is closed.")
    c = Ctx(p, KCLTL_H)
    g = c.get
    d = rule_common(p, c)
    A, z0, kS = d["A"], d["z0"], d["kS"]
    sY = g("Y e. KEx")
    t = tel_facts(p, c, "Y", sY)
    f = rtsh_at(p, c)
    kr = c.st("syl", [g("D e. _V"), p.st("krtp", [], "( D e. _V -> ( KRt ` D ) = %s )" % RTp)], "( KRt ` D ) = %s" % RTp)
    ckr = c.st("syl", [c.st("jca", [g(tstr(HD_t)), g(tstr(CLH))], tstr(KCLRT_H)), p.st("kclrt", [], "( %s -> %s )" % (tstr(KCLRT_H), CL("( KRt ` D )", "(/)")))], CL("( KRt ` D )", "(/)"))
    crt = c.st("mpbid", [ckr, cl_eq(p, c, kr, "( KRt ` D )", RTp, "(/)")], CL(RTp, "(/)"))
    kpRS = kps_le_n(p, c, RTp, SPM, NR, None, None, A.le(SPM, NR), f["kpRT"])
    tvr = c.st("mpbid", [crt, kcltel_at(p, c, RTp, f["rtK"], SPM, kS, kpRS, "(/)", z0)], TELR(RTp, "(/)", SPM))
    drt = c.st("simpld", [tvr], "A. o e. %s %s" % (SPM, CL(DM(RTp, "o"), "( (/) +o o )")))
    rcx = kclrc_at(p, c, LFJ, d["lK"], fJ, d["sF"], d["kpL"], "Y", sY, SPM, kS)
    cx3 = c.st("mpbird", [c.st("jca", [d["dL"], g(CL("Y", NL))], "( A. o e. %s %s /\\ %s )" % (fJ, CL(DM(LFJ, "o"), "( %s +o o )" % SPM), CL("Y", NL))), rcx], CL(X3("Y"), SPM))
    rct = kclrc_at(p, c, RTp, f["rtK"], SPM, kS, kpRS, X3("Y"), t["x3K"], "(/)", z0)
    Z0 = "( (/) +o %s )" % SPM
    cx30 = cl_depth(p, c, X3("Y"), SPM, Z0, A.eq(SPM, Z0), cx3)
    crc = c.st("mpbird", [c.st("jca", [drt, cx30], "( A. o e. %s %s /\\ %s )" % (SPM, CL(DM(RTp, "o"), "( (/) +o o )"), CL(X3("Y"), Z0))), rct], CL(RC(RTp, SPM, X3("Y")), "(/)"))
    c.st("mpbird", [crc, cl_eq(p, c, t["teq"], TEL("Y"), RC(RTp, SPM, X3("Y")), "(/)")], CL(TEL("Y"), "(/)"))
    p.done()


# ------------------------------------------------------------------ the three terms
def gen_kclry():
    p = P("kclry", "The type of rule ` J ` of the recursor of a declaration with closed types is a closed expression.")
    c = Ctx(p, KCLRH_H)
    g = c.get
    d = rule_common(p, c)
    A = d["A"]
    FM = "( %s +o %s )" % (fJ, Mm)
    moK = ex_bv(p, c, FM, A.mem(FM))
    yK, cy = app_body(p, c, d, MOt, moK, cl_bv(p, c, FM, NL, A.lt(FM, NL), d["kN"]))
    assert YBt == "<. 3o , <. %s , %s >. >." % (RS(CODt, Qq, MOt), MAJt) and RYt == TEL(YBt)
    t = tel_facts(p, c, YBt, yK)
    ct = tel_cl(p, c, YBt, yK, cy)
    e = c.st("syl2anc", [g("D e. _V"), d["jo"], p.st("kryval", [], "( ( D e. _V /\\ J e. _om ) -> %s = %s )" % (RY_, RYt))], "%s = %s" % (RY_, RYt))
    c.st("jca", [c.st("eqeltrd", [e, t["tK"]], "%s e. KEx" % RY_), c.st("mpbird", [ct, cl_eq(p, c, e, RY_, RYt, "(/)")], CL(RY_, "(/)"))], CLE(RY_))
    p.done()


def gen_kclrh():
    p = P("kclrh", "The right side of rule ` J ` of the recursor of a declaration with closed types is a closed expression.")
    c = Ctx(p, KCLRH_H)
    g = c.get
    d = rule_common(p, c)
    A, z0 = d["A"], d["z0"]
    ks = ksb_om(p, c, d["jM"], d["sM"], d["jo"])
    kso, kse = c.st("simpld", [ks], "%s e. _om" % KSJ), c.st("simprd", [ks], "( suc J +o %s ) = %s" % (KSJ, Mm))
    A.labs[KSJ] = kso
    FK = "( %s +o %s )" % (fJ, KSJ)
    SJK = "( suc J +o %s )" % KSJ
    NL2 = trep(NL, Mm, SJK)
    lt0 = A.lt(FK, NL2)
    lt1, _ = rw(p, c, lt0, "%s e. %s" % (FK, NL2), kse, SJK, Mm)
    assert MINt == "<. (/) , %s >." % FK and RBt == BA(MINt, fJ, "(/)")
    miK = ex_bv(p, c, FK, A.mem(FK))
    crb = kclba_at(p, c, MINt, miK, fJ, d["sF"], "(/)", z0, NL, d["kN"], cl_bv(p, c, FK, NL, lt1, d["kN"]), A.le("( (/) +o %s )" % fJ, NL))
    rbK = ex_ba(p, c, MINt, miK, fJ, d["sF"], "(/)", z0)
    t = tel_facts(p, c, RBt, rbK)
    ct = tel_cl(p, c, RBt, rbK, crb)
    assert RHt == KPL(TEL(RBt), NL)
    cp = kclpl_at(p, c, TEL(RBt), t["tK"], NL, d["kN"], t["tkp"], "(/)", z0)
    cr = c.st("mpbird", [ct, c.st("eqeq1d", [cp], "( %s <-> %s )" % (CL(RHt, "(/)"), CL(TEL(RBt), "(/)")))], CL(RHt, "(/)"))
    rK = kplex_at(p, c, TEL(RBt), t["tK"], NL, d["kN"], t["tkp"])
    e = c.st("syl2anc", [g("D e. _V"), d["jo"], p.st("krhval", [], "( ( D e. _V /\\ J e. _om ) -> %s = %s )" % (RH_, RHt))], "%s = %s" % (RH_, RHt))
    c.st("jca", [c.st("eqeltrd", [e, rK], "%s e. KEx" % RH_), c.st("mpbird", [cr, cl_eq(p, c, e, RH_, RHt, "(/)")], CL(RH_, "(/)"))], CLE(RH_))
    p.done()


def gen_kclrl():
    p = P("kclrl", "The left side of rule ` J ` of the recursor named ` R ` of a declaration with closed types is a closed expression.")
    c = Ctx(p, KCLRL_H)
    g = c.get
    d = rule_common(p, c)
    A, z0 = d["A"], d["z0"]
    sR = g("R e. _om")
    recK = c.st("syl2anc", [sR, c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( R e. _om /\\ %s e. %s ) -> %s e. KEx )" % (US1, KLO, RECt("R")))], "%s e. KEx" % RECt("R"))
    # the recursor constant is closed (through if ( R e. _V , R , (/) ) , a set)
    RI = "if ( R e. _V , R , (/) )"
    ri = p.st("elimel", [p.st("0ex", [], "(/) e. _V")], "%s e. _V" % RI)
    u1 = p.st("elexi", [us1_klo(p)], "%s e. _V" % US1)
    c1 = c.st("syl", [d["kN"], p.st("kclcv", [ri, u1], "( %s e. _om -> %s = 1o )" % (NL, CLv(RECt(RI), NL)))], CL(RECt(RI), NL))
    rV = c.st("elexd", [sR], "R e. _V")
    ie = c.st("syl", [rV, p.st("iftrue", [], "( R e. _V -> %s = R )" % RI)], "%s = R" % RI)
    re_ = c.st("syl", [ie, p.st("!cong", [], "( %s = R -> %s = %s )" % (RI, RECt(RI), RECt("R")))], "%s = %s" % (RECt(RI), RECt("R")))
    crec = c.st("mpbid", [c1, cl_eq(p, c, re_, RECt(RI), RECt("R"), NL)], CL(RECt("R"), NL))
    assert HREC("R") == BA(RECt("R"), SPM, fJ)
    chr_ = kclba_at(p, c, RECt("R"), recK, SPM, d["kS"], fJ, d["sF"], NL, d["kN"], crec, A.le("( %s +o %s )" % (fJ, SPM), NL))
    hrK = ex_ba(p, c, RECt("R"), recK, SPM, d["kS"], fJ, d["sF"])
    lK, cl_ = app_body(p, c, d, HREC("R"), hrK, chr_)
    assert LBt("R") == "<. 3o , <. %s , %s >. >." % (RS(CODt, Qq, HREC("R")), MAJt) and RLt("R") == KPL(TEL(LBt("R")), NL)
    t = tel_facts(p, c, LBt("R"), lK)
    ct = tel_cl(p, c, LBt("R"), lK, cl_)
    cp = kclpl_at(p, c, TEL(LBt("R")), t["tK"], NL, d["kN"], t["tkp"], "(/)", z0)
    cr = c.st("mpbird", [ct, c.st("eqeq1d", [cp], "( %s <-> %s )" % (CL(RLt("R"), "(/)"), CL(TEL(LBt("R")), "(/)")))], CL(RLt("R"), "(/)"))
    rK = kplex_at(p, c, TEL(LBt("R")), t["tK"], NL, d["kN"], t["tkp"])
    e = c.st("syl3anc", [rV, g("D e. _V"), d["jo"], p.st("krlval", [], "( ( R e. _V /\\ D e. _V /\\ J e. _om ) -> %s = %s )" % (RL_, RLt("R")))], "%s = %s" % (RL_, RLt("R")))
    c.st("jca", [c.st("eqeltrd", [e, rK], "%s e. KEx" % RL_), c.st("mpbird", [cr, cl_eq(p, c, e, RL_, RLt("R"), "(/)")], CL(RL_, "(/)"))], CLE(RL_))
    p.done()


# ------------------------------------------------------------------ kiotaf
KIOTAF_H = (KIOTA_H, CLH)
IOF = lambda f: "( %s = %s /\\ %s e. %s )" % (KIl(RL_, f, "S", "U"), KIl(RH_, f, "S", "U"), KIl(RL_, f, "S", "U"), KIl(RY_, f, "S", "U"))
KIOTAF = "A. f e. %s %s" % (D2, IOF("f"))


def gen_kiotaf():
    p = P("kiotaf", "Rule ` J ` of the recursor named ` R ` holds in the model at every tail: its left side and right side are closed, so their values do not depend on the tail ( kdefcl0 ), and kiota gives the rule at the tail ` R0 ` .")
    c = Ctx(p, KIOTAF_H)
    g = c.get
    kio = c.st("syl", [g(tstr(KIOTA_H)), p.st("kiota", [], "( %s -> %s )" % (tstr(KIOTA_H), KIOTA))], KIOTA)
    rt = c.st("jca", [g(tstr(HD_t)), g(tstr(CLH))], tstr(KCLRT_H))
    jM, sR = g("J e. %s" % Mm), g("R e. _om")
    hl = c.st("jca", [rt, c.st("jca", [jM, sR], "( J e. %s /\\ R e. _om )" % Mm)], tstr(KCLRL_H))
    hh = c.st("jca", [rt, jM], tstr(KCLRH_H))
    cl = {}
    for (lab, e, H_, hlab) in (("kclrl", RL_, KCLRL_H, hl), ("kclrh", RH_, KCLRH_H, hh), ("kclry", RY_, KCLRH_H, hh)):
        x = c.st("syl", [hlab, p.st(lab, [], "( %s -> %s )" % (tstr(H_), CLE(e)))], CLE(e))
        cl[e] = (c.st("simpld", [x], "%s e. KEx" % e), c.st("simprd", [x], CL(e, "(/)")))
    sS, sU = g("S e. %s" % D1), g("U e. %s" % D3)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    v1, v2 = c.st("simpld", [kio], "%s = %s" % (W0(RL_), W0(RH_))), c.st("simprd", [kio], "%s e. %s" % (W0(RL_), W0(RY_)))

    def prove(c2):
        ch = [c.H, c2.H]
        fl = c2.get("f' e. %s" % D2)
        ee = {}
        for e in (RL_, RH_, RY_):
            eK, eC = up(p, cl[e][0], "%s e. KEx" % e, ch), up(p, cl[e][1], CL(e, "(/)"), ch)
            HY = "( ( %s e. KEx /\\ S e. %s /\\ U e. %s ) /\\ ( f' e. %s /\\ %s e. %s ) /\\ %s )" % (e, D1, D3, D2, R0, D2, CL(e, "(/)"))
            h = c2.st("3jca", [c2.st("3jca", [eK, up(p, sS, "S e. %s" % D1, ch), up(p, sU, "U e. %s" % D3, ch)], "( %s e. KEx /\\ S e. %s /\\ U e. %s )" % (e, D1, D3)),
                               c2.st("jca", [fl, up(p, r0, "%s e. %s" % (R0, D2), ch)], "( f' e. %s /\\ %s e. %s )" % (D2, R0, D2)), eC], HY)
            ee[e] = c2.st("syl", [h, p.st("kdefcl0", [], "( %s -> %s = %s )" % (HY, KIl(e, "f'", "S", "U"), W0(e)))], "%s = %s" % (KIl(e, "f'", "S", "U"), W0(e)))
        a = c2.st("eqtr4d", [c2.st("eqtrd", [ee[RL_], up(p, v1, "%s = %s" % (W0(RL_), W0(RH_)), ch)], "%s = %s" % (KIl(RL_, "f'", "S", "U"), W0(RH_))), ee[RH_]],
                  "%s = %s" % (KIl(RL_, "f'", "S", "U"), KIl(RH_, "f'", "S", "U")))
        b = c2.st("eleqtrrd", [c2.st("eqeltrd", [ee[RL_], up(p, v2, "%s e. %s" % (W0(RL_), W0(RY_)), ch)], "%s e. %s" % (KIl(RL_, "f'", "S", "U"), W0(RY_))), ee[RY_]],
                  "%s e. %s" % (KIl(RL_, "f'", "S", "U"), KIl(RY_, "f'", "S", "U")))
        return c2.st("jca", [a, b], IOF("f'"))
    ral_intro(p, c, "f", "f'", D2, IOF, prove)
    p.done()


if __name__ == "__main__":
    gen_kcltl()
    gen_kclry()
    gen_kclrh()
    gen_kclrl()
    gen_kiotaf()
    open("k18c.msrc", "w").write("\n".join(kh.L) + "\n")
