#!/usr/bin/env python3
"""Step 4a (k19, third part): the constants of the telescope of rule ` J `
( knmtl ) and of the type, the right side and the left side of rule ` J `
( knmry , knmrh , knmrl ) are among those of the declaration's types, the
type's name, the constructors' names and (for the left side) the
recursor's name.  Writes k19c.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import KPS, trep, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC, SPA, RS, LIFT, INSL
from k16b import HD_t, GC, GCo, Cp, Cs, Fs, Ks, Bs, USp, KLO, Pp, Qq, Mm, RTp, NR, As
from k16d import elnn_l, kps_le_n
from k17c import kdminsl_at, bdex_at, ksb_om, KSJ, us1_klo
from k17a import (J, fJ, NL, LFJ, CODt, CJt, MAJt, RECt, HREC, LBt, MOt, YBt, MINt, RBt, TEL, RLt, RHt, RYt, X3, SPM, KTEL_H,
                  klfsp_at, LO1, LO2, IT2L, NJc, rtsh_at, US1)
from k17d import RL_, RH_, RY_, tel_at
from k18a import BA, KPL
from k18b import vx, ex_co, ex_ba, ex_bv
from k18c import rs_ex
from k19a import NM, NMv, PM, nm_eq, nm_split, knmtel_at, knmrc_at, knmba_at, knmrs_at, knmpl_at, NTELR
from k19b import NMH, KNMRT_H, nm_insl, nm_lift, nm_bv, nm_co
from karith import Arith

KNMTL_H = (KTEL_H, (NMH, NM("Y", "M")))
KNMR_H = (HD_t, ("J e. %s" % Mm, NMH))
KNMRL_H = (HD_t, ("J e. %s" % Mm, NMH, "R e. M"))


def nm_common(p, c):
    """facts in a context containing HD_t, J e. M and NMH"""
    g = c.get
    sP, sQ, sM, gc, jM, sMM = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g(GC), g("J e. %s" % Mm), g("M e. %s" % PM)
    d = dict(sP=sP, sQ=sQ, sM=sM, jM=jM, sMM=sMM)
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
    nC = rsp_at(p, c, "j'", J, Mm, lambda j: NM(Cs(j), "M"), g(NMH[1][1]), jM)
    kM = rsp_at(p, c, "j'", J, Mm, lambda j: "%s e. M" % Ks(j), g(NMH[2][1]), jM)
    kpCP = kps_le_n(p, c, Cs(J), Pp, NJc, None, None, A.le(Pp, NJc), kpC)
    di = kdminsl_at(p, c, Cs(J), sC, Pp, sP, kpCP)
    nCp = nm_insl(p, c, Cs(J), sC, "M", sMM, nC)
    nbd = c.st("simprd", [c.st("mpbid", [nCp, knmtel_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"], "M", sMM)], NTELR(Cp(J), "M", Pp))], NM(BD(Cp(J), Pp), "M"))
    bcK = bdex_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"])
    assert LFJ == LIFT(BD(Cp(J), Pp), "suc %s" % Mm, "(/)")
    nL = nm_lift(p, c, BD(Cp(J), Pp), bcK, "suc %s" % Mm, A.mem("suc %s" % Mm), "(/)", z0, "M", sMM, nbd)
    tv = c.st("mpbid", [nL, knmtel_at(p, c, LFJ, d["lK"], fJ, sF, d["kpL"], "M", sMM)], NTELR(LFJ, "M", fJ))
    d["dL"] = c.st("simpld", [tv], "A. o e. %s %s" % (fJ, NM(DM(LFJ, "o"), "M")))
    d["nCOD"] = c.st("simprd", [tv], NM(CODt, "M"))
    cjK = ex_co(p, c, Ks(J), sK)
    K2 = "suc ( %s +o %s )" % (fJ, Mm)
    in1 = knmba_at(p, c, CJt, cjK, Pp, sP, K2, A.mem(K2), "M", sMM, nm_co(p, c, Ks(J), USp, "M", sMM, kM))
    B1 = BA(CJt, Pp, K2)
    b1K = ex_ba(p, c, CJt, cjK, Pp, sP, K2, A.mem(K2))
    d["nMAJ"] = knmba_at(p, c, B1, b1K, fJ, sF, "(/)", z0, "M", sMM, in1)
    d["majK"] = ex_ba(p, c, B1, b1K, fJ, sF, "(/)", z0)
    return d


def nm_body(p, c, d, H_, Hl, nH):
    X = "<. 3o , <. %s , %s >. >." % (RS(CODt, Qq, H_), MAJt)
    rK = rs_ex(p, c, d, H_, Hl)
    BIN = "( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (X, RS(CODt, Qq, H_), MAJt, RS(CODt, Qq, H_), MAJt)
    xK = c.st("simp1d", [c.st("syl2anc", [rK, d["majK"], p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (RS(CODt, Qq, H_), MAJt, BIN))], BIN)], "%s e. KEx" % X)
    nrs = knmrs_at(p, c, CODt, d["cK"], Qq, d["sQ"], d["spa"], H_, Hl, "M", d["sMM"], d["nCOD"], nH)
    nx = c.st("mpbird", [c.st("jca", [nrs, d["nMAJ"]], "( %s /\\ %s )" % (NM(RS(CODt, Qq, H_), "M"), NM(MAJt, "M"))), nm_split(p, c, "3o", RS(CODt, Qq, H_), MAJt, "M", d["sMM"], vx(p, RS(CODt, Qq, H_)), vx(p, MAJt))], NM(X, "M"))
    return xK, nx


def tel_nm(p, c, Y, Yl, nY):
    KH = trep(tstr(KTEL_H), "Y", Y)
    H = trep(tstr(KNMTL_H), "Y", Y)
    h = c.st("jca", [c.st("jca", [c.get(tstr(HD_t)), c.st("jca", [c.get("J e. %s" % Mm), Yl], "( J e. %s /\\ %s e. KEx )" % (Mm, Y))], KH),
                     c.st("jca", [c.get(tstr(NMH)), nY], "( %s /\\ %s )" % (tstr(NMH), NM(Y, "M")))], H)
    return c.st("syl", [h, p.st("knmtl", [], "( %s -> %s )" % (H, NM(TEL(Y), "M")))], NM(TEL(Y), "M"))


def gen_knmtl():
    p = P("knmtl", "The constants of the telescope of rule ` J ` ending in ` Y ` are among those of the declaration's types, the type's and constructors' names and those of ` Y ` .")
    c = Ctx(p, KNMTL_H)
    g = c.get
    d = nm_common(p, c)
    A, sMM = d["A"], d["sMM"]
    sY = g("Y e. KEx")
    t = tel_at(p, c, "Y", sY)
    f = rtsh_at(p, c)
    kr = c.st("syl", [g("D e. _V"), p.st("krtp", [], "( D e. _V -> ( KRt ` D ) = %s )" % RTp)], "( KRt ` D ) = %s" % RTp)
    nkr = c.st("syl", [c.st("jca", [g(tstr(HD_t)), g(tstr(NMH))], tstr(KNMRT_H)), p.st("knmrt", [], "( %s -> %s )" % (tstr(KNMRT_H), NM("( KRt ` D )", "M")))], NM("( KRt ` D )", "M"))
    nrt = c.st("mpbid", [nkr, nm_eq(p, c, kr, "( KRt ` D )", RTp, "M")], NM(RTp, "M"))
    kS = A.mem(SPM)
    kpRS = kps_le_n(p, c, RTp, SPM, NR, None, None, A.le(SPM, NR), f["kpRT"])
    drt = c.st("simpld", [c.st("mpbid", [nrt, knmtel_at(p, c, RTp, f["rtK"], SPM, kS, kpRS, "M", sMM)], NTELR(RTp, "M", SPM))], "A. o e. %s %s" % (SPM, NM(DM(RTp, "o"), "M")))
    rcx = knmrc_at(p, c, LFJ, d["lK"], fJ, d["sF"], d["kpL"], "Y", sY, "M", sMM)
    nx3 = c.st("mpbird", [c.st("jca", [d["dL"], g(NM("Y", "M"))], "( A. o e. %s %s /\\ %s )" % (fJ, NM(DM(LFJ, "o"), "M"), NM("Y", "M"))), rcx], NM(X3("Y"), "M"))
    rct = knmrc_at(p, c, RTp, f["rtK"], SPM, kS, kpRS, X3("Y"), t["x3K"], "M", sMM)
    nrc = c.st("mpbird", [c.st("jca", [drt, nx3], "( A. o e. %s %s /\\ %s )" % (SPM, NM(DM(RTp, "o"), "M"), NM(X3("Y"), "M"))), rct], NM(RC(RTp, SPM, X3("Y")), "M"))
    c.st("mpbird", [nrc, nm_eq(p, c, t["teq"], TEL("Y"), RC(RTp, SPM, X3("Y")), "M")], NM(TEL("Y"), "M"))
    p.done()


def gen_knmry():
    p = P("knmry", "The constants of the type of rule ` J ` are among those of the declaration's types and the type's and constructors' names.")
    c = Ctx(p, KNMR_H)
    g = c.get
    d = nm_common(p, c)
    A = d["A"]
    FM = "( %s +o %s )" % (fJ, Mm)
    yK, ny = nm_body(p, c, d, MOt, ex_bv(p, c, FM, A.mem(FM)), nm_bv(p, c, FM, "M", d["sMM"]))
    assert RYt == TEL(YBt)
    nt = tel_nm(p, c, YBt, yK, ny)
    e = c.st("syl2anc", [g("D e. _V"), d["jo"], p.st("kryval", [], "( ( D e. _V /\\ J e. _om ) -> %s = %s )" % (RY_, RYt))], "%s = %s" % (RY_, RYt))
    c.st("mpbird", [nt, nm_eq(p, c, e, RY_, RYt, "M")], NM(RY_, "M"))
    p.done()


def gen_knmrh():
    p = P("knmrh", "The constants of the right side of rule ` J ` are among those of the declaration's types and the type's and constructors' names.")
    c = Ctx(p, KNMR_H)
    g = c.get
    d = nm_common(p, c)
    A, z0, sMM = d["A"], d["z0"], d["sMM"]
    ks = ksb_om(p, c, d["jM"], d["sM"], d["jo"])
    A.labs[KSJ] = c.st("simpld", [ks], "%s e. _om" % KSJ)
    FK = "( %s +o %s )" % (fJ, KSJ)
    miK = ex_bv(p, c, FK, A.mem(FK))
    nrb = knmba_at(p, c, MINt, miK, fJ, d["sF"], "(/)", z0, "M", sMM, nm_bv(p, c, FK, "M", sMM))
    rbK = ex_ba(p, c, MINt, miK, fJ, d["sF"], "(/)", z0)
    t = tel_at(p, c, RBt, rbK)
    nt = tel_nm(p, c, RBt, rbK, nrb)
    cp = knmpl_at(p, c, TEL(RBt), t["tK"], NL, A.mem(NL), t["tkp"], "M", sMM)
    nr = c.st("mpbird", [nt, c.st("eqeq1d", [cp], "( %s <-> %s )" % (NM(RHt, "M"), NM(TEL(RBt), "M")))], NM(RHt, "M"))
    e = c.st("syl2anc", [g("D e. _V"), d["jo"], p.st("krhval", [], "( ( D e. _V /\\ J e. _om ) -> %s = %s )" % (RH_, RHt))], "%s = %s" % (RH_, RHt))
    c.st("mpbird", [nr, nm_eq(p, c, e, RH_, RHt, "M")], NM(RH_, "M"))
    p.done()


def gen_knmrl():
    p = P("knmrl", "The constants of the left side of rule ` J ` of the recursor named ` R ` are among those of the declaration's types, the type's and constructors' names and ` R ` .")
    c = Ctx(p, KNMRL_H)
    g = c.get
    d = nm_common(p, c)
    A, z0, sMM = d["A"], d["z0"], d["sMM"]
    rM = g("R e. M")
    rO = c.st("sseldd", [c.st("syl", [sMM, p.st("elpwi", [], "( M e. %s -> M C_ _om )" % PM)], "M C_ _om"), rM], "R e. _om")
    recK = c.st("syl2anc", [rO, c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( R e. _om /\\ %s e. %s ) -> %s e. KEx )" % (US1, KLO, RECt("R")))], "%s e. KEx" % RECt("R"))
    RI = "if ( R e. _V , R , (/) )"
    ri = p.st("elimel", [p.st("0ex", [], "(/) e. _V")], "%s e. _V" % RI)
    rV = c.st("elexd", [rO], "R e. _V")
    ie = c.st("syl", [rV, p.st("iftrue", [], "( R e. _V -> %s = R )" % RI)], "%s = R" % RI)
    riM = c.st("eqeltrd", [ie, rM], "%s e. M" % RI)
    n1 = nm_co(p, c, RI, US1, "M", sMM, riM, cv=ri)
    re_ = c.st("syl", [ie, p.st("!cong", [], "( %s = R -> %s = %s )" % (RI, RECt(RI), RECt("R")))], "%s = %s" % (RECt(RI), RECt("R")))
    nrec = c.st("mpbid", [n1, nm_eq(p, c, re_, RECt(RI), RECt("R"), "M")], NM(RECt("R"), "M"))
    kS = A.mem(SPM)
    nhr = knmba_at(p, c, RECt("R"), recK, SPM, kS, fJ, d["sF"], "M", sMM, nrec)
    hrK = ex_ba(p, c, RECt("R"), recK, SPM, kS, fJ, d["sF"])
    lK, nl = nm_body(p, c, d, HREC("R"), hrK, nhr)
    t = tel_at(p, c, LBt("R"), lK)
    nt = tel_nm(p, c, LBt("R"), lK, nl)
    cp = knmpl_at(p, c, TEL(LBt("R")), t["tK"], NL, A.mem(NL), t["tkp"], "M", sMM)
    nr = c.st("mpbird", [nt, c.st("eqeq1d", [cp], "( %s <-> %s )" % (NM(RLt("R"), "M"), NM(TEL(LBt("R")), "M")))], NM(RLt("R"), "M"))
    e = c.st("syl3anc", [rV, g("D e. _V"), d["jo"], p.st("krlval", [], "( ( R e. _V /\\ D e. _V /\\ J e. _om ) -> %s = %s )" % (RL_, RLt("R")))], "%s = %s" % (RL_, RLt("R")))
    c.st("mpbird", [nr, nm_eq(p, c, e, RL_, RLt("R"), "M")], NM(RL_, "M"))
    p.done()


if __name__ == "__main__":
    gen_knmtl()
    gen_knmry()
    gen_knmrh()
    gen_knmrl()
    open("k19c.msrc", "w").write("\n".join(kh.L) + "\n")
