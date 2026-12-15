#!/usr/bin/env python3
"""Step 4e (k57, fourteenth part): the body of the reduction entries of a
structure's projections.  kpyz: at a valuation ` ( Q KCons X ) ` of the
parameters and an element, that valuation is reached through the
telescope of the type of projection ` K ` (k57h's construction).  kprb: at
a valuation ` q ` reached through the constructor's parameters and fields,
projection ` K ` applied to the parameters and to the constructor applied
to all of them has the value ` ( q ` ( f - ( K + 1 ) ) ) ` : the
constructor's value at ` q ` is ` CV(q) ` (kvapp1), an element of the
structure at the parameters' valuation (kstcv), and the projection's value
there is the field value (kvapp2, kfpcv).  Writes k57n.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import FD, W, KI, KPS, up, rw
from k13c import AW, ral_intro, rsp_at
from k15b import R0, FCfun, VC, VCbody
from k15d import fd_of
from k16a import BD, DM, RC
from k16b import Pp, As, Ks, Mm, US1
from k16c import XTl
from k20c import KVCALL
import k16d as V
import k56tpl as E
from k56a import FPf, VPbody, tsub as ttok
import k57a
import k57c as K7
from k57c import C0, NF, BC, SPS, CV, XQ
import k57g as KG
import k57h as KH
from k57h import STH, PRJH, PYJ, KVPJ, NPk, NPF, QKX, AGR, NMA, kity_at, py_facts, in_uni, sps_ex, st0
import k57j
import k57l
from kasm import apply, build, tinst, tsub
del kh.L[:]

KSB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)
NS = "suc %s" % Pp
K0 = k57l.K0
FCs = k57l.FCs
KPYZ_H = KH.KPYT1_H
KPYZ = "( %s e. KEx /\\ %s /\\ %s e. %s )" % (PYJ("K"), KPS(PYJ("K"), NS), QKX, XTl(PYJ("K"), NS, R0, "S", "U"))


def gen_kpyz():
    p = P("kpyz", "At a valuation of the parameters and an element of a structure, the type of projection ` K ` is a telescope over the parameters and the element through which that valuation is reached.")
    c = Ctx(p, KPYZ_H)
    g = c.get
    f = st0(p, c)
    qD, xL, qkd = k57l.q_facts(p, c, f)
    gqx = apply(p, c, "kgqex", KG.KGQEX_H, KG.KGQEX, {"%s e. _om" % NF: f["sF"]})
    spk = sps_ex(p, c)
    kN, sF, sP = g("K e. %s" % NF), f["sF"], g("%s e. _om" % Pp)
    ko = c.st("syl2anc", [kN, sF, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (NF, NF))], "K e. _om")
    PK = NPk("K")
    pk = c.st("syl2anc", [sP, ko, p.st("nnacl", [], "( ( %s e. _om /\\ K e. _om ) -> %s e. _om )" % (Pp, PK))], "%s e. _om" % PK)
    pkN = c.st("mpbid", [kN, c.st("syl3anc", [ko, sF, sP, p.st("nnaord", [], "( ( K e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( K e. %s <-> %s e. %s ) )" % (NF, Pp, NF, PK, NPF))],
                                  "( K e. %s <-> %s e. %s )" % (NF, PK, NPF))], "%s e. %s" % (PK, NPF))
    pkss = c.st("syl2anc", [c.st("syl", [f["pn"], p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NPF, NPF))], "Ord %s" % NPF), pkN,
                            p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (NPF, PK, NPF, PK, NPF))], "%s C_ %s" % (PK, NPF))
    tyK, top, _e = kity_at(p, c, PK, pk, pkss, pkN, QKX, qkd, {"cK": f["cK"], "pn": f["pn"], "kpC": f["kpC"]}, gqx)
    pK, kpY, bdY, xe, UNI = py_facts(p, c, "K", ko, tyK, top, spk, f["kpP"])
    inu = in_uni(p, c, UNI, g(k57l.QX_H[0]), g(k57l.QX_H[1]))
    zX = c.st("eleqtrrd", [inu, xe], "%s e. %s" % (QKX, XTl(PYJ("K"), NS, R0, "S", "U")))
    c.st("3jca", [pK, kpY, zX], KPYZ)
    p.done()


def ctor_val(p, c, f):
    """( H -> ( ( U ` K0 ) ` S ) = CUl(C0, NPF, FCs, R0, S, U) ) from KVCALL"""
    g = c.get
    kvc = rsp_at(p, c, "j", "(/)", Mm, lambda j: "( U ` %s ) = ( KVc ` <. D , <. %s , U >. >. )" % (Ks(j), j), g(KVCALL), f["z1"])
    VCB = VCbody("D", "(/)", "U")
    vcb = c.st("syl3anc", [g("D e. _V"), c.st("a1i", [p.st("0ex", [], "(/) e. _V")], "(/) e. _V"), c.st("elexd", [g("U e. %s" % D3)], "U e. _V"),
                           p.st("kvcval", [], "( ( D e. _V /\\ (/) e. _V /\\ U e. _V ) -> %s = %s )" % (VC("D", "(/)", "U"), VCB))], "%s = %s" % (VC("D", "(/)", "U"), VCB))
    CUU = V.CUl(C0, NPF, FCs, R0, "S", "U")
    CUs = V.CUl(C0, NPF, FCfun("D", "(/)", "s"), R0, "s", "U")
    assert VCB == "( s e. %s |-> %s )" % (D1, CUs), VCB
    v1 = c.st("fveq1d", [kvc], "( ( U ` %s ) ` S ) = ( %s ` S )" % (K0, VC("D", "(/)", "U")))
    v2 = c.st("fveq1d", [vcb], "( %s ` S ) = ( %s ` S )" % (VC("D", "(/)", "U"), VCB))
    v3 = c.st("syl", [g("S e. %s" % D1), p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (CUs, CUU)), p.st("eqid", [], "%s = %s" % (VCB, VCB)), p.st("fvex", [], "%s e. _V" % CUU)],
                                             "( S e. %s -> ( %s ` S ) = %s )" % (D1, VCB, CUU))], "( %s ` S ) = %s" % (VCB, CUU))
    return c.st("eqtrd", [c.st("eqtrd", [v1, v2], "( ( U ` %s ) ` S ) = ( %s ` S )" % (K0, VCB)), v3], "( ( U ` %s ) ` S ) = %s" % (K0, CUU))


def cv_lw(p, c, z, zl, sF):
    """( H -> CV(z) e. LW ) from ( H -> z e. D2 ) and ( H -> NF e. _om )"""
    TZ = "( %s KTu %s )" % (z, NF)
    OPZ = "<. (/) , %s >." % TZ
    tz = c.st("syl2anc", [zl, sF, p.st("ktulw", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. LW )" % (z, D2, NF, TZ))], "%s e. LW" % TZ)
    l0 = c.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")
    oz = c.st("syl2anc", [l0, tz, p.st("lwop", [], "( ( (/) e. LW /\\ %s e. LW ) -> %s e. LW )" % (TZ, OPZ))], "%s e. LW" % OPZ)
    return c.st("ifcld", [l0, oz], "%s e. LW" % CV(z))


def fcs_fd(p, c, sF):
    """( H -> FCs e. FD ) from ( H -> NF e. _om ); the context must not mention u'"""
    cz = Ctx(p, (c.t, "u' e. %s" % D2))
    ifl = cv_lw(p, cz, "u'", cz.get("u' e. %s" % D2), up(p, sF, "%s e. _om" % NF, [c.H, cz.H]))
    FCu = "( u' e. %s |-> %s )" % (D2, CV("u'"))
    fcu = fd_of(p, c, FCu, "u'", CV("u'"), ifl)
    cbf = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( z = u' -> %s = %s )" % (CV("z"), CV("u'")))], "%s = %s" % (FCs, FCu))], "%s = %s" % (FCs, FCu))
    return c.st("eqeltrd", [cbf, fcu], "%s e. %s" % (FCs, FD))


PCK = "<. 2o , <. ( N ` K ) , %s >. >." % US1
MK0 = "<. 2o , <. %s , %s >. >." % (K0, US1)
PJP = "( ( KBa ` <. %s , %s >. ) ` %s )" % (PCK, Pp, NF)
MKN = "( ( KBa ` <. %s , %s >. ) ` (/) )" % (MK0, NPF)
BL = "<. 3o , <. %s , %s >. >." % (PJP, MKN)
BR = "<. (/) , %s >." % KSB(NF, "suc K")
PRL = "( ( KPl ` %s ) ` %s )" % (RC(C0, NPF, BL), NPF)
PRR = "( ( KPl ` %s ) ` %s )" % (RC(C0, NPF, BR), NPF)
TT = lambda t: ttok(t.pr(), {"d": "D", "n": "N", "k": "K"})
assert (PRL, PRR) == (TT(E.PRL), TT(E.PRR)), (PRL, TT(E.PRL))
WQq = W("S", "q", "U")
KPRB_H = (STH, (PRJH, KVCALL), ("K e. %s" % NF, "q e. %s" % XTl(C0, NPF, R0, "S", "U")))
KPRB = "%s = ( q ` %s )" % (KI(BL, WQq), KSB(NF, "suc K"))


def gen_kprb():
    p = P("kprb", "At a valuation reached through the constructor's parameters and fields, projection ` K ` applied to the parameters and to the constructor applied to all of them has the value of field ` K ` .")
    c = Ctx(p, KPRB_H)
    g = c.get
    f = st0(p, c)
    sS, sT, sU, sP = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("%s e. _om" % Pp)
    sF, kN = f["sF"], g("K e. %s" % NF)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    qU = g("q e. %s" % XTl(C0, NPF, R0, "S", "U"))
    SRUC = "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, C0, NPF, KPS(C0, NPF))
    sruc = c.st("jca", [c.st("3jca", [sS, r0, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [f["cK"], f["pn"], f["kpC"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (C0, NPF, KPS(C0, NPF)))], SRUC)
    H3 = "A. v e. _om ( q ` ( %s +o v ) ) = ( %s ` v )" % (NPF, R0)
    qD = c.st("simpld", [c.st("syl2anc", [sruc, qU, p.st("kxtshr", [], "( ( %s /\\ q e. %s ) -> ( q e. %s /\\ %s ) )" % (SRUC, XTl(C0, NPF, R0, "S", "U"), D2, H3))], "( q e. %s /\\ %s )" % (D2, H3))], "q e. %s" % D2)
    UN0 = "A. k e. %s %s = %s" % (Pp, DM(C0, "k"), DM(As, "k"))
    xn = apply(p, c, "kxtnmc", k57j.KXTNMC_H, k57j.KXTNMC, {"%s e. KEx" % C0: f["cK"], "%s e. _om" % NF: sF, KPS(C0, NPF): f["kpC"], UN0: f["un0"]})
    qT = c.st("eleqtrrd", [qU, xn], "q e. %s" % XTl(C0, NPF, R0, "S", "T"))
    # the parameters' valuation
    SHq = "( w e. _om |-> ( q ` ( %s +o w ) ) )" % NF
    SRT = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)
    srt = c.st("3jca", [sS, r0, sT], SRT)
    HPA = "( %s /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (SRT, C0, KPS(C0, NPF), Pp, NF)
    HP = "( %s /\\ q e. %s )" % (HPA, XTl(C0, NPF, R0, "S", "T"))
    hp = c.st("jca", [c.st("jca", [srt, c.st("jca", [c.st("jca", [f["cK"], f["kpC"]], "( %s e. KEx /\\ %s )" % (C0, KPS(C0, NPF))), c.st("jca", [sP, sF], "( %s e. _om /\\ %s e. _om )" % (Pp, NF))],
                                             "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) )" % (C0, KPS(C0, NPF), Pp, NF))], HPA), qT], HP)
    XQs = XTl(BC, NF, SHq, "S", "T")
    px = c.st("syl", [hp, p.st("kparxt2", [], "( %s -> ( %s e. %s /\\ q e. %s ) )" % (HP, SHq, XTl(C0, Pp, R0, "S", "T"), XQs))], "( %s e. %s /\\ q e. %s )" % (SHq, XTl(C0, Pp, R0, "S", "T"), XQs))
    sh1, sh2 = c.st("simpld", [px], "%s e. %s" % (SHq, XTl(C0, Pp, R0, "S", "T"))), c.st("simprd", [px], "q e. %s" % XQs)
    HD = "( %s /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s /\\ %s ) )" % (SRT, C0, As, Pp, KPS(C0, Pp), KPS(As, Pp), UN0)
    xd = c.st("syl3anc", [srt, c.st("3jca", [f["cK"], g("%s e. KEx" % As), sP], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (C0, As, Pp)),
                          c.st("3jca", [f["kpCP"], f["kpP"], f["un0"]], "( %s /\\ %s /\\ %s )" % (KPS(C0, Pp), KPS(As, Pp), UN0)),
                          p.st("kxtdm", [], "( %s -> %s = %s )" % (HD, XTl(C0, Pp, R0, "S", "T"), XTl(As, Pp, R0, "S", "T")))], "%s = %s" % (XTl(C0, Pp, R0, "S", "T"), XTl(As, Pp, R0, "S", "T")))
    shA = c.st("eleqtrd", [sh1, xd], "%s e. %s" % (SHq, XTl(As, Pp, R0, "S", "T")))
    HNMl = "( ( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) )" % (
        D1, R0, D2, D3, D3, As, Pp, KPS(As, Pp), AGR, NMA)
    hnm = c.st("jca", [c.st("jca", [c.st("jca", [sS, r0], "( S e. %s /\\ %s e. %s )" % (D1, R0, D2)), c.st("jca", [sT, sU], "( T e. %s /\\ U e. %s )" % (D3, D3))],
                                    "( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (D1, R0, D2, D3, D3)),
                       c.st("jca", [c.st("3jca", [g("%s e. KEx" % As), sP, f["kpP"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, Pp, KPS(As, Pp))),
                                    c.st("3jca", [g("Y e. ~P _om"), g(AGR), g(NMA)], "( Y e. ~P _om /\\ %s /\\ %s )" % (AGR, NMA))],
                            "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) )" % (As, Pp, KPS(As, Pp), AGR, NMA))], HNMl)
    xeq = c.st("syl", [hnm, p.st("kxtnm", [], "( %s -> %s = %s )" % (HNMl, XTl(As, Pp, R0, "S", "T"), XTl(As, Pp, R0, "S", "U")))], "%s = %s" % (XTl(As, Pp, R0, "S", "T"), XTl(As, Pp, R0, "S", "U")))
    shU = c.st("eleqtrd", [shA, xeq], "%s e. %s" % (SHq, XTl(As, Pp, R0, "S", "U")))
    shD = c.st("syl2anc", [qD, sF, p.st("kshncl", [], "( ( q e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, NF, SHq, D2))], "%s e. %s" % (SHq, D2))
    # the parameters' valuation as a variable Q (kstcv and kfpcv keep Q and q apart)
    MR = {"Q": "r'"}
    XQr = XTl(BC, NF, "r'", "S", "T")
    c2 = Ctx(p, (c.t, "r' = %s" % SHq))
    ch2 = [c.H, c2.H]
    L2 = lambda lab, st: up(p, lab, st, ch2)
    eqQ = c2.get("r' = %s" % SHq)
    QA = c2.st("eqeltrd", [eqQ, L2(shA, "%s e. %s" % (SHq, XTl(As, Pp, R0, "S", "T")))], "r' e. %s" % XTl(As, Pp, R0, "S", "T"))
    QU = c2.st("eqeltrd", [eqQ, L2(shU, "%s e. %s" % (SHq, XTl(As, Pp, R0, "S", "U")))], "r' e. %s" % XTl(As, Pp, R0, "S", "U"))
    QD = c2.st("eqeltrd", [eqQ, L2(shD, "%s e. %s" % (SHq, D2))], "r' e. %s" % D2)
    sh2Q, sh2Qt = rw(p, c2, L2(sh2, "q e. %s" % XQs), "q e. %s" % XQs, c2.st("eqcomd", [eqQ], "%s = r'" % SHq), SHq, "r'")
    assert sh2Qt == "q e. %s" % XQr, sh2Qt
    cvS = apply(p, c2, "kstcv", tinst(K7.KSTCV_H, MR), tsub(K7.KSTCV, MR), {"r' e. %s" % XTl(As, Pp, R0, "S", "T"): QA, "q e. %s" % XQr: sh2Q})
    cvL = cv_lw(p, c, "q", qD, sF)
    cvL2 = L2(cvL, "%s e. LW" % CV("q"))
    SPSs = KI(SPS, W("S", "r'", "U"))
    cvin = c2.st("elind", [cvS, cvL2], "%s e. ( %s i^i LW )" % (CV("q"), SPSs))
    ZP = "( r' KCons %s )" % CV("q")
    MZ = {"Q": "r'", "X": CV("q")}
    pz = apply(p, c2, "kpyz", tinst(KPYZ_H, MZ), tsub(KPYZ, MZ), {"K e. %s" % NF: L2(kN, "K e. %s" % NF), "r' e. %s" % XTl(As, Pp, R0, "S", "U"): QU, "%s e. ( %s i^i LW )" % (CV("q"), SPSs): cvin})
    pK = c2.st("simp1d", [pz], "%s e. KEx" % PYJ("K"))
    kpY = c2.st("simp2d", [pz], KPS(PYJ("K"), NS))
    zX = c2.st("simp3d", [pz], "%s e. %s" % (ZP, XTl(PYJ("K"), NS, R0, "S", "U")))
    # the projection constant's value at S
    uv = rsp_at(p, c, "j", "K", NF, lambda j: "( U ` ( N ` %s ) ) = %s" % (j, KVPJ(j)), g("A. j e. %s ( U ` ( N ` j ) ) = %s" % (NF, KVPJ("j"))), kN)
    VB = VPbody("D", "N", "K", "U")
    ko = c.st("syl2anc", [kN, sF, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (NF, NF))], "K e. _om")
    v1 = c.st("syl2anc", [c.st("jca", [g("D e. _V"), g("N e. _V")], "( D e. _V /\\ N e. _V )"), c.st("jca", [c.st("elexd", [ko], "K e. _V"), c.st("elexd", [sU], "U e. _V")], "( K e. _V /\\ U e. _V )"),
                          p.st("kvpval", [], "( ( ( D e. _V /\\ N e. _V ) /\\ ( K e. _V /\\ U e. _V ) ) -> %s = %s )" % (KVPJ("K"), VB))], "%s = %s" % (KVPJ("K"), VB))
    CUS = lambda s_: V.CUl(PYJ("K"), NS, FPf("K"), R0, s_, "U")
    assert VB == "( s e. %s |-> %s )" % (D1, CUS("s")), VB
    v2 = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (CUS("s"), CUS("S"))), p.st("eqid", [], "%s = %s" % (VB, VB)), p.st("fvex", [], "%s e. _V" % CUS("S"))],
                                    "( S e. %s -> ( %s ` S ) = %s )" % (D1, VB, CUS("S")))], "( %s ` S ) = %s" % (VB, CUS("S")))
    hv = c.st("eqtrd", [c.st("eqtrd", [c.st("fveq1d", [uv], "( ( U ` ( N ` K ) ) ` S ) = ( %s ` S )" % KVPJ("K")), c.st("fveq1d", [v1], "( %s ` S ) = ( %s ` S )" % (KVPJ("K"), VB))],
                                       "( ( U ` ( N ` K ) ) ` S ) = ( %s ` S )" % VB), v2], "( ( U ` ( N ` K ) ) ` S ) = %s" % CUS("S"))
    # suc P as P + 1
    P1 = "( %s +o 1o )" % Pp
    s1 = c.st("eqcomd", [c.st("syl", [c.st("syl", [sP, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Pp, Pp))], "%s e. On" % Pp), p.st("oa1suc", [], "( %s e. On -> %s = %s )" % (Pp, P1, NS))], "%s = %s" % (P1, NS))],
              "%s = %s" % (NS, P1))
    s12 = L2(s1, "%s = %s" % (NS, P1))
    hv1, hv1t = rw(p, c2, L2(hv, "( ( U ` ( N ` K ) ) ` S ) = %s" % CUS("S")), "( ( U ` ( N ` K ) ) ` S ) = %s" % CUS("S"), s12, NS, P1)
    kp1, kp1t = rw(p, c2, kpY, KPS(PYJ("K"), NS), s12, NS, P1)
    zx1, zx1t = rw(p, c2, zX, "%s e. %s" % (ZP, XTl(PYJ("K"), NS, R0, "S", "U")), s12, NS, P1)

    def q1(cc):
        ch = [c2.H, cc.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bP = cc.get("b e. %s" % Pp)
        bo = cc.st("syl2anc", [bP, cc.get("%s e. _om" % Pp), p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (Pp, Pp))], "b e. _om")
        cm = cc.st("syl2anc", [cc.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"), bo, p.st("nnacom", [], "( ( 1o e. _om /\\ b e. _om ) -> ( 1o +o b ) = ( b +o 1o ) )")], "( 1o +o b ) = ( b +o 1o )")
        sb = cc.st("eqtrd", [cm, cc.st("syl", [cc.st("syl", [bo, p.st("nnon", [], "( b e. _om -> b e. On )")], "b e. On"), p.st("oa1suc", [], "( b e. On -> ( b +o 1o ) = suc b )")], "( b +o 1o ) = suc b")], "( 1o +o b ) = suc b")
        t1 = cc.st("fveq2d", [sb], "( %s ` ( 1o +o b ) ) = ( %s ` suc b )" % (ZP, ZP))
        t2 = cc.st("syl3anc", [L(QD, "r' e. %s" % D2), L(cvL2, "%s e. LW" % CV("q")), bo, p.st("kconsvs", [], "( ( r' e. %s /\\ %s e. LW /\\ b e. _om ) -> ( %s ` suc b ) = ( r' ` b ) )" % (D2, CV("q"), ZP))],
                   "( %s ` suc b ) = ( r' ` b )" % ZP)
        t2b = cc.st("fveq1d", [L(eqQ, "r' = %s" % SHq)], "( r' ` b ) = ( %s ` b )" % SHq)
        t3 = V.fvmpt_at(p, cc, "w", SHq, lambda w: "( q ` ( %s +o %s ) )" % (NF, w), "b", bo, p.st("fvex", [], "( q ` ( %s +o b ) ) e. _V" % NF))
        r = cc.st("eqtrd", [cc.st("eqtrd", [cc.st("eqtrd", [t1, t2], "( %s ` ( 1o +o b ) ) = ( r' ` b )" % ZP), t2b], "( %s ` ( 1o +o b ) ) = ( %s ` b )" % (ZP, SHq)), t3],
                  "( %s ` ( 1o +o b ) ) = ( q ` ( %s +o b ) )" % (ZP, NF))
        return cc.st("eqcomd", [r], "( q ` ( %s +o b ) ) = ( %s ` ( 1o +o b ) )" % (NF, ZP))
    agz = ral_intro(p, c2, "o", "b", Pp, lambda o: "( q ` ( %s +o %s ) ) = ( %s ` ( 1o +o %s ) )" % (NF, o, ZP, o), q1)
    MV = {"S": "S", "U": "U", "V": "U", "H": "( N ` K )", "E": PYJ("K"), "P": Pp, "M": "1o", "F": FPf("K"), "Z": ZP, "R": "q", "K": NF}
    import k57k
    HV = tinst(k57k.KVAPP2_H, MV)
    CV2 = tsub(k57k.KVAPP2, MV)
    X0 = KI(PJP, WQq)
    assert CV2 == "%s = ( %s ` %s )" % (AW(X0, "1o", ZP), FPf("K"), ZP), CV2
    o1 = c2.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
    FPD = "%s e. %s" % (FPf("K"), FD)
    hb = build(p, c2, HV, {hv1t: hv1, "1o e. _om": o1, "%s e. KEx" % PYJ("K"): pK, kp1t: kp1, FPD: c2.st("a1i", [p.st("kfpfd", [], FPD)], FPD), zx1t: zx1, "q e. %s" % D2: L2(qD, "q e. %s" % D2),
                           "%s e. _om" % NF: L2(sF, "%s e. _om" % NF), "A. o e. %s ( q ` ( %s +o o ) ) = ( %s ` ( 1o +o o ) )" % (Pp, NF, ZP): agz})
    kv = c2.st("syl", [hb, p.st("kvapp2", [p.st("fvex", [], "( N ` K ) e. _V")], "( %s -> %s )" % (tstr(HV), CV2))], CV2)
    # AW at one argument is the image of the first value
    x0V = c2.st("a1i", [p.st("fvex", [], "%s e. _V" % X0)], "%s e. _V" % X0)
    zpD = c2.st("syl2anc", [QD, cvL2, p.st("kconscl", [], "( ( r' e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, CV("q"), ZP, D2))], "%s e. %s" % (ZP, D2))
    a1 = c2.st("a1i", [p.st("ax-mp", [p.st("df-1o", [], "1o = suc (/)"), p.st("!cong", [], "( 1o = suc (/) -> %s = %s )" % (AW(X0, "1o", ZP), AW(X0, "suc (/)", ZP)))], "%s = %s" % (AW(X0, "1o", ZP), AW(X0, "suc (/)", ZP)))],
               "%s = %s" % (AW(X0, "1o", ZP), AW(X0, "suc (/)", ZP)))
    DRP = "( v e. _om |-> ( %s ` suc v ) )" % ZP
    IMG = lambda a_, b_: '( %s " { %s } )' % (a_, b_)
    SN = "%s = %s" % (AW(X0, "suc (/)", ZP), IMG(AW(X0, "(/)", DRP), "( %s ` (/) )" % ZP))
    a2 = c2.st("syl3anc", [x0V, c2.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), zpD, p.st("kawsnoc", [], "( ( %s e. _V /\\ (/) e. _om /\\ %s e. %s ) -> %s )" % (X0, ZP, D2, SN))], SN)
    ush = c2.st("syl2anc", [QD, cvL2, p.st("kushcons", [], "( ( r' e. %s /\\ %s e. LW ) -> %s = r' )" % (D2, CV("q"), DRP))], "%s = r'" % DRP)
    a3, a3t = rw(p, c2, a2, SN, ush, DRP, "r'")
    aw0 = c2.st("syl2anc", [x0V, QD, p.st("kaw0", [], "( ( %s e. _V /\\ r' e. %s ) -> %s = %s )" % (X0, D2, AW(X0, "(/)", "r'"), X0))], "%s = %s" % (AW(X0, "(/)", "r'"), X0))
    a4, a4t = rw(p, c2, a3, a3t, aw0, AW(X0, "(/)", "r'"), X0)
    zp0 = c2.st("syl2anc", [QD, cvL2, p.st("kconsv0", [], "( ( r' e. %s /\\ %s e. LW ) -> ( %s ` (/) ) = %s )" % (D2, CV("q"), ZP, CV("q")))], "( %s ` (/) ) = %s" % (ZP, CV("q")))
    a5, a5t = rw(p, c2, a4, a4t, zp0, "( %s ` (/) )" % ZP, CV("q"))
    assert a5t == "%s = %s" % (AW(X0, "suc (/)", ZP), IMG(X0, CV("q"))), a5t
    aw1 = c2.st("eqtrd", [a1, a5], "%s = %s" % (AW(X0, "1o", ZP), IMG(X0, CV("q"))))
    # the constructor applied to all of them
    M1 = {"U": "U", "V": "U", "H": K0, "E": C0, "N": NPF, "F": FCs, "Z": "q", "R": "q", "K": "(/)"}
    H1 = tinst(k57a.KVAPP1_H, M1)
    C1 = tsub(k57a.KVAPP1, M1)
    assert C1 == "%s = ( %s ` q )" % (KI(MKN, WQq), FCs), C1

    def q0(cc):
        ch = [c.H, cc.H]
        bN = cc.get("b e. %s" % NPF)
        bo = cc.st("syl2anc", [bN, up(p, f["pn"], "%s e. _om" % NPF, ch), p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NPF, NPF))], "b e. _om")
        return cc.st("fveq2d", [cc.st("syl", [bo, p.st("nna0r", [], "( b e. _om -> ( (/) +o b ) = b )")], "( (/) +o b ) = b")], "( q ` ( (/) +o b ) ) = ( q ` b )")
    ag0 = ral_intro(p, c, "o", "b", NPF, lambda o: "( q ` ( (/) +o %s ) ) = ( q ` %s )" % (o, o), q0)
    hb1 = build(p, c, H1, {"( ( U ` %s ) ` S ) = %s" % (K0, V.CUl(C0, NPF, FCs, R0, "S", "U")): ctor_val(p, c, f), "%s e. _om" % NPF: f["pn"], "%s e. KEx" % C0: f["cK"], KPS(C0, NPF): f["kpC"],
                           "%s e. %s" % (FCs, FD): fcs_fd(p, c, sF), "q e. %s" % D2: qD, "(/) e. _om": c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"),
                           "A. o e. %s ( q ` ( (/) +o o ) ) = ( q ` o )" % NPF: ag0})
    mk = c.st("syl", [hb1, p.st("kvapp1", [p.st("fvex", [], "%s e. _V" % K0)], "( %s -> %s )" % (tstr(H1), C1))], C1)
    fcq = c.st("syl", [qD, p.st("fvmpt", [p.st("!cong", [], "( z = q -> %s = %s )" % (CV("z"), CV("q"))), p.st("eqid", [], "%s = %s" % (FCs, FCs)),
                                          p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "<. (/) , ( q KTu %s ) >. e. _V" % NF)], "%s e. _V" % CV("q"))],
                                   "( q e. %s -> ( %s ` q ) = %s )" % (D2, FCs, CV("q")))], "( %s ` q ) = %s" % (FCs, CV("q")))
    mkc = c.st("eqtrd", [mk, fcq], "%s = %s" % (KI(MKN, WQq), CV("q")))
    SQU = "( S e. %s /\\ q e. %s /\\ U e. %s )" % (D1, D2, D3)
    ia = c.st("syl", [c.st("3jca", [sS, qD, sU], SQU), p.st("kiat", [p.st("fvex", [], "%s e. _V" % PJP), p.st("fvex", [], "%s e. _V" % MKN)], "( %s -> %s = %s )" % (SQU, KI(BL, WQq), IMG(X0, KI(MKN, WQq))))],
              "%s = %s" % (KI(BL, WQq), IMG(X0, KI(MKN, WQq))))
    ib = c.st("syl", [mkc, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KI(MKN, WQq), CV("q"), IMG(X0, KI(MKN, WQq)), IMG(X0, CV("q"))))], "%s = %s" % (IMG(X0, KI(MKN, WQq)), IMG(X0, CV("q"))))
    e1 = c.st("eqtrd", [ia, ib], "%s = %s" % (KI(BL, WQq), IMG(X0, CV("q"))))
    fpc = apply(p, c2, "kfpcv", tinst(k57j.KFPCV_H, MR), tsub(k57j.KFPCV, MR), {"%s e. KEx" % C0: L2(f["cK"], "%s e. KEx" % C0), "%s e. _om" % NF: L2(sF, "%s e. _om" % NF), KPS(C0, NPF): L2(f["kpC"], KPS(C0, NPF)),
                                                         "r' e. %s" % D2: QD, "q e. %s" % XTl(C0, NPF, R0, "S", "T"): L2(qT, "q e. %s" % XTl(C0, NPF, R0, "S", "T"))})
    assert tsub(k57j.KFPCV, MR) == "( %s ` %s ) = ( q ` %s )" % (FPf("K"), ZP, KSB(NF, "suc K"))
    e2 = c2.st("eqtr4d", [L2(e1, "%s = %s" % (KI(BL, WQq), IMG(X0, CV("q")))), aw1], "%s = %s" % (KI(BL, WQq), AW(X0, "1o", ZP)))
    e3 = c2.st("eqtrd", [e2, kv], "%s = ( %s ` %s )" % (KI(BL, WQq), FPf("K"), ZP))
    fin = c2.st("eqtrd", [e3, fpc], KPRB)
    im = p.st("ex", [fin], "( %s -> ( r' = %s -> %s ) )" % (c.H, SHq, KPRB))
    ex1 = p.st("exlimdv", [im], "( %s -> ( E. r' r' = %s -> %s ) )" % (c.H, SHq, KPRB))
    isx = c.st("a1i", [p.st("isseti", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % SHq)], "E. r' r' = %s" % SHq)], "E. r' r' = %s" % SHq)
    c.st("mpd", [isx, ex1], KPRB)
    p.done()


if __name__ == "__main__":
    gen_kpyz()
    gen_kprb()
    open("k57n.msrc", "w").write("\n".join(kh.L) + "\n")
