#!/usr/bin/env python3
"""Step 4e (k57, twelfth part): the body of the eta entry of a structure.
kpjq: at a valuation ` ( Q KCons X ) ` of the parameters and an element
` X ` , each projection applied to the parameters and ` X ` (as bound
variables) has the value of its body there (k57g's kpjv, its valuation
reached through the projection's type as in k57h).  kmkab: the
constructor applied to the parameters and the projections has the value
` X ` there: the projections give the field values of the valuation ` q `
that ` X ` comes from (kstfp), kmksp collects them, and kvapp2 evaluates
the constructor's value (4a's ` KVc ` ) at ` q ` , which is ` X ` .
Writes k57l.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import FD, W, KI, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0, FCfun, VC, VCbody
from k15d import fd_of
from k16b import Pp, As, Ks, Mm, US1
from k16c import XTl
from k20c import KVCALL
import k16d as V
import k56tpl as E
from k56a import FPf, tsub as ttok
import k57a
import k57e as K8
from k57e import KSTFP_H, KSTFP
from k57c import C0, NF, SPS, CV, XQ
import k57g as KG
from k57g import PJs
import k57h as KH
from k57h import STH, PRJH, PYJ, KVPJ, NPk, NPF, QKX, AGR, NMA, NMB, kity_at, py_facts, in_uni, sps_ex, st0
import k57j
import k57k
from kasm import apply, build, tinst, tsub
del kh.L[:]

KSB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)
SPSQ = KI(SPS, W("S", "Q", "U"))
WQ = W("S", QKX, "U")
QX_H = ("Q e. %s" % XTl(As, Pp, R0, "S", "U"), "X e. ( %s i^i LW )" % SPSQ)
KPJQ_H = (STH, PRJH, QX_H)
KPJQ = "A. j e. %s %s = ( %s ` %s )" % (NF, KI(PJs("j"), WQ), FPf("j"), QKX)


def q_facts(p, c, f):
    """Q e. D2 , X e. LW , ( Q KCons X ) e. D2 from the hypotheses QX_H in c"""
    g = c.get
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    gU = g(QX_H[0])
    SRTU = "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, As, Pp, KPS(As, Pp))
    srtu = c.st("jca", [c.st("3jca", [g("S e. %s" % D1), r0, g("U e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)),
                        c.st("3jca", [g("%s e. KEx" % As), g("%s e. _om" % Pp), f["kpP"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, Pp, KPS(As, Pp)))], SRTU)
    H3A = "A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v )" % (Pp, R0)
    qsh = c.st("syl2anc", [srtu, gU, p.st("kxtshr", [], "( ( %s /\\ Q e. %s ) -> ( Q e. %s /\\ %s ) )" % (SRTU, XTl(As, Pp, R0, "S", "U"), D2, H3A))], "( Q e. %s /\\ %s )" % (D2, H3A))
    qD = c.st("simpld", [qsh], "Q e. %s" % D2)
    xL = c.st("elin2d", [g(QX_H[1])], "X e. LW")
    qkd = c.st("syl2anc", [qD, xL, p.st("kconscl", [], "( ( Q e. %s /\\ X e. LW ) -> %s e. %s )" % (D2, QKX, D2))], "%s e. %s" % (QKX, D2))
    return qD, xL, qkd


def gen_kpjq():
    p = P("kpjq", "At a valuation of the parameters and an element of a structure, each projection applied to them as bound variables has the value of the projection's body there.")
    c = Ctx(p, KPJQ_H)
    g = c.get
    f = st0(p, c)
    qD, xL, qkd = q_facts(p, c, f)
    gqx = apply(p, c, "kgqex", KG.KGQEX_H, KG.KGQEX, {"%s e. _om" % NF: f["sF"]})
    spk = sps_ex(p, c)

    def pb(cc):
        ch = [c.H, cc.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bN = cc.get("b e. %s" % NF)
        sPc, sFc = cc.get("%s e. _om" % Pp), L(f["sF"], "%s e. _om" % NF)
        bo = cc.st("syl2anc", [bN, sFc, p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NF, NF))], "b e. _om")
        PB = NPk("b")
        pb_ = cc.st("syl2anc", [sPc, bo, p.st("nnacl", [], "( ( %s e. _om /\\ b e. _om ) -> %s e. _om )" % (Pp, PB))], "%s e. _om" % PB)
        pbN = cc.st("mpbid", [bN, cc.st("syl3anc", [bo, sFc, sPc, p.st("nnaord", [], "( ( b e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( b e. %s <-> %s e. %s ) )" % (NF, Pp, NF, PB, NPF))],
                                        "( b e. %s <-> %s e. %s )" % (NF, PB, NPF))], "%s e. %s" % (PB, NPF))
        pbss = cc.st("syl2anc", [cc.st("syl", [L(f["pn"], "%s e. _om" % NPF), p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NPF, NPF))], "Ord %s" % NPF), pbN,
                                 p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (NPF, PB, NPF, PB, NPF))], "%s C_ %s" % (PB, NPF))
        ff = {k: L(v, st) for k, v, st in [("cK", f["cK"], "%s e. KEx" % C0), ("pn", f["pn"], "%s e. _om" % NPF), ("kpC", f["kpC"], KPS(C0, NPF))]}
        tyK, top, _e = kity_at(p, cc, PB, pb_, pbss, pbN, QKX, L(qkd, "%s e. %s" % (QKX, D2)), ff, L(gqx, KG.KGQEX))
        pK, kpY, bdY, xe, UNI = py_facts(p, cc, "b", bo, tyK, top, L(spk, "%s e. KEx" % SPS), L(f["kpP"], KPS(As, Pp)))
        inu = in_uni(p, cc, UNI, cc.get(QX_H[0]), cc.get(QX_H[1]))
        zX = cc.st("eleqtrrd", [inu, xe], "%s e. %s" % (QKX, XTl(PYJ("b"), "suc %s" % Pp, R0, "S", "U")))
        UVJ = "A. j e. %s ( U ` ( N ` j ) ) = %s" % (NF, KVPJ("j"))
        uv = rsp_at(p, cc, "j", "b", NF, lambda j: "( U ` ( N ` %s ) ) = %s" % (j, KVPJ(j)), cc.get(UVJ), bN)
        HJ = tinst(KG.KPJV_H, {"J": "b", "Z": QKX})
        return apply(p, cc, "kpjv", HJ, tsub(KG.KPJV, {"J": "b", "Z": QKX}), {"b e. _om": bo, "%s e. KEx" % PYJ("b"): pK, KPS(PYJ("b"), "suc %s" % Pp): kpY,
                                                                                "%s e. %s" % (QKX, XTl(PYJ("b"), "suc %s" % Pp, R0, "S", "U")): zX, "( U ` ( N ` b ) ) = %s" % KVPJ("b"): uv})
    ral_intro(p, c, "j", "b", NF, lambda j: "%s = ( %s ` %s )" % (KI(PJs(j), WQ), FPf(j), QKX), pb)
    p.done()


K0 = Ks("(/)")
MKC1 = "( ( KBa ` <. <. 2o , <. %s , %s >. >. , %s >. ) ` 1o )" % (K0, US1, Pp)
MKA = ttok(E.MKA.pr(), {"d": "D", "n": "N"})
assert MKA == k57k.SQ(MKC1, NF), MKA
FCs = FCfun("D", "(/)", "S")
assert FCs == "( z e. %s |-> %s )" % (D2, CV("z")), FCs
KMKAB_H = (STH, (PRJH, KVCALL), QX_H)
KMKAB = "%s = X" % KI(MKA, WQ)


def gen_kmkab():
    p = P("kmkab", "At a valuation of the parameters and an element ` X ` of a structure, the constructor applied to the parameters and the projections of ` X ` has the value ` X ` .")
    c = Ctx(p, KMKAB_H)
    g = c.get
    f = st0(p, c)
    sS, sT, sU, sP = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("%s e. _om" % Pp)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    gU = g(QX_H[0])
    HNMl = "( ( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) )" % (
        D1, R0, D2, D3, D3, As, Pp, KPS(As, Pp), AGR, NMA)
    hnm = c.st("jca", [c.st("jca", [c.st("jca", [sS, r0], "( S e. %s /\\ %s e. %s )" % (D1, R0, D2)), c.st("jca", [sT, sU], "( T e. %s /\\ U e. %s )" % (D3, D3))],
                                    "( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (D1, R0, D2, D3, D3)),
                       c.st("jca", [c.st("3jca", [g("%s e. KEx" % As), sP, f["kpP"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, Pp, KPS(As, Pp))),
                                    c.st("3jca", [g("Y e. ~P _om"), g(AGR), g(NMA)], "( Y e. ~P _om /\\ %s /\\ %s )" % (AGR, NMA))],
                            "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) )" % (As, Pp, KPS(As, Pp), AGR, NMA))], HNMl)
    xeq = c.st("syl", [hnm, p.st("kxtnm", [], "( %s -> %s = %s )" % (HNMl, XTl(As, Pp, R0, "S", "T"), XTl(As, Pp, R0, "S", "U")))], "%s = %s" % (XTl(As, Pp, R0, "S", "T"), XTl(As, Pp, R0, "S", "U")))
    gT = c.st("eleqtrrd", [gU, xeq], "Q e. %s" % XTl(As, Pp, R0, "S", "T"))
    qD, xL, qkd = q_facts(p, c, f)
    pjq = apply(p, c, "kpjq", KPJQ_H, KPJQ, {})
    fp = apply(p, c, "kstfp", KSTFP_H, KSTFP, {"Q e. %s" % XTl(As, Pp, R0, "S", "T"): gT})
    CONJ = "( X = %s /\\ A. j e. %s %s )" % (CV("q"), NF, K8.FPV("j"))
    c2 = Ctx(p, (c.t, "q e. %s" % XQ))
    c3 = Ctx(p, (c2.t, CONJ))
    ch3 = [c.H, c2.H, c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    g3 = c3.get
    f3 = st0(p, c3)
    qX3 = up(p, c2.get("q e. %s" % XQ), "q e. %s" % XQ, [c2.H, c3.H])
    xq = c3.st("simpld", [g3(CONJ)], "X = %s" % CV("q"))
    allj = c3.st("simprd", [g3(CONJ)], "A. j e. %s %s" % (NF, K8.FPV("j")))
    sF3, sP3, sS3, sT3, sU3 = f3["sF"], g3("%s e. _om" % Pp), g3("S e. %s" % D1), g3("T e. %s" % D3), g3("U e. %s" % D3)
    qD3, xL3, qkd3 = L3(qD, "Q e. %s" % D2), L3(xL, "X e. LW"), L3(qkd, "%s e. %s" % (QKX, D2))
    # q reaches the constructor's fields at U
    qc0, srt = K8.q_c0(p, c3, f3, L3(gT, "Q e. %s" % XTl(As, Pp, R0, "S", "T")))
    qj = K8.join(p, c3, f3, qc0, qX3, srt)
    UN0 = "A. k e. %s %s = %s" % (Pp, k57j.DM(C0, "k"), k57j.DM(As, "k"))
    xn = apply(p, c3, "kxtnmc", k57j.KXTNMC_H, k57j.KXTNMC, {"%s e. KEx" % C0: f3["cK"], "%s e. _om" % NF: sF3, KPS(C0, NPF): f3["kpC"], UN0: f3["un0"]})
    qU = c3.st("eleqtrd", [qj, xn], "q e. %s" % XTl(C0, NPF, R0, "S", "U"))
    BC = k57j.BC
    SRB = "( ( S e. %s /\\ Q e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, D2, D3, BC, NF, KPS(BC, NF))
    srb = c3.st("jca", [c3.st("3jca", [sS3, qD3, sT3], "( S e. %s /\\ Q e. %s /\\ T e. %s )" % (D1, D2, D3)), c3.st("3jca", [f3["bK"], sF3, f3["kpB"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BC, NF, KPS(BC, NF)))], SRB)
    H3B = "A. v e. _om ( q ` ( %s +o v ) ) = ( Q ` v )" % NF
    qsh2 = c3.st("syl2anc", [srb, qX3, p.st("kxtshr", [], "( ( %s /\\ q e. %s ) -> ( q e. %s /\\ %s ) )" % (SRB, XQ, D2, H3B))], "( q e. %s /\\ %s )" % (D2, H3B))
    qd2, h3b = c3.st("simpld", [qsh2], "q e. %s" % D2), c3.st("simprd", [qsh2], H3B)
    # the projections' values at ( Q KCons X ) are q's field values
    PJV = lambda j: "%s = ( q ` %s )" % (KI(PJs(j), WQ), KSB(NF, "suc %s" % j))

    def pb2(cc):
        ch = [c3.H, cc.H]
        bN = cc.get("b e. %s" % NF)
        a = rsp_at(p, cc, "j", "b", NF, lambda j: "%s = ( %s ` %s )" % (KI(PJs(j), WQ), FPf(j), QKX), up(p, pjq, KPJQ, [c.H, c2.H, c3.H, cc.H]), bN)
        b_ = rsp_at(p, cc, "j", "b", NF, K8.FPV, up(p, allj, "A. j e. %s %s" % (NF, K8.FPV("j")), ch), bN)
        return cc.st("eqtrd", [a, b_], PJV("b"))
    pjall = ral_intro(p, c3, "j", "b", NF, PJV, pb2)
    MS = {"A": MKC1, "M": NF, "Z": QKX}
    HS = tinst(k57k.KMKSP_H, MS)
    SPc = tsub(k57k.KMKSP, MS)
    sp = apply(p, c3, "kmksp", HS, SPc, {"%s e. _V" % MKC1: c3.st("a1i", [p.st("fvex", [], "%s e. _V" % MKC1)], "%s e. _V" % MKC1), "%s e. %s" % (QKX, D2): qkd3, "q e. %s" % D2: qd2,
                                         "%s e. _om" % NF: sF3, tsub(k57k.PJH, MS): pjall})
    # the constructor's value at S
    kvc = rsp_at(p, c3, "j", "(/)", Mm, lambda j: "( U ` %s ) = ( KVc ` <. D , <. %s , U >. >. )" % (Ks(j), j), g3(KVCALL), f3["z1"])
    VCB = VCbody("D", "(/)", "U")
    vcb = c3.st("syl3anc", [g3("D e. _V"), c3.st("a1i", [p.st("0ex", [], "(/) e. _V")], "(/) e. _V"), c3.st("elexd", [sU3], "U e. _V"),
                            p.st("kvcval", [], "( ( D e. _V /\\ (/) e. _V /\\ U e. _V ) -> %s = %s )" % (VC("D", "(/)", "U"), VCB))], "%s = %s" % (VC("D", "(/)", "U"), VCB))
    CUU = V.CUl(C0, NPF, FCs, R0, "S", "U")
    CUs = V.CUl(C0, NPF, FCfun("D", "(/)", "s"), R0, "s", "U")
    assert VCB == "( s e. %s |-> %s )" % (D1, CUs), VCB
    v1 = c3.st("fveq1d", [kvc], "( ( U ` %s ) ` S ) = ( %s ` S )" % (K0, VC("D", "(/)", "U")))
    v2 = c3.st("fveq1d", [vcb], "( %s ` S ) = ( %s ` S )" % (VC("D", "(/)", "U"), VCB))
    v3 = c3.st("syl", [sS3, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (CUs, CUU)), p.st("eqid", [], "%s = %s" % (VCB, VCB)), p.st("fvex", [], "%s e. _V" % CUU)],
                                   "( S e. %s -> ( %s ` S ) = %s )" % (D1, VCB, CUU))], "( %s ` S ) = %s" % (VCB, CUU))
    uval = c3.st("eqtrd", [c3.st("eqtrd", [v1, v2], "( ( U ` %s ) ` S ) = ( %s ` S )" % (K0, VCB)), v3], "( ( U ` %s ) ` S ) = %s" % (K0, CUU))
    # FCs e. FD
    cz = Ctx(p, (c3.t, "u' e. %s" % D2))
    TZ = "( u' KTu %s )" % NF
    OPZ = "<. (/) , %s >." % TZ
    tz = cz.st("syl2anc", [cz.get("u' e. %s" % D2), up(p, sF3, "%s e. _om" % NF, [c3.H, cz.H]), p.st("ktulw", [], "( ( u' e. %s /\\ %s e. _om ) -> %s e. LW )" % (D2, NF, TZ))], "%s e. LW" % TZ)
    l0 = cz.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")
    oz = cz.st("syl2anc", [l0, tz, p.st("lwop", [], "( ( (/) e. LW /\\ %s e. LW ) -> %s e. LW )" % (TZ, OPZ))], "%s e. LW" % OPZ)
    ifl = cz.st("ifcld", [l0, oz], "%s e. LW" % CV("u'"))
    FCu = "( u' e. %s |-> %s )" % (D2, CV("u'"))
    fcu = fd_of(p, c3, FCu, "u'", CV("u'"), ifl)
    cbf = c3.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( z = u' -> %s = %s )" % (CV("z"), CV("u'")))], "%s = %s" % (FCs, FCu))], "%s = %s" % (FCs, FCu))
    fcD = c3.st("eqeltrd", [cbf, fcu], "%s e. %s" % (FCs, FD))
    # the arguments after the constructor: ( Q KCons X ) shifted by one is Q , which q ends in
    QQ = lambda o: "( %s ` ( 1o +o %s ) ) = ( q ` ( %s +o %s ) )" % (QKX, o, NF, o)

    def q1(cc):
        ch = [c3.H, cc.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bP = cc.get("b e. %s" % Pp)
        bo = cc.st("syl2anc", [bP, L(sP3, "%s e. _om" % Pp), p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (Pp, Pp))], "b e. _om")
        cm = cc.st("syl2anc", [cc.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"), bo, p.st("nnacom", [], "( ( 1o e. _om /\\ b e. _om ) -> ( 1o +o b ) = ( b +o 1o ) )")], "( 1o +o b ) = ( b +o 1o )")
        sb = cc.st("eqtrd", [cm, cc.st("syl", [cc.st("syl", [bo, p.st("nnon", [], "( b e. _om -> b e. On )")], "b e. On"), p.st("oa1suc", [], "( b e. On -> ( b +o 1o ) = suc b )")], "( b +o 1o ) = suc b")], "( 1o +o b ) = suc b")
        t2 = cc.st("fveq2d", [sb], "( %s ` ( 1o +o b ) ) = ( %s ` suc b )" % (QKX, QKX))
        t3 = cc.st("syl3anc", [L(qD3, "Q e. %s" % D2), L(xL3, "X e. LW"), bo, p.st("kconsvs", [], "( ( Q e. %s /\\ X e. LW /\\ b e. _om ) -> ( %s ` suc b ) = ( Q ` b ) )" % (D2, QKX))], "( %s ` suc b ) = ( Q ` b )" % QKX)
        t4 = rsp_at(p, cc, "v", "b", "_om", lambda v: "( q ` ( %s +o %s ) ) = ( Q ` %s )" % (NF, v, v), L(h3b, H3B), bo)
        return cc.st("eqtr4d", [cc.st("eqtrd", [t2, t3], "( %s ` ( 1o +o b ) ) = ( Q ` b )" % QKX), t4], QQ("b"))
    agq = ral_intro(p, c3, "o", "b", Pp, QQ, q1)
    MV = {"S": "S", "U": "U", "V": "U", "H": K0, "E": C0, "P": Pp, "M": NF, "F": FCs, "Z": "q", "R": QKX, "K": "1o"}
    HV = tinst(k57k.KVAPP2_H, MV)
    CV2 = tsub(k57k.KVAPP2, MV)
    assert CV2 == "%s = ( %s ` q )" % (k57a_aw(KI(MKC1, WQ), NF, "q"), FCs), CV2
    hb = build(p, c3, HV, {"( ( U ` %s ) ` S ) = %s" % (K0, CUU): uval, "%s e. _om" % NF: sF3, "%s e. KEx" % C0: f3["cK"], KPS(C0, NPF): f3["kpC"], "%s e. %s" % (FCs, FD): fcD,
                           "q e. %s" % XTl(C0, NPF, R0, "S", "U"): qU, "%s e. %s" % (QKX, D2): qkd3, "1o e. _om": c3.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"), "A. o e. %s %s" % (Pp, QQ("o")): agq})
    kv = c3.st("syl", [hb, p.st("kvapp2", [p.st("fvex", [], "%s e. _V" % K0)], "( %s -> %s )" % (tstr(HV), CV2))], CV2)
    fcq = c3.st("syl", [qd2, p.st("fvmpt", [p.st("!cong", [], "( z = q -> %s = %s )" % (CV("z"), CV("q"))), p.st("eqid", [], "%s = %s" % (FCs, FCs)),
                                            p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "<. (/) , ( q KTu %s ) >. e. _V" % NF)], "%s e. _V" % CV("q"))],
                                     "( q e. %s -> ( %s ` q ) = %s )" % (D2, FCs, CV("q")))], "( %s ` q ) = %s" % (FCs, CV("q")))
    r1 = c3.st("eqtrd", [c3.st("eqtrd", [sp, kv], "%s = ( %s ` q )" % (KI(MKA, WQ), FCs)), fcq], "%s = %s" % (KI(MKA, WQ), CV("q")))
    res = c3.st("eqtr4d", [r1, xq], KMKAB)
    im = p.st("ex", [res], "( %s -> ( %s -> %s ) )" % (c2.H, CONJ, KMKAB))
    c.st("mpd", [fp, p.st("rexlimdva", [im], "( %s -> ( %s -> %s ) )" % (c.H, KSTFP, KMKAB))], KMKAB)
    p.done()


def k57a_aw(v, n, r):
    from k13c import AW
    return AW(v, n, r)


if __name__ == "__main__":
    gen_kpjq()
    gen_kmkab()
    open("k57l.msrc", "w").write("\n".join(kh.L) + "\n")
