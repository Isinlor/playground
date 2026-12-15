#!/usr/bin/env python3
"""Step 4c, M4 (k43, second part): the context of ` kmvrbrec ` at a valuation
` z' ` reached through the binders of the recursor type ` KMrt ` of former
` E ` ( ` kmvrbctx ` , from k28o's kvrbctx): the levels ` SG ( s ) ` , the
parameters' valuation ` PZ ` , the recursor's values ` HH ` before the major
premise (the minor premises, then the motives, then the parameters), the
minor premises in their types ( ` kmvgd3 ` ), the per-constructor semantic
hypotheses stated for every parameters' valuation of ` E ` 's type
( ` PJS ` ).  The general conditions ` GCm ` are k16b's ` GC ` with each
constructor's codomain spine at its owner's index count.
Writes k43b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import D1, D2, D3, KPS, KI, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, PARt, SPA
from k16c import XTl, KIl
from k16d import nnacl_l, xtshr_g, fvmpt_at, elnn_l, kps_le_n, kxtdm_inst, kparxt2_inst
from k24a import KXT
from k40a import mpr
from k40b import UTD3, FORM
from k40c import G3, G3R
from k41h import Pp, NF, Mm, USp, Cs, Fs, Ks, Os, Qe
from k41a import Bs
from k41e import Qq, As, NN, KBA
from k41g import MNRF, MTF, MNR
from k42h import CLA, UIV, AGR, NI, NMP, TGF
from k42d import HSM
from k42l import HBRp
from k42m import UK, SPJ, SRXa, OWN
from k42n import KVR_H, PJL, PJm, MINh, YJh, HZH, SGEQ
import k42a
import k43a
from karith import Arith

Dq = mpr("D")
KLO = "( ( KLv ` _om ) ^m _om )"
SUBm = {"G": MNRF, "H": MTF, "S": "s"}
TB = lambda x: tinst(x, SUBm)
VRDb_H = TB(k43a.VRD2_H)
D1Ca, D1Cb, D2C, D3C = TB(k43a.D1Ca), TB(k43a.D1Cb), TB(k43a.D2C), TB(k43a.D3C)
VZ = k42a.mvrb_terms("D", "s", "E", "T", "U", x="z'")
X1, HH, ZZ, SG, PR, PZ, X0 = VZ["X1"], VZ["HH"], VZ["ZZ"], VZ["SG"], VZ["PR"], VZ["PZ"], VZ["X0"]
assert X1 == k43a.X1 and HH == k43a.HH and ZZ == k43a.ZZ and SG == TB(k43a.SGp) and X0 == k43a.X0
GGp = k43a.GGp
PZw = PARt(ZZ, Qq)
SZH = {"S": SG, "Z": PZ, "H": HH}
# the general conditions: k16b's GC with the codomain spine at the owner's index count
GCo = lambda o: "( ( %s e. KEx /\\ %s e. _om ) /\\ ( %s e. _om /\\ %s /\\ %s ) )" % (Cs(o), Fs(o), Ks(o), KPS(Cs(o), "( %s +o %s )" % (Pp, Fs(o))), SPA(Bs(o), Qe(Os(o))))
GC = "A. j' e. %s %s" % (Mm, GCo("j'"))
NMA = "A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (NN, DM(As, "k"))
UNIF = "A. j e. %s A. k e. %s %s = %s" % (Mm, Pp, DM(Cs("j"), "k"), DM(As, "k"))
CYf = lambda z: Dq_cy(z)


def Dq_cy(z):
    from k40a import MCY
    return MCY("D", SG, "T", z, "E")


HLEb = "( ( %s /\\ -. %s = (/) ) -> A. z e. %s A. a e. %s A. b e. %s a = b )" % (PR, Dq["LG"], XTl(As, NN, R0, SG, "T"), CYf("z"), CYf("z"))
# the semantic per-constructor hypotheses of kmvrbrec, for every parameters' valuation z of E's type
PJSEM = [NMP, TGF] + leaves(HSM) + [HBRp, UK, SPJ, SRXa]
assert all(l in PJL for l in PJSEM)
XPz = XTl(As, Pp, R0, SG, "U")
PJZb = lambda l, z: "A. m e. %s %s" % (Mm, tinst(l, {"S": SG, "Z": z, "J": "m"}))
PJZ_L = ["A. z e. %s %s" % (XPz, PJZb(l, "z")) for l in PJSEM]
assert len(PJZ_L) == 12
PJS = ((tuple(PJZ_L[0:3]), tuple(PJZ_L[3:6]), tuple(PJZ_L[6:9])), tuple(PJZ_L[9:12]))
SEMm = ((GC, G3R, CLA), (UIV, UTD3, ("Y e. ~P _om", AGR, NI)), ((NMA, UNIF, HLEb), (FORM, OWN, "E e. %s" % NF), PJS))
KMVRBPT_H = (VRDb_H, ("T e. %s" % D3, SEMm))
KVRC_H = tinst(KVR_H, SZH)
SGj = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` s ) )" % USp


def ctx_facts(p, c):
    """labels of the decomposition of z' (kmvgd1 - kmvgd3) in a context containing KMVRBPT_H"""
    g = c.get
    f = {}
    d1 = kasm.apply(p, c, "kmvgd1", VRDb_H[0], TB(k43a.D1C), {})
    d2 = kasm.apply(p, c, "kmvgd2", VRDb_H, D2C, {})
    f["zK"] = c.st("simpld", [d2], "%s e. %s" % (ZZ, XTl(KBA, Qq, GGp, "s", "U")))
    f["zA"] = c.st("simprd", [d2], "%s e. %s" % (ZZ, XTl(As, NN, R0, SG, "U")))
    d3 = kasm.apply(p, c, "kmvgd3", VRDb_H[0], D3C, {})
    f["allj"] = c.st("simprd", [d3], "A. j e. %s %s" % (Mm, TB(k43a.JC("j"))))
    f["alle"] = c.st("simpld", [d3], "A. e e. %s %s" % (NF, TB(k43a.MOC("e"))))
    a = c.st("simpld", [d1], D1Ca)
    b = c.st("simprd", [d1], D1Cb)
    f["x1L"] = c.st("simp1d", [a], "%s e. %s" % (X1, XTl(k43a.LA, Qq, HH, "s", "U")))
    f["hD"] = c.st("simp1d", [b], "%s e. %s" % (HH, D2))
    f["gD"] = c.st("simp2d", [b], "%s e. %s" % (GGp, D2))
    sS, sP, sQ, sM, sU, sN = g("s e. %s" % D1), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("U e. %s" % D3), g("%s e. _om" % NF)
    f.update(sS=sS, sP=sP, sQ=sQ, sM=sM, sU=sU, sN=sN)
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    sgj = c.st("syl2anc", [sS, us, p.st("kusucl", [], "( ( s e. %s /\\ %s e. %s ) -> %s e. %s )" % (D1, USp, KLO, SGj, D1))], "%s e. %s" % (SGj, D1))
    ej = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> ( ( KEv ` ( %s ` j ) ) ` s ) = ( ( KEv ` ( %s ` j' ) ) ` s ) )" % (USp, USp))], "%s = %s" % (SGj, SG))
    f["ej"] = ej
    f["sgd"] = c.st("eqeltrrd", [c.st("a1i", [ej], "%s = %s" % (SGj, SG)), sgj], "%s e. %s" % (SG, D1))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    f["r0"] = r0
    nn = nnacl_l(p, c, Pp, sP, Qq, sQ)
    f["nn"] = nn
    sA, kpA = g("%s e. KEx" % As), g(KPS(As, NN))
    f["zD"] = c.st("simpld", [xtshr_g(p, c, As, sA, NN, nn, kpA, R0, r0, ZZ, f["zA"], SG, f["sgd"], "U", sU)], "%s e. %s" % (ZZ, D2))
    pzq = p.st("cbvmptv", [p.st("!cong", [], "( w = w0 -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o w0 ) ) )" % (ZZ, Qq, ZZ, Qq))], "%s = %s" % (PZw, PZ))
    f["pzq"] = pzq
    pwD = c.st("syl2anc", [f["zD"], sQ, p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (ZZ, D2, Qq, PZw, D2))], "%s e. %s" % (PZw, D2))
    f["pzD"] = c.st("eqeltrd", [c.st("eqcomd", [c.st("a1i", [pzq], "%s = %s" % (PZw, PZ))], "%s = %s" % (PZ, PZw)), pwD], "%s e. %s" % (PZ, D2))
    return f


def gcc(p, c, c2, gc):
    return rsp_at(p, c2, "j'", "c", Mm, GCo, up(p, gc, GC, [c.H, c2.H]), c2.get("c e. %s" % Mm))


def g3_from_gc(p, c, gc):
    """( c.H -> G3 ) from GC"""

    def pg3(c2):
        gca = gcc(p, c, c2, gc)
        g1 = c2.st("simpld", [gca], "( %s e. KEx /\\ %s e. _om )" % (Cs("c"), Fs("c")))
        cK, fo_ = c2.st("simpld", [g1], "%s e. KEx" % Cs("c")), c2.st("simprd", [g1], "%s e. _om" % Fs("c"))
        NA = "( %s +o %s )" % (Pp, Fs("c"))
        kpc = c2.st("simp2d", [c2.st("simprd", [gca], "( %s e. _om /\\ %s /\\ %s )" % (Ks("c"), KPS(Cs("c"), NA), SPA(Bs("c"), Qe(Os("c")))))], KPS(Cs("c"), NA))
        sP2 = c2.get("%s e. _om" % Pp)
        kpcP = kps_le_n(p, c2, Cs("c"), Pp, NA, None, None, c2.st("syl2anc", [sP2, fo_, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs("c"), Pp, NA))], "%s C_ %s" % (Pp, NA)), kpc)
        bK = c2.st("syl3anc", [cK, sP2, kpcP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs("c"), Pp, KPS(Cs("c"), Pp), BD(Cs("c"), Pp)))], "%s e. KEx" % BD(Cs("c"), Pp))
        kb = c2.st("syl2anc", [c2.st("jca", [cK, kpc], "( %s e. KEx /\\ %s )" % (Cs("c"), KPS(Cs("c"), NA))), c2.st("jca", [sP2, fo_], "( %s e. _om /\\ %s e. _om )" % (Pp, Fs("c"))),
                               p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (Cs("c"), KPS(Cs("c"), NA), Pp, Fs("c"), KPS(BD(Cs("c"), Pp), Fs("c"))))], KPS(BD(Cs("c"), Pp), Fs("c")))
        return c2.st("3jca", [fo_, bK, kb], "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs("c"), BD(Cs("c"), Pp), KPS(BD(Cs("c"), Pp), Fs("c"))))
    g3 = ral_intro(p, c, "o", "c", Mm, lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs(o), BD(Cs(o), Pp), KPS(BD(Cs(o), Pp), Fs(o))), pg3)
    assert G3 == "A. o e. %s ( %s e. _om /\\ %s e. KEx /\\ %s )" % (Mm, Fs("o"), BD(Cs("o"), Pp), KPS(BD(Cs("o"), Pp), Fs("o")))
    return g3


def gen_kmvrbctx():
    p = P("kmvrbctx", "The context of ` kmvrbrec ` at a valuation reached through the binders of the recursor type of former ` E ` of a mutual block.")
    c = Ctx(p, KMVRBPT_H)
    g = c.get
    f = ctx_facts(p, c)
    sS, sP, sQ, sM, sU, sN = f["sS"], f["sP"], f["sQ"], f["sM"], f["sU"], f["sN"]
    gc = g(GC)
    facts = {"%s e. %s" % (SG, D1): f["sgd"], "%s e. %s" % (PZ, D2): f["pzD"], "%s e. %s" % (HH, D2): f["hD"],
             "%s = %s" % (SGj, SG): c.st("a1i", [f["ej"]], "%s = %s" % (SGj, SG))}
    assert tinst(SGEQ, SZH) == "%s = %s" % (SGj, SG)
    facts[G3] = g3_from_gc(p, c, gc)
    # HZH : the recursor's values after the minor premises and the motives are the parameters
    MNF = "( %s +o %s )" % (Mm, NF)
    cn = Ctx(p, (c.t, "l e. _om"))
    chn = [c.H, cn.H]
    nl = cn.get("l e. _om")
    Ln = lambda lab, st: up(p, lab, st, chn)
    A = Arith(p, cn, {Mm: Ln(sM, "%s e. _om" % Mm), Qq: Ln(sQ, "%s e. _om" % Qq), NF: Ln(sN, "%s e. _om" % NF), "l": nl})
    ML = "( %s +o l )" % MNF
    q1 = fvmpt_at(p, cn, "t'", HH, lambda x: "( %s ` ( %s +o %s ) )" % (X1, Qq, x), ML, A.mem(ML), p.st("fvex", [], "( %s ` ( %s +o %s ) ) e. _V" % (X1, Qq, ML)))
    ql = A.mem("( %s +o l )" % Qq)
    q2 = fvmpt_at(p, cn, "w0", PZ, lambda x: "( %s ` ( %s +o %s ) )" % (ZZ, Qq, x), "l", nl, p.st("fvex", [], "( %s ` ( %s +o l ) ) e. _V" % (ZZ, Qq)))
    IFq = lambda x: "( %s ` if ( %s e. %s , %s , ( %s +o %s ) ) )" % (X1, x, Qq, x, MNF, x)
    q3 = fvmpt_at(p, cn, "q'", ZZ, IFq, "( %s +o l )" % Qq, ql, p.st("fvex", [], "%s e. _V" % IFq("( %s +o l )" % Qq)))
    QL = "( %s +o l )" % Qq
    nq = cn.st("mpbid", [A.le(Qq, QL),
                         cn.st("syl2anc", [cn.st("syl", [Ln(sQ, "%s e. _om" % Qq), p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Qq, Qq))], "%s e. On" % Qq),
                                           cn.st("syl", [ql, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (QL, QL))], "%s e. On" % QL),
                                           p.st("ontri1", [], "( ( %s e. On /\\ %s e. On ) -> ( %s C_ %s <-> -. %s e. %s ) )" % (Qq, QL, Qq, QL, QL, Qq))], "( %s C_ %s <-> -. %s e. %s )" % (Qq, QL, QL, Qq))],
               "-. %s e. %s" % (QL, Qq))
    MQL = "( %s +o %s )" % (MNF, QL)
    q4 = cn.st("fveq2d", [cn.st("iffalsed", [nq], "if ( %s e. %s , %s , %s ) = %s" % (QL, Qq, QL, MQL, MQL))], "%s = ( %s ` %s )" % (IFq(QL), X1, MQL))
    ar = cn.st("fveq2d", [A.eq("( %s +o %s )" % (Qq, ML), MQL)], "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (X1, Qq, ML, X1, MQL))
    lhs = cn.st("eqtrd", [q1, ar], "( %s ` %s ) = ( %s ` %s )" % (HH, ML, X1, MQL))
    rhs = cn.st("eqtrd", [cn.st("eqtrd", [q2, q3], "( %s ` l ) = %s" % (PZ, IFq(QL))), q4], "( %s ` l ) = ( %s ` %s )" % (PZ, X1, MQL))
    hz = cn.st("eqtr4d", [lhs, rhs], "( %s ` %s ) = ( %s ` l )" % (HH, ML, PZ))
    HZHb = tinst(HZH, SZH)
    hzh = ral_intro(p, c, "n", "l", "_om", lambda n: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (HH, MNF, n, PZ, n), lambda c2: hz)
    assert HZHb == "A. n e. _om ( %s ` ( %s +o n ) ) = ( %s ` n )" % (HH, MNF, PZ), HZHb
    facts[HZHb] = hzh

    # the structural per-constructor hypotheses
    def per_m(body, prove):
        return ral_intro(p, c, "m", "c", Mm, lambda m: tinst(body, dict(SZH, J=m)), prove)
    CJK = "%s e. KEx" % Cs("J")
    facts[tinst(PJm(CJK), SZH)] = per_m(CJK, lambda c2: c2.st("simpld", [c2.st("simpld", [gcc(p, c, c2, gc)], "( %s e. KEx /\\ %s e. _om )" % (Cs("c"), Fs("c")))], "%s e. KEx" % Cs("c")))
    KPC = KPS(Cs("J"), "( %s +o %s )" % (Pp, Fs("J")))
    GC2 = lambda c_: "( %s e. _om /\\ %s /\\ %s )" % (Ks(c_), KPS(Cs(c_), "( %s +o %s )" % (Pp, Fs(c_))), SPA(Bs(c_), Qe(Os(c_))))
    assert KPC in PJL and CJK in PJL
    facts[tinst(PJm(KPC), SZH)] = per_m(KPC, lambda c2: c2.st("simp2d", [c2.st("simprd", [gcc(p, c, c2, gc)], GC2("c"))], KPS(Cs("c"), "( %s +o %s )" % (Pp, Fs("c")))))
    KSO = "%s e. _om" % Ks("J")
    assert KSO in PJL
    facts[tinst(PJm(KSO), SZH)] = per_m(KSO, lambda c2: c2.st("simp1d", [c2.st("simprd", [gcc(p, c, c2, gc)], GC2("c"))], "%s e. _om" % Ks("c")))
    # the parameters' valuation is reached through each constructor's parameter binders
    sA, kpA = g("%s e. KEx" % As), g(KPS(As, NN))
    pzA, _ = kparxt2_inst(p, c, As, sA, Pp, sP, Qq, sQ, kpA, R0, f["r0"], ZZ, f["zA"], s=SG, sl=f["sgd"], t="U", tl=sU)
    pzX = c.st("eqeltrrd", [c.st("a1i", [f["pzq"]], "%s = %s" % (PZw, PZ)), pzA], "%s e. %s" % (PZ, XPz))
    for l, pl in zip(PJSEM, PJZ_L):
        facts[PJZb(l, PZ)] = rsp_at(p, c, "z", PZ, XPz, lambda z, l=l: PJZb(l, z), g(pl), pzX)
    PZC = "%s e. %s" % (PZ, KXT(Cs("J"), Pp, SG, R0, "U"))
    assert tinst("Z e. %s" % KXT(Cs("J"), Pp, "S", R0, "U"), SZH) == PZC and "Z e. %s" % KXT(Cs("J"), Pp, "S", R0, "U") in PJL
    unif = g(UNIF)

    def ppz(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        cM = c2.get("c e. %s" % Mm)
        gca = gcc(p, c, c2, gc)
        cK = c2.st("simpld", [c2.st("simpld", [gca], "( %s e. KEx /\\ %s e. _om )" % (Cs("c"), Fs("c")))], "%s e. KEx" % Cs("c"))
        fo_ = c2.st("simprd", [c2.st("simpld", [gca], "( %s e. KEx /\\ %s e. _om )" % (Cs("c"), Fs("c")))], "%s e. _om" % Fs("c"))
        NA = "( %s +o %s )" % (Pp, Fs("c"))
        kpc = c2.st("simp2d", [c2.st("simprd", [gca], GC2("c"))], KPS(Cs("c"), NA))
        sP2 = L(sP, "%s e. _om" % Pp)
        kpcP = kps_le_n(p, c2, Cs("c"), Pp, NA, None, None, c2.st("syl2anc", [sP2, fo_, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs("c"), Pp, NA))], "%s C_ %s" % (Pp, NA)), kpc)
        kpAP = kps_le_n(p, c2, As, Pp, NN, None, None, c2.st("syl2anc", [sP2, L(sQ, "%s e. _om" % Qq), p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN)), L(kpA, KPS(As, NN)))
        unm = rsp_at(p, c2, "j", "c", Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), L(unif, UNIF), cM)
        xq = kxtdm_inst(p, c2, Cs("c"), cK, As, L(sA, "%s e. KEx" % As), Pp, sP2, kpcP, kpAP, unm, R0, L(f["r0"], "%s e. %s" % (R0, D2)), s=SG, sl=L(f["sgd"], "%s e. %s" % (SG, D1)), t="U", tl=L(sU, "U e. %s" % D3))
        pw = c2.st("eleqtrrd", [L(pzA, "%s e. %s" % (PZw, XTl(As, Pp, R0, SG, "U"))), xq], "%s e. %s" % (PZw, XTl(Cs("c"), Pp, R0, SG, "U")))
        return c2.st("eqeltrrd", [c2.st("a1i", [f["pzq"]], "%s = %s" % (PZw, PZ)), pw], "%s e. %s" % (PZ, XTl(Cs("c"), Pp, R0, SG, "U")))
    assert XTl(Cs("c"), Pp, R0, SG, "U") == KXT(Cs("c"), Pp, SG, R0, "U")
    facts[tinst(PJm("Z e. %s" % KXT(Cs("J"), Pp, "S", R0, "U")), SZH)] = per_m("Z e. %s" % KXT(Cs("J"), Pp, "S", R0, "U"), ppz)
    # the minor premises in their types (kmvgd3)
    MJl = "%s e. %s" % (MINh("J"), KI(MNR("J"), "<. s , <. %s , U >. >." % YJh("J")))
    assert MJl in PJL

    def pmj(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        cM = c2.get("c e. %s" % Mm)
        JCc = TB(k43a.JC("c"))
        jc = rsp_at(p, c2, "j", "c", Mm, lambda j: TB(k43a.JC(j)), L(f["allj"], "A. j e. %s %s" % (Mm, TB(k43a.JC("j")))), cM)
        MI = k43a.MINa("c")
        SHc = TB(k43a.SHW(k43a.KJ("c")))
        M1 = "%s e. %s" % (MI, KIl("( %s ` c )" % MNRF, SHc, "s", "U"))
        m1 = c2.st("elin1d", [jc], M1)
        cO = elnn_l(p, c2, "c", cM, Mm, L(sM, "%s e. _om" % Mm))
        fv = fvmpt_at(p, c2, "a'", MNRF, MNR, "c", cO, p.st("fvex", [], "%s e. _V" % MNR("c")))
        m2, M2 = rw(p, c2, m1, M1, fv, "( %s ` c )" % MNRF, MNR("c"))
        YH = tinst(YJh("c"), SZH)
        yq = c2.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = y0 -> ( %s ` ( suc %s +o w ) ) = ( %s ` ( suc %s +o y0 ) ) )" % (HH, k43a.KJ("c"), HH, k43a.KJ("c")))], "%s = %s" % (SHc, YH))], "%s = %s" % (SHc, YH))
        m3, M3 = rw(p, c2, m2, M2, yq, SHc, YH)
        assert M3 == tinst(MJl, dict(SZH, J="c")), (M3[:300], tinst(MJl, dict(SZH, J="c"))[:300])
        return m3
    facts[tinst(PJm(MJl), SZH)] = per_m(MJl, pmj)
    miss = kasm.missing(c, KVRC_H, facts)
    assert not miss, [m_[:160] for m_ in miss]
    kasm.build(p, c, KVRC_H, facts)
    p.done()


from k13c import AW
from k40a import MCO, MRX
from k24a import ROOT
from k28k import fd2
from k42l import kawext
import k42n
TREESz, FSTz, MRELz, COHz, MOTVz = VZ["TREES"], VZ["FST"], VZ["MREL"], VZ["COH"], VZ["MOTV"]
MOE = VZ["MOf"]("E")
assert MOE == k43a.MOf("E")
RECz = lambda w: "( %s LWr <. %s , %s >. )" % (TREESz, FSTz, w)
assert tinst(k42n.KVR_C, dict(SZH, W="n")) == "%s e. ( %s \" { n } )" % (RECz("n"), MRELz)
IMG = lambda v: "( %s \" { %s } )" % (AW(MOE, Qq, ZZ), v)
TGT = lambda w: "%s e. %s" % (RECz(w), IMG("if ( %s , (/) , %s )" % (PR, w)))
CYZ = CYf(ZZ)
COw = MCO("D", SG, "T", PZw)
RXw = lambda w: MRX("D", SG, "T", PZw, ROOT(w))
RXz = lambda w: MRX("D", SG, "T", PZ, ROOT(w))
IZ = "( i e. %s |-> ( %s ` i ) )" % (Qq, ZZ)
OPZ = "<. E , %s >." % IZ
assert CYZ == "{ t e. %s | %s = %s }" % (COw, RXw("t"), OPZ)
assert VZ["ROOTV"]("n") == RXz("n")
LIZ = "( l' e. _om |-> ( %s ` l' ) )" % IZ
IFBz = lambda w: "if ( %s e. %s , %s , LW )" % (w, COHz, MOTVz(w))
assert MRELz == "LamL w' e. %s %s" % (TREESz, IFBz("w'"))
KVRCs = tstr(KVRC_H)


def gen_kmvrbcy():
    p = P("kmvrbcy", "At a valuation reached through the binders of the recursor type of former ` E ` of a mutual block, the recursion's "
          "value at every coherent tree with root former ` E ` and the major premise's indices lies in ` E ` 's motive at those indices.")
    c = Ctx(p, KMVRBPT_H)
    g = c.get
    f = ctx_facts(p, c)
    sQ = f["sQ"]
    sT, sD = g("T e. %s" % D3), g("D e. _V")
    kc = kasm.apply(p, c, "kmvrbctx", KMVRBPT_H, KVRCs, {})
    pzq = c.st("a1i", [f["pzq"]], "%s = %s" % (PZw, PZ))
    coss = c.st("syl2anc", [c.st("3jca", [f["sgd"], sT, sD], "( %s e. %s /\\ T e. %s /\\ D e. _V )" % (SG, D1, D3)), f["pzD"],
                            p.st("kmcoss", [], "( ( ( %s e. %s /\\ T e. %s /\\ D e. _V ) /\\ %s e. %s ) -> %s C_ %s )" % (SG, D1, D3, PZ, D2, COHz, TREESz))], "%s C_ %s" % (COHz, TREESz))
    moV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % MOE)], "%s e. _V" % MOE)
    eV = c.st("elexd", [g("E e. _om")], "E e. _V")
    izV = c.st("a1i", [p.st("mptex", [p.st("fvex", [], "%s e. _V" % Qq)], "%s e. _V" % IZ)], "%s e. _V" % IZ)
    o1 = c.st("syl2anc", [eV, izV, p.st("op1stg", [], "( ( E e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = E )" % (IZ, OPZ))], "( 1st ` %s ) = E" % OPZ)
    o2 = c.st("syl2anc", [eV, izV, p.st("op2ndg", [], "( ( E e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (IZ, OPZ, IZ))], "( 2nd ` %s ) = %s" % (OPZ, IZ))

    # ( l' e. _om |-> ( IZ ` l' ) ) is a valuation agreeing with ZZ below Qq
    def lw_at(cl):
        chl = [c.H, cl.H]
        c1 = Ctx(p, (cl.t, "l e. %s" % Qq))
        lQ = c1.get("l e. %s" % Qq)
        f1 = c1.st("syl", [lQ, p.st("fvmpt", [p.st("!cong", [], "( i = l -> ( %s ` i ) = ( %s ` l ) )" % (ZZ, ZZ)), p.st("eqid", [], "%s = %s" % (IZ, IZ)), p.st("fvex", [], "( %s ` l ) e. _V" % ZZ)],
                                    "( l e. %s -> ( %s ` l ) = ( %s ` l ) )" % (Qq, IZ, ZZ))], "( %s ` l ) = ( %s ` l )" % (IZ, ZZ))
        zl = c1.st("syl", [up(p, f["zD"], "%s e. %s" % (ZZ, D2), chl + [c1.H]), p.st("kfvlw", [], "( %s e. %s -> ( %s ` l ) e. LW )" % (ZZ, D2, ZZ))], "( %s ` l ) e. LW" % ZZ)
        g1 = c1.st("eqeltrd", [f1, zl], "( %s ` l ) e. LW" % IZ)
        c2 = Ctx(p, (cl.t, "-. l e. %s" % Qq))
        dm = c2.st("a1i", [p.st("dmmptss", [p.st("eqid", [], "%s = %s" % (IZ, IZ))], "dom %s C_ %s" % (IZ, Qq))], "dom %s C_ %s" % (IZ, Qq))
        nd = c2.st("ssneldd", [dm, c2.get("-. l e. %s" % Qq)], "-. l e. dom %s" % IZ)
        f2 = c2.st("syl", [nd, p.st("ndmfv", [], "( -. l e. dom %s -> ( %s ` l ) = (/) )" % (IZ, IZ))], "( %s ` l ) = (/)" % IZ)
        g2 = c2.st("eqeltrd", [f2, c2.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( %s ` l ) e. LW" % IZ)
        return p.st("pm2.61dan", [g1, g2], "( %s -> ( %s ` l ) e. LW )" % (cl.H, IZ))
    lrl = fd2(p, c, "l", "( %s ` l )" % IZ, lw_at)
    cbl = p.st("cbvmptv", [p.st("!cong", [], "( l = l' -> ( %s ` l ) = ( %s ` l' ) )" % (IZ, IZ))], "( l e. _om |-> ( %s ` l ) ) = %s" % (IZ, LIZ))
    lrD = c.st("eqeltrrid", [cbl, lrl], "%s e. %s" % (LIZ, D2))

    def ag(co):
        oQ = co.get("d e. %s" % Qq)
        oO = elnn_l(p, co, "d", oQ, Qq, up(p, sQ, "%s e. _om" % Qq, [c.H, co.H]))
        a1 = fvmpt_at(p, co, "l'", LIZ, lambda x: "( %s ` %s )" % (IZ, x), "d", oO, p.st("fvex", [], "( %s ` d ) e. _V" % IZ))
        a3 = co.st("syl", [oQ, p.st("fvmpt", [p.st("!cong", [], "( i = d -> ( %s ` i ) = ( %s ` d ) )" % (ZZ, ZZ)), p.st("eqid", [], "%s = %s" % (IZ, IZ)), p.st("fvex", [], "( %s ` d ) e. _V" % ZZ)],
                                    "( d e. %s -> ( %s ` d ) = ( %s ` d ) )" % (Qq, IZ, ZZ))], "( %s ` d ) = ( %s ` d )" % (IZ, ZZ))
        return co.st("eqtrd", [a1, a3], "( %s ` d ) = ( %s ` d )" % (LIZ, ZZ))
    agl = ral_intro(p, c, "o", "d", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (LIZ, o, ZZ, o), ag)
    kx = kawext(p, c, Qq, sQ, ZZ, f["zD"], MOE, moV, LIZ, lrD, agl)

    def pn(cn):
        ch = [c.H, cn.H]
        L = lambda lab, st: up(p, lab, st, ch)
        nC = cn.get("n e. %s" % CYZ)
        el = cn.st("sylib", [nC, p.st("elrab", [p.st("!cong", [], "( t = n -> ( %s = %s <-> %s = %s ) )" % (RXw("t"), OPZ, RXw("n"), OPZ))],
                                          "( n e. %s <-> ( n e. %s /\\ %s = %s ) )" % (CYZ, COw, RXw("n"), OPZ))], "( n e. %s /\\ %s = %s )" % (COw, RXw("n"), OPZ))
        nCw, rxw = cn.st("simpld", [el], "n e. %s" % COw), cn.st("simprd", [el], "%s = %s" % (RXw("n"), OPZ))
        nCO, _ = rw(p, cn, nCw, "n e. %s" % COw, L(pzq, "%s = %s" % (PZw, PZ)), PZw, PZ)
        rx, _ = rw(p, cn, rxw, "%s = %s" % (RXw("n"), OPZ), L(pzq, "%s = %s" % (PZw, PZ)), PZw, PZ)
        nT = cn.st("sseldd", [L(coss, "%s C_ %s" % (COHz, TREESz)), nCO], "n e. %s" % TREESz)
        rec = cn.st("syl2anc", [L(kc, KVRCs), nT, p.st("kmvrbrec", [], "( ( %s /\\ n e. %s ) -> %s e. ( %s \" { n } ) )" % (KVRCs, TREESz, RECz("n"), MRELz))], "%s e. ( %s \" { n } )" % (RECz("n"), MRELz))
        lb = cn.st("syl", [nT, p.st("lamlbeta", [p.st("!cong", [], "( w' = n -> %s = %s )" % (IFBz("w'"), IFBz("n")))], "( n e. %s -> ( %s \" { n } ) = %s )" % (TREESz, MRELz, IFBz("n")))],
                   "( %s \" { n } ) = %s" % (MRELz, IFBz("n")))
        it = cn.st("iftrued", [nCO], "%s = %s" % (IFBz("n"), MOTVz("n")))
        rm = cn.st("eleqtrd", [rec, cn.st("eqtrd", [lb, it], "( %s \" { n } ) = %s" % (MRELz, MOTVz("n")))], "%s e. %s" % (RECz("n"), MOTVz("n")))
        r1, R1 = rw(p, cn, rm, "%s e. %s" % (RECz("n"), MOTVz("n")), rx, RXz("n"), OPZ)
        r2, R2 = rw(p, cn, r1, R1, L(o1, "( 1st ` %s ) = E" % OPZ), "( 1st ` %s )" % OPZ, "E")
        r3, R3 = rw(p, cn, r2, R2, L(o2, "( 2nd ` %s ) = %s" % (OPZ, IZ)), "( 2nd ` %s )" % OPZ, IZ)
        MOT3 = "( %s \" { if ( %s , (/) , n ) } )" % (AW(MOE, Qq, LIZ), PR)
        assert R3 == "%s e. %s" % (RECz("n"), MOT3), R3[-600:]
        im = cn.st("imaeq1d", [L(kx, "%s = %s" % (AW(MOE, Qq, LIZ), AW(MOE, Qq, ZZ)))], "%s = %s" % (MOT3, IMG("if ( %s , (/) , n )" % PR)))
        return cn.st("eleqtrd", [r3, im], TGT("n"))
    ral_intro(p, c, "n", "n", CYZ, TGT, pn)
    p.done()


if __name__ == "__main__":
    gen_kmvrbctx()
    gen_kmvrbcy()
    open("k43b.msrc", "w").write("\n".join(kh.L) + "\n")
