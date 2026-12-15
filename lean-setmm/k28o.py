#!/usr/bin/env python3
"""Step 4b (k28, fifteenth part): the recursor's value at a valuation
reached through the binders of ` KRtr ` ( ` kvrbpt ` ): the context of
` kvrbrec ` at that valuation ( ` kvrbctx ` : the levels ` SG ( s ) ` , the
parameters' valuation ` PZ ` , the recursor's values ` H ` before the
major premise, the minor premises in their types from ` kvgd3 ` ), every
coherent tree with the major premise's indices sent into the motive at the
indices ( ` kvrbcy ` ), the major premise in the type former's value
( ` kvrbx0 ` ), and the three regimes as in ` kvrpt ` .  Writes k28o.msrc."""
import re
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import D1, D2, D3, FD, KPS, KI, up, rw
from k13c import ral_intro, rsp_at, AW
from k15b import R0
from k16a import BD, DM, UL, PARt
from k16b import USp, Pp, Qq, Mm, Is, As, NN, Cs, Fs, Ks, Bs, GC, GCo, HD_t, LG, KBA
from k16c import XTl, KIl
import k16d
from k16d import nnacl_l, xtshr_g, fvmpt_at, elnn_l, kps_le_n, kxtdm_inst, kparxt2_inst, NMA, UNIF
import k27g
from k27f import MNRF, MNR
from k24a import CY, CO, RX, ROOT, KXT, LB, BR
from k24b import G3, G3R, Bo, fo
from k24n import UIV, AGR, CLA, NMP
import k28c
from k28c import UTD3
from k28d import HSM
from k28l import HBRp
from k28m import UK
from k24p import SPJ, SRXa
import k28a
import k28n
from k28n import KVR_H, KVR_C, PJL, PJm, MINh, YJh
from karith import Arith

NSg = k27g.NS
SUBz = {"G": MNRF, "S": "s"}
TB = lambda x: tinst(x, SUBz)
VRDb_H = TB(NSg["VRD_H"])
D1Cb, D2Cb, D3Cb, D4Cb = TB(NSg["D1C"]), TB(NSg["D2C"]), TB(NSg["D3C"]), TB(NSg["D4C"])
JCb = lambda j: TB(NSg["JC"](j))
VZ = k28a.vrb_terms("D", "s", "T", "U", x="z'")
X1, HH, ZZ, SG, PR, PZ, MO, X0 = VZ["X1"], VZ["HH"], VZ["ZZ"], VZ["SG"], VZ["PR"], VZ["PZ"], VZ["MO"], VZ["X0"]
assert SG == TB(k16d.SGp) and HH == k16d.HH and ZZ == k16d.ZZ and MO == k16d.MO and X0 == k16d.X0
PZw = PARt(ZZ, Qq)
assert PZw == k16d.PZZ
YJw = k16d.YJ
SZH = {"S": SG, "Z": PZ, "H": HH}
# the semantic per-constructor hypotheses of kvrbrec at the reached valuation
PJSEM = [NMP] + leaves(HSM) + [HBRp, UK, SPJ, SRXa]
assert all(l in PJL for l in PJSEM)
PJS_L = [tinst(PJm(l), SZH) for l in PJSEM]
# stated for every parameters' valuation z reached through the parameter binders
XPz = XTl(As, Pp, R0, SG, "U")
PJZb = lambda l, z: "A. m e. %s %s" % (Mm, tinst(l, {"S": SG, "Z": z, "J": "m"}))
PJZ_L = ["A. z e. %s %s" % (XPz, PJZb(l, "z")) for l in PJSEM]
assert all(PJZb(l, PZ) == pl for l, pl in zip(PJSEM, PJS_L))
PJS = ((tuple(PJZ_L[0:3]), tuple(PJZ_L[3:6]), tuple(PJZ_L[6:9])), tuple(PJZ_L[9:11]))
CYf = lambda z: CY("D", SG, "T", z)
HLEb = "( ( %s /\\ -. %s = (/) ) -> A. z e. %s A. a e. %s A. b e. %s a = b )" % (PR, LG, XTl(As, NN, R0, SG, "T"), CYf("z"), CYf("z"))
SEMb = ((GC, G3R, CLA), (UIV, UTD3, ("Y e. ~P _om", AGR, NMA)), (("-. %s e. Y" % Is, UNIF, HLEb), PJS))
KVRBPT_H = (VRDb_H, SEMb)
KVRC_H = tinst(KVR_H, SZH)
SGj = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` s ) )" % USp


def ctx_facts(p, c):
    """labels of the decomposition of z' (kvgd1 - kvgd3) in a context containing KVRBPT_H"""
    g = c.get
    f = {}
    d1 = kasm.apply(p, c, "kvgd1", VRDb_H, D1Cb, {})
    f["d1"] = d1
    d2 = kasm.apply(p, c, "kvgd2", VRDb_H, D2Cb, {})
    f["zK"] = c.st("simpld", [d2], "%s e. %s" % (ZZ, XTl(KBA, Qq, k16d.GGp, "s", "U")))
    f["zA"] = c.st("simprd", [d2], "%s e. %s" % (ZZ, XTl(As, NN, R0, SG, "U")))
    d3 = kasm.apply(p, c, "kvgd3", VRDb_H, D3Cb, {})
    MOC = TB(NSg["MOC"])
    f["moc"] = c.st("simpld", [d3], MOC)
    f["allj"] = c.st("simprd", [d3], "A. j e. %s %s" % (Mm, JCb("j")))
    D1Ca = TB(NSg["D1Ca"])
    D1Cbb = TB(NSg["D1Cb"])
    a = c.st("simpld", [d1], D1Ca)
    b = c.st("simprd", [d1], D1Cbb)
    f["x1L"] = c.st("simp1d", [a], "%s e. %s" % (X1, XTl(k16d.LA, Qq, HH, "s", "U")))
    f["hD"] = c.st("simp1d", [b], "%s e. %s" % (HH, D2))
    f["gD"] = c.st("simp2d", [b], "%s e. %s" % (k16d.GGp, D2))
    sS, sP, sQ, sM, sU = g("s e. %s" % D1), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("U e. %s" % D3)
    f["sS"], f["sP"], f["sQ"], f["sM"], f["sU"] = sS, sP, sQ, sM, sU
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, UL))], "%s e. %s" % (USp, UL))
    sgj = c.st("syl2anc", [sS, us, p.st("kusucl", [], "( ( s e. %s /\\ %s e. %s ) -> %s e. %s )" % (D1, USp, UL, SGj, D1))], "%s e. %s" % (SGj, D1))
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
    f["pwD"] = pwD
    f["pzD"] = c.st("eqeltrd", [c.st("eqcomd", [c.st("a1i", [pzq], "%s = %s" % (PZw, PZ))], "%s = %s" % (PZ, PZw)), pwD], "%s e. %s" % (PZ, D2))
    return f


def g3_from_gc(p, c, gc):
    """( c.H -> G3 ) from GC"""

    def pg3(c2):
        ch = [c.H, c2.H]
        aM = c2.get("c e. %s" % Mm)
        gca = rsp_at(p, c2, "j'", "c", Mm, GCo, up(p, gc, GC, ch), aM)
        g1 = c2.st("simpld", [gca], "( %s e. KEx /\\ %s e. _om )" % (Cs("c"), Fs("c")))
        cK, fo_ = c2.st("simpld", [g1], "%s e. KEx" % Cs("c")), c2.st("simprd", [g1], "%s e. _om" % Fs("c"))
        NA = "( %s +o %s )" % (Pp, Fs("c"))
        kpc = c2.st("simp2d", [c2.st("simprd", [gca], "( %s e. _om /\\ %s /\\ %s )" % (Ks("c"), KPS(Cs("c"), NA), k16d.SPA_(Bs("c"), Qq)))], KPS(Cs("c"), NA))
        sP2 = c2.get("%s e. _om" % Pp)
        kpcP = kps_le_n(p, c2, Cs("c"), Pp, NA, None, None, c2.st("syl2anc", [sP2, fo_, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs("c"), Pp, NA))], "%s C_ %s" % (Pp, NA)), kpc)
        bK = c2.st("syl3anc", [cK, sP2, kpcP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs("c"), Pp, KPS(Cs("c"), Pp), BD(Cs("c"), Pp)))], "%s e. KEx" % BD(Cs("c"), Pp))
        kb = c2.st("syl2anc", [c2.st("jca", [cK, kpc], "( %s e. KEx /\\ %s )" % (Cs("c"), KPS(Cs("c"), NA))), c2.st("jca", [sP2, fo_], "( %s e. _om /\\ %s e. _om )" % (Pp, Fs("c"))),
                               p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (Cs("c"), KPS(Cs("c"), NA), Pp, Fs("c"), KPS(BD(Cs("c"), Pp), Fs("c"))))], KPS(BD(Cs("c"), Pp), Fs("c")))
        return c2.st("3jca", [fo_, bK, kb], "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs("c"), BD(Cs("c"), Pp), KPS(BD(Cs("c"), Pp), Fs("c"))))
    g3 = ral_intro(p, c, "o", "c", Mm, lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs(o), BD(Cs(o), Pp), KPS(BD(Cs(o), Pp), Fs(o))), pg3)
    assert G3 == "A. o e. %s ( %s e. _om /\\ %s e. KEx /\\ %s )" % (Mm, Fs("o"), BD(Cs("o"), Pp), KPS(BD(Cs("o"), Pp), Fs("o")))
    return g3


def gen_kvrbctx():
    p = P("kvrbctx", "The context of ` kvrbrec ` at a valuation reached through the binders of the recursor type with induction hypotheses.")
    c = Ctx(p, KVRBPT_H)
    g = c.get
    f = ctx_facts(p, c)
    sS, sP, sQ, sM, sU = f["sS"], f["sP"], f["sQ"], f["sM"], f["sU"]
    sD, gc = g("D e. _V"), g(GC)
    facts = {"%s e. %s" % (SG, D1): f["sgd"], "%s e. %s" % (PZ, D2): f["pzD"], "%s e. %s" % (HH, D2): f["hD"],
             "%s = %s" % (SGj, SG): c.st("a1i", [f["ej"]], "%s = %s" % (SGj, SG))}
    assert tinst(k28n.SGEQ, SZH) == "%s = %s" % (SGj, SG)
    g3 = g3_from_gc(p, c, gc)
    facts[G3] = g3
    # HZH : the recursor's values after the motive are the parameters
    cn = Ctx(p, (c.t, "l e. _om"))
    chn = [c.H, cn.H]
    nl = cn.get("l e. _om")
    Ln = lambda lab, st: up(p, lab, st, chn)
    A = Arith(p, cn, {Mm: Ln(sM, "%s e. _om" % Mm), Qq: Ln(sQ, "%s e. _om" % Qq), "l": nl})
    sml = A.mem("( suc %s +o l )" % Mm)
    q1 = fvmpt_at(p, cn, "t'", HH, lambda x: "( %s ` ( %s +o %s ) )" % (X1, Qq, x), "( suc %s +o l )" % Mm, sml, p.st("fvex", [], "( %s ` ( %s +o ( suc %s +o l ) ) ) e. _V" % (X1, Qq, Mm)))
    ql = A.mem("( %s +o l )" % Qq)
    q2 = fvmpt_at(p, cn, "w0", PZ, lambda x: "( %s ` ( %s +o %s ) )" % (ZZ, Qq, x), "l", nl, p.st("fvex", [], "( %s ` ( %s +o l ) ) e. _V" % (ZZ, Qq)))
    IFq = lambda x: "( %s ` if ( %s e. %s , %s , ( suc %s +o %s ) ) )" % (X1, x, Qq, x, Mm, x)
    q3 = fvmpt_at(p, cn, "q'", ZZ, IFq, "( %s +o l )" % Qq, ql, p.st("fvex", [], "%s e. _V" % IFq("( %s +o l )" % Qq)))
    nq = cn.st("mpbid", [A.le(Qq, "( %s +o l )" % Qq),
                         cn.st("syl2anc", [cn.st("syl", [Ln(sQ, "%s e. _om" % Qq), p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Qq, Qq))], "%s e. On" % Qq), cn.st("syl", [ql, p.st("nnon", [], "( ( %s +o l ) e. _om -> ( %s +o l ) e. On )" % (Qq, Qq))], "( %s +o l ) e. On" % Qq),
                                           p.st("ontri1", [], "( ( %s e. On /\\ ( %s +o l ) e. On ) -> ( %s C_ ( %s +o l ) <-> -. ( %s +o l ) e. %s ) )" % (Qq, Qq, Qq, Qq, Qq, Qq))], "( %s C_ ( %s +o l ) <-> -. ( %s +o l ) e. %s )" % (Qq, Qq, Qq, Qq))],
               "-. ( %s +o l ) e. %s" % (Qq, Qq))
    q4 = cn.st("fveq2d", [cn.st("iffalsed", [nq], "if ( ( %s +o l ) e. %s , ( %s +o l ) , ( suc %s +o ( %s +o l ) ) ) = ( suc %s +o ( %s +o l ) )" % (Qq, Qq, Qq, Mm, Qq, Mm, Qq))], "%s = ( %s ` ( suc %s +o ( %s +o l ) ) )" % (IFq("( %s +o l )" % Qq), X1, Mm, Qq))
    ar = cn.st("fveq2d", [A.eq("( %s +o ( suc %s +o l ) )" % (Qq, Mm), "( suc %s +o ( %s +o l ) )" % (Mm, Qq))], "( %s ` ( %s +o ( suc %s +o l ) ) ) = ( %s ` ( suc %s +o ( %s +o l ) ) )" % (X1, Qq, Mm, X1, Mm, Qq))
    lhs = cn.st("eqtrd", [q1, ar], "( %s ` ( suc %s +o l ) ) = ( %s ` ( suc %s +o ( %s +o l ) ) )" % (HH, Mm, X1, Mm, Qq))
    rhs = cn.st("eqtrd", [cn.st("eqtrd", [q2, q3], "( %s ` l ) = %s" % (PZ, IFq("( %s +o l )" % Qq))), q4], "( %s ` l ) = ( %s ` ( suc %s +o ( %s +o l ) ) )" % (PZ, X1, Mm, Qq))
    hz = cn.st("eqtr4d", [lhs, rhs], "( %s ` ( suc %s +o l ) ) = ( %s ` l )" % (HH, Mm, PZ))
    HZHb = tinst(k28n.HZH, SZH)
    hzh = ral_intro(p, c, "n", "l", "_om", lambda n: "( %s ` ( suc %s +o %s ) ) = ( %s ` %s )" % (HH, Mm, n, PZ, n), lambda c2: hz)
    assert HZHb == "A. n e. _om ( %s ` ( suc %s +o n ) ) = ( %s ` n )" % (HH, Mm, PZ)
    facts[HZHb] = hzh
    # the structural per-constructor hypotheses
    def per_m(body, prove):
        return ral_intro(p, c, "m", "c", Mm, lambda m: tinst(body, dict(SZH, J=m)), prove)

    def gcc(c2):
        ch = [c.H, c2.H]
        return rsp_at(p, c2, "j'", "c", Mm, GCo, up(p, gc, GC, ch), c2.get("c e. %s" % Mm))
    CJK = "%s e. KEx" % Cs("J")
    facts[tinst(PJm(CJK), SZH)] = per_m(CJK, lambda c2: c2.st("simpld", [c2.st("simpld", [gcc(c2)], "( %s e. KEx /\\ %s e. _om )" % (Cs("c"), Fs("c")))], "%s e. KEx" % Cs("c")))
    KPC = KPS(Cs("J"), "( %s +o %s )" % (Pp, Fs("J")))
    assert KPC in PJL and CJK in PJL
    facts[tinst(PJm(KPC), SZH)] = per_m(KPC, lambda c2: c2.st("simp2d", [c2.st("simprd", [gcc(c2)], "( %s e. _om /\\ %s /\\ %s )" % (Ks("c"), KPS(Cs("c"), "( %s +o %s )" % (Pp, Fs("c"))), k16d.SPA_(Bs("c"), Qq)))], KPS(Cs("c"), "( %s +o %s )" % (Pp, Fs("c")))))
    KSO = "%s e. _om" % Ks("J")
    assert KSO in PJL
    facts[tinst(PJm(KSO), SZH)] = per_m(KSO, lambda c2: c2.st("simp1d", [c2.st("simprd", [gcc(c2)], "( %s e. _om /\\ %s /\\ %s )" % (Ks("c"), KPS(Cs("c"), "( %s +o %s )" % (Pp, Fs("c"))), k16d.SPA_(Bs("c"), Qq)))], "%s e. _om" % Ks("c")))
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
        gca = gcc(c2)
        cK = c2.st("simpld", [c2.st("simpld", [gca], "( %s e. KEx /\\ %s e. _om )" % (Cs("c"), Fs("c")))], "%s e. KEx" % Cs("c"))
        fo_ = c2.st("simprd", [c2.st("simpld", [gca], "( %s e. KEx /\\ %s e. _om )" % (Cs("c"), Fs("c")))], "%s e. _om" % Fs("c"))
        NA = "( %s +o %s )" % (Pp, Fs("c"))
        kpc = c2.st("simp2d", [c2.st("simprd", [gca], "( %s e. _om /\\ %s /\\ %s )" % (Ks("c"), KPS(Cs("c"), NA), k16d.SPA_(Bs("c"), Qq)))], KPS(Cs("c"), NA))
        sP2 = L(sP, "%s e. _om" % Pp)
        kpcP = kps_le_n(p, c2, Cs("c"), Pp, NA, None, None, c2.st("syl2anc", [sP2, fo_, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs("c"), Pp, NA))], "%s C_ %s" % (Pp, NA)), kpc)
        kpAP = kps_le_n(p, c2, As, Pp, NN, None, None, c2.st("syl2anc", [sP2, L(sQ, "%s e. _om" % Qq), p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN)), L(kpA, KPS(As, NN)))
        unm = rsp_at(p, c2, "j", "c", Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), L(unif, UNIF), cM)
        xq = kxtdm_inst(p, c2, Cs("c"), cK, As, L(sA, "%s e. KEx" % As), Pp, sP2, kpcP, kpAP, unm, R0, L(f["r0"], "%s e. %s" % (R0, D2)), s=SG, sl=L(f["sgd"], "%s e. %s" % (SG, D1)), t="U", tl=L(sU, "U e. %s" % D3))
        pw = c2.st("eleqtrrd", [L(pzA, "%s e. %s" % (PZw, XTl(As, Pp, R0, SG, "U"))), xq], "%s e. %s" % (PZw, XTl(Cs("c"), Pp, R0, SG, "U")))
        return c2.st("eqeltrrd", [c2.st("a1i", [f["pzq"]], "%s = %s" % (PZw, PZ)), pw], "%s e. %s" % (PZ, XTl(Cs("c"), Pp, R0, SG, "U")))
    assert XTl(Cs("c"), Pp, R0, SG, "U") == KXT(Cs("c"), Pp, SG, R0, "U")
    facts[tinst(PJm("Z e. %s" % KXT(Cs("J"), Pp, "S", R0, "U")), SZH)] = per_m("Z e. %s" % KXT(Cs("J"), Pp, "S", R0, "U"), ppz)
    # the minor premises in their types (kvgd3)
    MJl = "%s e. %s" % (MINh("J"), KI(MNR("J"), "<. s , <. %s , U >. >." % YJh("J")))
    assert MJl in PJL

    def pmj(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        cM = c2.get("c e. %s" % Mm)
        jc = rsp_at(p, c2, "j", "c", Mm, JCb, L(f["allj"], "A. j e. %s %s" % (Mm, JCb("j"))), cM)
        MI = k16d.MINa("c")
        M1 = "%s e. %s" % (MI, KIl("( %s ` c )" % MNRF, YJw("c"), "s", "U"))
        m1 = c2.st("simpld", [jc], M1)
        cO = elnn_l(p, c2, "c", cM, Mm, L(sM, "%s e. _om" % Mm))
        fv = fvmpt_at(p, c2, "a'", MNRF, MNR, "c", cO, p.st("fvex", [], "%s e. _V" % MNR("c")))
        m2, M2 = rw(p, c2, m1, M1, fv, "( %s ` c )" % MNRF, MNR("c"))
        YH = tinst(YJh("c"), SZH)
        yq = c2.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = y0 -> ( %s ` ( suc %s +o w ) ) = ( %s ` ( suc %s +o y0 ) ) )" % (HH, k16d.OJ("c"), HH, k16d.OJ("c")))], "%s = %s" % (YJw("c"), YH))], "%s = %s" % (YJw("c"), YH))
        m3, M3 = rw(p, c2, m2, M2, yq, YJw("c"), YH)
        assert M3 == tinst(MJl, dict(SZH, J="c")), (M3[:300], tinst(MJl, dict(SZH, J="c"))[:300])
        return m3
    facts[tinst(PJm(MJl), SZH)] = per_m(MJl, pmj)
    miss = kasm.missing(c, KVRC_H, facts)
    assert not miss, [m_[:160] for m_ in miss]
    kasm.build(p, c, KVRC_H, facts)
    p.done()


TREESz, FSTz, MRELz, COHz, MOTVz = VZ["TREES"], VZ["FST"], VZ["MREL"], VZ["COH"], VZ["MOTV"]
assert TREESz == tinst(k28n.TREES, SZH) and MRELz == tinst(k28n.MREL, SZH)
RECz = lambda w: "( %s LWr <. %s , %s >. )" % (TREESz, FSTz, w)
assert tinst(KVR_C, dict(SZH, W="n")) == "%s e. ( %s \" { n } )" % (RECz("n"), MRELz)
IMG = lambda v: "( %s \" { %s } )" % (AW(MO, Qq, ZZ), v)
TGT = lambda w: "%s e. %s" % (RECz(w), IMG("if ( %s , (/) , %s )" % (PR, w)))
CYZ = CYf(ZZ)
COw = CO("D", SG, "T", PZw)
RXw = lambda w: RX("D", SG, "T", PZw, ROOT(w))
RXz = lambda w: RX("D", SG, "T", PZ, ROOT(w))
IZ = "( i e. %s |-> ( %s ` i ) )" % (Qq, ZZ)
assert CYZ == "{ t e. %s | %s = %s }" % (COw, RXw("t"), IZ)
LRXz = lambda w: "( l' e. _om |-> ( %s ` l' ) )" % RXz(w)
AWX = lambda w: "( KAw ` <. %s , <. %s , %s >. >. )" % (MO, Qq, LRXz(w))
assert MOTVz("n") == "( %s \" { if ( %s , (/) , n ) } )" % (AWX("n"), PR)
IFBz = lambda w: "if ( %s e. %s , %s , LW )" % (w, COHz, MOTVz(w))
assert MRELz == "LamL w' e. %s %s" % (TREESz, IFBz("w'"))
KVRCs = tstr(KVRC_H)


def gen_kvrbcy():
    p = P("kvrbcy", "At a valuation reached through the binders of the recursor type with induction hypotheses, the recursion's value at "
          "every coherent tree with the major premise's indices lies in the motive at those indices.")
    c = Ctx(p, KVRBPT_H)
    g = c.get
    f = ctx_facts(p, c)
    sS, sP, sQ, sM, sU = f["sS"], f["sP"], f["sQ"], f["sM"], f["sU"]
    sT, sD = g("T e. %s" % D3), g("D e. _V")
    kc = kasm.apply(p, c, "kvrbctx", KVRBPT_H, KVRCs, {})
    pzq = c.st("a1i", [f["pzq"]], "%s = %s" % (PZw, PZ))
    coss = c.st("syl2anc", [c.st("3jca", [f["sgd"], sT, sD], "( %s e. %s /\\ T e. %s /\\ D e. _V )" % (SG, D1, D3)), f["pzD"],
                            p.st("kcoss", [], "( ( ( %s e. %s /\\ T e. %s /\\ D e. _V ) /\\ %s e. %s ) -> %s C_ %s )" % (SG, D1, D3, PZ, D2, COHz, TREESz))], "%s C_ %s" % (COHz, TREESz))
    moV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % MO)], "%s e. _V" % MO)

    def pn(cn):
        ch = [c.H, cn.H]
        L = lambda lab, st: up(p, lab, st, ch)
        nC = cn.get("n e. %s" % CYZ)
        el = cn.st("sylib", [nC, p.st("elrab", [p.st("!cong", [], "( t = n -> ( %s = %s <-> %s = %s ) )" % (RXw("t"), IZ, RXw("n"), IZ))],
                                          "( n e. %s <-> ( n e. %s /\\ %s = %s ) )" % (CYZ, COw, RXw("n"), IZ))], "( n e. %s /\\ %s = %s )" % (COw, RXw("n"), IZ))
        nCw, rxw = cn.st("simpld", [el], "n e. %s" % COw), cn.st("simprd", [el], "%s = %s" % (RXw("n"), IZ))
        nCO, _ = rw(p, cn, nCw, "n e. %s" % COw, L(pzq, "%s = %s" % (PZw, PZ)), PZw, PZ)
        rx, _ = rw(p, cn, rxw, "%s = %s" % (RXw("n"), IZ), L(pzq, "%s = %s" % (PZw, PZ)), PZw, PZ)
        nT = cn.st("sseldd", [L(coss, "%s C_ %s" % (COHz, TREESz)), nCO], "n e. %s" % TREESz)
        rec = cn.st("syl2anc", [L(kc, KVRCs), nT, p.st("kvrbrec", [], "( ( %s /\\ n e. %s ) -> %s e. ( %s \" { n } ) )" % (KVRCs, TREESz, RECz("n"), MRELz))], "%s e. ( %s \" { n } )" % (RECz("n"), MRELz))
        lb = cn.st("syl", [nT, p.st("lamlbeta", [p.st("!cong", [], "( w' = n -> %s = %s )" % (IFBz("w'"), IFBz("n")))], "( n e. %s -> ( %s \" { n } ) = %s )" % (TREESz, MRELz, IFBz("n")))],
                   "( %s \" { n } ) = %s" % (MRELz, IFBz("n")))
        it = cn.st("iftrued", [nCO], "%s = %s" % (IFBz("n"), MOTVz("n")))
        rm = cn.st("eleqtrd", [rec, cn.st("eqtrd", [lb, it], "( %s \" { n } ) = %s" % (MRELz, MOTVz("n")))], "%s e. %s" % (RECz("n"), MOTVz("n")))
        # the tree's root index values are the major premise's indices
        RXN = RXz("n")

        def lw_at(cl):
            chl = ch + [cl.H]
            Ll = lambda lab, st: up(p, lab, st, [cn.H, cl.H])
            e1 = cl.st("fveq1d", [Ll(rx, "%s = %s" % (RXN, IZ))], "( %s ` l ) = ( %s ` l )" % (RXN, IZ))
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
            gg = p.st("pm2.61dan", [g1, g2], "( %s -> ( %s ` l ) e. LW )" % (cl.H, IZ))
            return cl.st("eqeltrd", [e1, gg], "( %s ` l ) e. LW" % RXN)
        from k28k import fd2
        lrl = fd2(p, cn, "l", "( %s ` l )" % RXN, lw_at)
        cbl = p.st("cbvmptv", [p.st("!cong", [], "( l = l' -> ( %s ` l ) = ( %s ` l' ) )" % (RXN, RXN))], "( l e. _om |-> ( %s ` l ) ) = %s" % (RXN, LRXz("n")))
        lrD = cn.st("eqeltrrid", [cbl, lrl], "%s e. %s" % (LRXz("n"), D2))

        def ag(co):
            oQ = co.get("d e. %s" % Qq)
            Lo = lambda lab, st: up(p, lab, st, [cn.H, co.H])
            oO = elnn_l(p, co, "d", oQ, Qq, up(p, sQ, "%s e. _om" % Qq, ch + [co.H]))
            a1 = fvmpt_at(p, co, "l'", LRXz("n"), lambda x: "( %s ` %s )" % (RXN, x), "d", oO, p.st("fvex", [], "( %s ` d ) e. _V" % RXN))
            a2 = co.st("fveq1d", [Lo(rx, "%s = %s" % (RXN, IZ))], "( %s ` d ) = ( %s ` d )" % (RXN, IZ))
            a3 = co.st("syl", [oQ, p.st("fvmpt", [p.st("!cong", [], "( i = d -> ( %s ` i ) = ( %s ` d ) )" % (ZZ, ZZ)), p.st("eqid", [], "%s = %s" % (IZ, IZ)), p.st("fvex", [], "( %s ` d ) e. _V" % ZZ)],
                                        "( d e. %s -> ( %s ` d ) = ( %s ` d ) )" % (Qq, IZ, ZZ))], "( %s ` d ) = ( %s ` d )" % (IZ, ZZ))
            return co.st("eqtrd", [co.st("eqtrd", [a1, a2], "( %s ` d ) = ( %s ` d )" % (LRXz("n"), IZ)), a3], "( %s ` d ) = ( %s ` d )" % (LRXz("n"), ZZ))
        agl = ral_intro(p, cn, "o", "d", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (LRXz("n"), o, ZZ, o), ag)
        from k28l import kawext
        kx = kawext(p, cn, Qq, L(sQ, "%s e. _om" % Qq), ZZ, L(f["zD"], "%s e. %s" % (ZZ, D2)), MO, L(moV, "%s e. _V" % MO), LRXz("n"), lrD, agl)
        im = cn.st("imaeq1d", [kx], "%s = %s" % (MOTVz("n"), IMG("if ( %s , (/) , n )" % PR)))
        return cn.st("eleqtrd", [rm, im], TGT("n"))
    ral_intro(p, c, "n", "n", CYZ, TGT, pn)
    p.done()


from k24a import FIb
from k27f import RTG, HDG_t, KRTGSH_C
from k16b import MAJs, MAJ2s, kidx_out, IDXp, MTp, NR
from k16d import CUl, QM, conj_build_l
FIB = FIb("D", SG, "T")
FVz = lambda z: "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PR, CYf(z), CYf(z))
assert FIB == "( z e. %s |-> %s )" % (D2, FVz("z"))
IFIb = FVz(ZZ)
CUSb = CUl(As, NN, FIB, R0, SG, "T")
RTG2 = TB(RTG)
BBz, WITBz = VZ["BB"], VZ["WITB"]
VX = k28a.vrb_terms("D", "s", "T", "U")
FRBx, BBx = VX["FRB"], VX["BB"]
assert BBz == 'U_ t" e. %s %s' % (WITBz, RECz('t"'))
assert WITBz == "if ( %s , %s , { %s } )" % (PR, CYZ, X0)
assert FRBx == "( x' e. %s |-> if ( %s e. LW , %s , (/) ) )" % (D2, BBx, BBx)
KVRBPT_C = "( %s ` z' ) e. %s" % (FRBx, KIl(BD(RTG2, NR), "z'", "s", "U"))
# k16d's kvrpt_imx at the levels s, with the 4b type former
_src = open(k16d.__file__).read()
_IMX = re.sub(r"\bS\b", "s", _src[_src.index("def kvrpt_imx(p, ns, cz, Lz):"):_src.index("def gen_kvrpt():")])
_NS = dict(k16d.__dict__)
_NS.update(FIp=FIB, IFI=IFIb, IMG=IMG, MOC=TB(NSg["MOC"]), PRP=PR)
assert TB(NSg["MOC"]) == tinst(k16d.MOC, {"S": "s"}) and PR == tinst(k16d.PRP, {"S": "s"})
exec(compile(_IMX, "k16d-imx", "exec"), _NS)
kvrbpt_imx = _NS["kvrpt_imx"]


def gen_kvrbpt():
    p = P("kvrbpt", "The value of the body of the recursor with induction hypotheses at a valuation reached through its binders lies in "
          "the recursor type's body there.")
    c = Ctx(p, KVRBPT_H)
    g = c.get
    f = ctx_facts(p, c)
    sS, sP, sQ, sM, sU = f["sS"], f["sP"], f["sQ"], f["sM"], f["sU"]
    sT, sD, gc, uI = g("T e. %s" % D3), g("D e. _V"), g(GC), g(UIV)
    sA, kpA = g("%s e. KEx" % As), g(KPS(As, NN))
    zD, zA, zK, sgd, r0, nn = f["zD"], f["zA"], f["zK"], f["sgd"], f["r0"], f["nn"]
    # the declaration's shape (kidx) and the recursor type's (krtgsh)
    O1, O2, O3, O4, O5 = kidx_out()
    KO = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5)
    H0 = tstr(HD_t[0])
    ki = c.st("syl", [g(H0), p.st("kidx", [], "( %s -> %s )" % (H0, KO))], KO)
    o2, o5 = c.st("simp2d", [c.st("simpld", [ki], "( %s /\\ %s /\\ %s )" % (O1, O2, O3))], O2), c.st("simprd", [c.st("simprd", [ki], "( %s /\\ %s )" % (O4, O5))], O5)
    ff = dict(kbaK=c.st("simp1d", [o2], "%s e. KEx" % KBA), kpKBA=c.st("simp2d", [o2], KPS(KBA, Qq)), pi2K=c.st("simp3d", [o5], "<. 5o , <. %s , %s >. >. e. KEx" % (MAJ2s, k16d.SVL)))
    kr = kasm.apply(p, c, "krtgsh", TB(HDG_t), TB(KRTGSH_C), {})
    R1 = "( %s e. KEx /\\ %s )" % (RTG2, KPS(RTG2, NR))
    r1 = c.st("simp1d", [kr], R1)
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RTG2), c.st("simprd", [r1], KPS(RTG2, NR))
    d1 = dict(gD=f["gD"])
    d4 = kasm.apply(p, c, "kvgd4", VRDb_H, D4Cb, {})
    x0m = c.st("simpld", [d4], "%s e. ( %s i^i LW )" % (X0, KIl(MAJs, X1, "s", "U")))
    bveq = c.st("simprd", [d4], "%s = %s" % (KIl(BD(RTG2, NR), "z'", "s", "U"), IMG(X0)))
    # the major premise in the type former's value
    gac = g3_from_gc(p, c, gc)
    KFH = (("%s e. %s" % (SG, D1), "T e. %s" % D3, "D e. _V"), (("%s e. KEx" % As, "%s e. _om" % Pp, "%s e. _om" % Qq), KPS(As, NN)), ((G3, G3R), "%s e. _om" % Mm))
    fiD = kasm.apply(p, c, "kfibfd", KFH, "%s e. %s" % (FIB, FD), {"%s e. %s" % (SG, D1): sgd, G3: gac})
    from k24a import VIB
    vi1 = c.st("fveq1d", [uI], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (Is, SG, VIB("D", "T"), SG))
    vi2 = c.st("syl3anc", [sgd, sD, c.st("elexd", [sT], "T e. _V"), p.st("kvibs", [], "( ( %s e. %s /\\ D e. _V /\\ T e. _V ) -> ( %s ` %s ) = %s )" % (SG, D1, VIB("D", "T"), SG, CUSb))], "( %s ` %s ) = %s" % (VIB("D", "T"), SG, CUSb))
    VALm = c.st("eqtrd", [vi1, vi2], "( ( U ` %s ) ` %s ) = %s" % (Is, SG, CUSb))
    NMH = "( ( ( %s e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) )" % (SG, D1, R0, D2, D3, D3, As, NN, KPS(As, NN), AGR, NMA)
    nmh = c.st("jca", [c.st("jca", [c.st("jca", [sgd, r0], "( %s e. %s /\\ %s e. %s )" % (SG, D1, R0, D2)), c.st("jca", [sT, sU], "( T e. %s /\\ U e. %s )" % (D3, D3))], "( ( %s e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (SG, D1, R0, D2, D3, D3)),
                       c.st("jca", [c.st("3jca", [sA, nn, kpA], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, NN, KPS(As, NN))), c.st("3jca", [g("Y e. ~P _om"), g(AGR), g(NMA)], "( Y e. ~P _om /\\ %s /\\ %s )" % (AGR, NMA))],
                             "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) )" % (As, NN, KPS(As, NN), AGR, NMA))], NMH)
    xnm = c.st("syl", [nmh, p.st("kxtnm", [], "( %s -> %s = %s )" % (NMH, XTl(As, NN, R0, SG, "T"), XTl(As, NN, R0, SG, "U")))], "%s = %s" % (XTl(As, NN, R0, SG, "T"), XTl(As, NN, R0, SG, "U")))
    zT = c.st("eleqtrrd", [zA, xnm], "%s e. %s" % (ZZ, XTl(As, NN, R0, SG, "T")))
    x1D = c.st("simpld", [xtshr_g(p, c, k16d.LA, c.st("simp1d", [c.st("simp3d", [c.st("simpld", [ki], "( %s /\\ %s /\\ %s )" % (O1, O2, O3))], O3)], "%s e. KEx" % k16d.LA), Qq, sQ,
                                  c.st("simp2d", [c.st("simp3d", [c.st("simpld", [ki], "( %s /\\ %s /\\ %s )" % (O1, O2, O3))], O3)], KPS(k16d.LA, Qq)), HH, f["hD"], X1, f["x1L"], "s", sS, "U", sU)], "%s e. %s" % (X1, D2))
    qmo = c.st("syl", [nnacl_l(p, c, Qq, sQ, Mm, sM), p.st("peano2", [], "( ( %s +o %s ) e. _om -> %s e. _om )" % (Qq, Mm, QM))], "%s e. _om" % QM)
    IFq = lambda x: "( %s ` if ( %s e. %s , %s , ( suc %s +o %s ) ) )" % (X1, x, Qq, x, Mm, x)

    def pq(c2):
        bQ = c2.get("c e. %s" % Qq)
        bo = elnn_l(p, c2, "c", bQ, Qq, c2.get("%s e. _om" % Qq))
        q1 = fvmpt_at(p, c2, "q'", ZZ, IFq, "c", bo, p.st("fvex", [], "%s e. _V" % IFq("c")))
        q2 = c2.st("fveq2d", [c2.st("iftrued", [bQ], "if ( c e. %s , c , ( suc %s +o c ) ) = c" % (Qq, Mm))], "%s = ( %s ` c )" % (IFq("c"), X1))
        return c2.st("eqcomd", [c2.st("eqtrd", [q1, q2], "( %s ` c ) = ( %s ` c )" % (ZZ, X1))], "( %s ` c ) = ( %s ` c )" % (X1, ZZ))
    aq = ral_intro(p, c, "o", "c", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (X1, o, ZZ, o), pq)

    def pp_(c2):
        ch = [c.H, c2.H]
        bP = c2.get("c e. %s" % Pp)
        bo = elnn_l(p, c2, "c", bP, Pp, c2.get("%s e. _om" % Pp))
        sQ2, sM2 = c2.get("%s e. _om" % Qq), c2.get("%s e. _om" % Mm)
        A = Arith(p, c2, {Qq: sQ2, Mm: sM2, "c": bo})
        qmb = A.mem("( %s +o c )" % QM)
        l1 = fvmpt_at(p, c2, "u'", X1, lambda x: "( z' ` ( 1o +o %s ) )" % x, "( %s +o c )" % QM, qmb, p.st("fvex", [], "( z' ` ( 1o +o ( %s +o c ) ) ) e. _V" % QM))
        qb = A.mem("( %s +o c )" % Qq)
        q1 = fvmpt_at(p, c2, "q'", ZZ, IFq, "( %s +o c )" % Qq, qb, p.st("fvex", [], "%s e. _V" % IFq("( %s +o c )" % Qq)))
        nq = c2.st("mpbid", [A.le(Qq, "( %s +o c )" % Qq),
                             c2.st("syl2anc", [c2.st("syl", [sQ2, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Qq, Qq))], "%s e. On" % Qq), c2.st("syl", [qb, p.st("nnon", [], "( ( %s +o c ) e. _om -> ( %s +o c ) e. On )" % (Qq, Qq))], "( %s +o c ) e. On" % Qq),
                                               p.st("ontri1", [], "( ( %s e. On /\\ ( %s +o c ) e. On ) -> ( %s C_ ( %s +o c ) <-> -. ( %s +o c ) e. %s ) )" % (Qq, Qq, Qq, Qq, Qq, Qq))], "( %s C_ ( %s +o c ) <-> -. ( %s +o c ) e. %s )" % (Qq, Qq, Qq, Qq))],
                   "-. ( %s +o c ) e. %s" % (Qq, Qq))
        q2 = c2.st("fveq2d", [c2.st("iffalsed", [nq], "if ( ( %s +o c ) e. %s , ( %s +o c ) , ( suc %s +o ( %s +o c ) ) ) = ( suc %s +o ( %s +o c ) )" % (Qq, Qq, Qq, Mm, Qq, Mm, Qq))], "%s = ( %s ` ( suc %s +o ( %s +o c ) ) )" % (IFq("( %s +o c )" % Qq), X1, Mm, Qq))
        smqb = A.mem("( suc %s +o ( %s +o c ) )" % (Mm, Qq))
        q3 = fvmpt_at(p, c2, "u'", X1, lambda x: "( z' ` ( 1o +o %s ) )" % x, "( suc %s +o ( %s +o c ) )" % (Mm, Qq), smqb, p.st("fvex", [], "( z' ` ( 1o +o ( suc %s +o ( %s +o c ) ) ) ) e. _V" % (Mm, Qq)))
        l2 = c2.st("fveq2d", [c2.st("oveq2d", [A.eq("( %s +o c )" % QM, "( suc %s +o ( %s +o c ) )" % (Mm, Qq))], "( 1o +o ( %s +o c ) ) = ( 1o +o ( suc %s +o ( %s +o c ) ) )" % (QM, Mm, Qq))],
                   "( z' ` ( 1o +o ( %s +o c ) ) ) = ( z' ` ( 1o +o ( suc %s +o ( %s +o c ) ) ) )" % (QM, Mm, Qq))
        e = c2.st("eqtrd", [l1, l2], "( %s ` ( %s +o c ) ) = ( z' ` ( 1o +o ( suc %s +o ( %s +o c ) ) ) )" % (X1, QM, Mm, Qq))
        rr = c2.st("eqtrd", [c2.st("eqtrd", [q1, q2], "( %s ` ( %s +o c ) ) = ( %s ` ( suc %s +o ( %s +o c ) ) )" % (ZZ, Qq, X1, Mm, Qq)), q3], "( %s ` ( %s +o c ) ) = ( z' ` ( 1o +o ( suc %s +o ( %s +o c ) ) ) )" % (ZZ, Qq, Mm, Qq))
        return c2.st("eqtr4d", [e, rr], "( %s ` ( %s +o c ) ) = ( %s ` ( %s +o c ) )" % (X1, QM, ZZ, Qq))
    ap = ral_intro(p, c, "o", "c", Pp, lambda o: "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (X1, QM, o, ZZ, Qq, o), pp_)

    def kvapp_at(R, Rl, K, Kl, a1l, a2l, OUTt):
        Ht = (("s e. %s" % D1, "U e. %s" % D3, "T e. %s" % D3),
              ("( ( U ` ( 1st ` ( 1st ` D ) ) ) ` %s ) = %s" % (SG, CUSb), ("%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. KEx" % As), (KPS(As, NN), "%s e. %s" % (FIB, FD), "%s e. %s" % (ZZ, XTl(As, NN, R0, SG, "T")))),
              (("%s e. %s" % (R, D2), "%s e. _om" % K), ("A. o e. %s ( %s ` o ) = ( %s ` o )" % (Qq, R, ZZ), "A. o e. %s ( %s ` ( %s +o o ) ) = ( %s ` ( %s +o o ) )" % (Pp, R, K, ZZ, Qq))))
        hl = conj_build_l(p, c, Ht, [sS, sU, sT, VALm, sP, sQ, sA, kpA, fiD, zT, Rl, Kl, a1l, a2l])
        return c.st("syl", [hl, p.st("kvapp", [], "( %s -> %s = ( %s ` %s ) )" % (tstr(Ht), KIl(OUTt, R, "s", "U"), FIB, ZZ))], "%s = ( %s ` %s )" % (KIl(OUTt, R, "s", "U"), FIB, ZZ))
    mjv = kvapp_at(X1, x1D, QM, qmo, aq, ap, MAJs)
    aqz = ral_intro(p, c, "o", "c", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (ZZ, o, ZZ, o), lambda c2: c2.st("a1i", [p.st("eqid", [], "( %s ` c ) = ( %s ` c )" % (ZZ, ZZ))], "( %s ` c ) = ( %s ` c )" % (ZZ, ZZ)))
    apz = ral_intro(p, c, "o", "c", Pp, lambda o: "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (ZZ, Qq, o, ZZ, Qq, o), lambda c2: c2.st("a1i", [p.st("eqid", [], "( %s ` ( %s +o c ) ) = ( %s ` ( %s +o c ) )" % (ZZ, Qq, ZZ, Qq))], "( %s ` ( %s +o c ) ) = ( %s ` ( %s +o c ) )" % (ZZ, Qq, ZZ, Qq)))
    mj2v = kvapp_at(ZZ, zD, Qq, sQ, aqz, apz, MAJ2s)
    fiz = fvmpt_at(p, c, "z", FIB, FVz, ZZ, zD,
                   p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % CYZ), p.st("rabex", [p.st("fvex", [], "%s e. _V" % COw)], "%s e. _V" % CYZ)], "%s e. _V" % IFIb), dom=D2)
    x0I = c.st("eleqtrd", [c.st("elin1d", [x0m], "%s e. %s" % (X0, KIl(MAJs, X1, "s", "U"))), c.st("eqtrd", [mjv, fiz], "%s = %s" % (KIl(MAJs, X1, "s", "U"), IFIb))], "%s e. %s" % (X0, IFIb))
    x0L = c.st("elin2d", [x0m], "%s e. LW" % X0)
    allw = kasm.apply(p, c, "kvrbcy", KVRBPT_H, "A. n e. %s %s" % (CYZ, TGT("n")), {})
    ns = dict(d1=d1, f=ff, fiz=fiz, mj2v=mj2v, moc=f["moc"], x0I=x0I, x0L=x0L, zD=zD, zK=zK)
    GOAL = "%s e. %s" % (BBz, IMG(X0))
    IMX = IMG(X0)
    # the type case
    cn = Ctx(p, (c.t, "-. %s" % PR))
    chn = [c.H, cn.H]
    Ln = lambda lab, st: up(p, lab, st, chn)
    npr = cn.get("-. %s" % PR)
    wn = cn.st("iffalsed", [npr], "%s = { %s }" % (WITBz, X0))
    x0F = cn.st("eleqtrd", [Ln(x0I, "%s e. %s" % (X0, IFIb)), cn.st("iffalsed", [npr], "%s = %s" % (IFIb, CYZ))], "%s e. %s" % (X0, CYZ))
    gn1 = cn.st("iuneq1d", [wn], '%s = U_ t" e. { %s } %s' % (BBz, X0, RECz('t"')))
    gn2 = cn.st("a1i", [p.st("iunxsn", [p.st("fvex", [], "%s e. _V" % X0), p.st("!cong", [], '( t" = %s -> %s = %s )' % (X0, RECz('t"'), RECz(X0)))], 'U_ t" e. { %s } %s = %s' % (X0, RECz('t"'), RECz(X0)))], 'U_ t" e. { %s } %s = %s' % (X0, RECz('t"'), RECz(X0)))
    tn = rsp_at(p, cn, "n", X0, CYZ, TGT, Ln(allw, "A. n e. %s %s" % (CYZ, TGT("n"))), x0F)
    tn2, _ = rw(p, cn, tn, TGT(X0), cn.st("iffalsed", [npr], "if ( %s , (/) , %s ) = %s" % (PR, X0, X0)), "if ( %s , (/) , %s )" % (PR, X0), X0)
    gN = cn.st("eqeltrd", [cn.st("eqtrd", [gn1, gn2], "%s = %s" % (BBz, RECz(X0))), tn2], GOAL)
    # the Prop case
    cp = Ctx(p, (c.t, PR))
    chp = [c.H, cp.H]
    Lp = lambda lab, st: up(p, lab, st, chp)
    pr = cp.get(PR)
    wp = cp.st("iftrued", [pr], "%s = %s" % (WITBz, CYZ))
    IF2 = "if ( %s = (/) , (/) , 1o )" % CYZ
    x0p = cp.st("eleqtrd", [Lp(x0I, "%s e. %s" % (X0, IFIb)), cp.st("iftrued", [pr], "%s = %s" % (IFIb, IF2))], "%s e. %s" % (X0, IF2))
    ce = Ctx(p, (cp.t, "%s = (/)" % CYZ))
    e0 = ce.st("eleqtrd", [up(p, x0p, "%s e. %s" % (X0, IF2), [cp.H, ce.H]), ce.st("iftrued", [ce.get("%s = (/)" % CYZ)], "%s = (/)" % IF2)], "%s e. (/)" % X0)
    ne = p.st("pm2.65da", [e0, ce.st("a1i", [p.st("noel", [], "-. %s e. (/)" % X0)], "-. %s e. (/)" % X0)], "( %s -> -. %s = (/) )" % (cp.H, CYZ))
    x01 = cp.st("eleqtrd", [x0p, cp.st("iffalsed", [ne], "%s = 1o" % IF2)], "%s e. 1o" % X0)
    x00 = cp.st("sylib", [x01, p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (X0, X0))], "%s = (/)" % X0)
    TX = lambda w: "%s e. %s" % (RECz(w), IMX)

    def px(c2):
        t1 = rsp_at(p, c2, "n", "l", CYZ, TGT, up(p, allw, "A. n e. %s %s" % (CYZ, TGT("n")), [c.H, cp.H, c2.H]), c2.get("l e. %s" % CYZ))
        q = c2.st("eqtr4d", [c2.st("iftrued", [up(p, pr, PR, [cp.H, c2.H])], "if ( %s , (/) , l ) = (/)" % PR), up(p, x00, "%s = (/)" % X0, [cp.H, c2.H])], "if ( %s , (/) , l ) = %s" % (PR, X0))
        return rw(p, c2, t1, TGT("l"), q, "if ( %s , (/) , l )" % PR, X0)[0]
    allx = ral_intro(p, cp, "n", "l", CYZ, TX, px)
    nz = cp.st("neqned", [ne], "%s =/= (/)" % CYZ)
    exa = cp.st("sylib", [nz, p.st("n0", [], "( %s =/= (/) <-> E. d d e. %s )" % (CYZ, CYZ))], "E. d d e. %s" % CYZ)
    # large elimination: a subsingleton
    cl = Ctx(p, (cp.t, "-. %s = (/)" % LG))
    chl = [c.H, cp.H, cl.H]
    hle = g(HLEb)
    ss0 = cl.st("mpd", [cl.st("jca", [up(p, pr, PR, [cp.H, cl.H]), cl.get("-. %s = (/)" % LG)], "( %s /\\ -. %s = (/) )" % (PR, LG)), up(p, hle, HLEb, chl)],
                "A. z e. %s A. a e. %s A. b e. %s a = b" % (XTl(As, NN, R0, SG, "T"), CYf("z"), CYf("z")))
    ss1 = rsp_at(p, cl, "z", ZZ, XTl(As, NN, R0, SG, "T"), lambda z: "A. a e. %s A. b e. %s a = b" % (CYf(z), CYf(z)), ss0, up(p, zT, "%s e. %s" % (ZZ, XTl(As, NN, R0, SG, "T")), chl))
    cla = Ctx(p, (cl.t, "d e. %s" % CYZ))
    aF = cla.get("d e. %s" % CYZ)

    def pca(c3):
        s1 = rsp_at(p, c3, "a", "c", CYZ, lambda a: "A. b e. %s %s = b" % (CYZ, a), up(p, ss1, "A. a e. %s A. b e. %s a = b" % (CYZ, CYZ), [cl.H, cla.H, c3.H]), c3.get("c e. %s" % CYZ))
        return rsp_at(p, c3, "b", "d", CYZ, lambda b: "c = %s" % b, s1, up(p, aF, "d e. %s" % CYZ, [cla.H, c3.H]))
    alla = ral_intro(p, cla, "c", "c", CYZ, lambda x: "%s = d" % x, pca)
    sn = cla.st("mpbird", [alla, cla.st("syl", [up(p, nz, "%s =/= (/)" % CYZ, [cp.H, cl.H, cla.H]), p.st("eqsn", [], "( %s =/= (/) -> ( %s = { d } <-> A. c e. %s c = d ) )" % (CYZ, CYZ, CYZ))], "( %s = { d } <-> A. c e. %s c = d )" % (CYZ, CYZ))], "%s = { d }" % CYZ)
    gl1 = cla.st("eqtrd", [cla.st("iuneq1d", [up(p, wp, "%s = %s" % (WITBz, CYZ), [cp.H, cl.H, cla.H])], '%s = U_ t" e. %s %s' % (BBz, CYZ, RECz('t"'))), cla.st("iuneq1d", [sn], 'U_ t" e. %s %s = U_ t" e. { d } %s' % (CYZ, RECz('t"'), RECz('t"')))],
                      '%s = U_ t" e. { d } %s' % (BBz, RECz('t"')))
    gl2 = cla.st("a1i", [p.st("iunxsn", [p.st("vex", [], "d e. _V"), p.st("!cong", [], '( t" = d -> %s = %s )' % (RECz('t"'), RECz("d")))], 'U_ t" e. { d } %s = %s' % (RECz('t"'), RECz("d")))], 'U_ t" e. { d } %s = %s' % (RECz('t"'), RECz("d")))
    ta = rsp_at(p, cla, "n", "d", CYZ, TX, up(p, allx, "A. n e. %s %s" % (CYZ, TX("n")), [cp.H, cl.H, cla.H]), aF)
    gla = cla.st("eqeltrd", [cla.st("eqtrd", [gl1, gl2], "%s = %s" % (BBz, RECz("d"))), ta], GOAL)
    gL = cl.st("mpd", [up(p, exa, "E. d d e. %s" % CYZ, [cp.H, cl.H]), p.st("exlimdv", [p.st("ex", [gla], "( %s -> ( d e. %s -> %s ) )" % (cl.H, CYZ, GOAL))], "( %s -> ( E. d d e. %s -> %s ) )" % (cl.H, CYZ, GOAL))], GOAL)
    # small elimination: the motive lands in Prop
    cz = Ctx(p, (cp.t, "%s = (/)" % LG))
    chz = [c.H, cp.H, cz.H]
    Lz = lambda lab, st: up(p, lab, st, chz)
    im = kvrbpt_imx(p, ns, cz, Lz)
    i1 = im["i1"]
    czw = Ctx(p, (cz.t, 't" e. %s' % CYZ))
    tw = rsp_at(p, czw, "n", 't"', CYZ, TX, up(p, allx, "A. n e. %s %s" % (CYZ, TX("n")), [cp.H, cz.H, czw.H]), czw.get('t" e. %s' % CYZ))
    tw0 = czw.st("sylib", [czw.st("sseldd", [up(p, i1, "%s C_ 1o" % IMX, [cz.H, czw.H]), tw], "%s e. 1o" % RECz('t"')), p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (RECz('t"'), RECz('t"')))], "%s = (/)" % RECz('t"'))
    gz1 = cz.st("eqtrd", [cz.st("eqtrd", [cz.st("iuneq1d", [up(p, wp, "%s = %s" % (WITBz, CYZ), [cp.H, cz.H])], '%s = U_ t" e. %s %s' % (BBz, CYZ, RECz('t"'))), p.st("iuneq2dv", [tw0], '( %s -> U_ t" e. %s %s = U_ t" e. %s (/) )' % (cz.H, CYZ, RECz('t"'), CYZ))],
                                  '%s = U_ t" e. %s (/)' % (BBz, CYZ)), cz.st("a1i", [p.st("iun0", [], 'U_ t" e. %s (/) = (/)' % CYZ)], 'U_ t" e. %s (/) = (/)' % CYZ)], "%s = (/)" % BBz)
    cza = Ctx(p, (cz.t, "d e. %s" % CYZ))
    ta2 = rsp_at(p, cza, "n", "d", CYZ, TX, up(p, allx, "A. n e. %s %s" % (CYZ, TX("n")), [cp.H, cz.H, cza.H]), cza.get("d e. %s" % CYZ))
    ta0 = cza.st("sylib", [cza.st("sseldd", [up(p, i1, "%s C_ 1o" % IMX, [cz.H, cza.H]), ta2], "%s e. 1o" % RECz("d")), p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (RECz("d"), RECz("d")))], "%s = (/)" % RECz("d"))
    e0a = cza.st("eqeltrrd", [ta0, ta2], "(/) e. %s" % IMX)
    e0z = cz.st("mpd", [up(p, exa, "E. d d e. %s" % CYZ, [cp.H, cz.H]), p.st("exlimdv", [p.st("ex", [e0a], "( %s -> ( d e. %s -> (/) e. %s ) )" % (cz.H, CYZ, IMX))], "( %s -> ( E. d d e. %s -> (/) e. %s ) )" % (cz.H, CYZ, IMX))], "(/) e. %s" % IMX)
    gZ = cz.st("eqeltrd", [gz1, e0z], GOAL)
    gP = p.st("pm2.61dan", [gZ, gL], "( %s -> %s )" % (cp.H, GOAL))
    gg = p.st("pm2.61dan", [gP, gN], "( %s -> %s )" % (c.H, GOAL))
    # the value
    mL = c.st("elin2d", [f["moc"]], "%s e. LW" % MO)
    awL = c.st("syl3anc", [sQ, zD, mL, p.st("kawlw", [], "( ( %s e. _om /\\ %s e. %s /\\ %s e. LW ) -> %s e. LW )" % (Qq, ZZ, D2, MO, AW(MO, Qq, ZZ)))], "%s e. LW" % AW(MO, Qq, ZZ))
    imL = c.st("syl", [awL, p.st("kuima", [], "( %s e. LW -> %s e. LW )" % (AW(MO, Qq, ZZ), IMX))], "%s e. LW" % IMX)
    ggL = c.st("syl2anc", [imL, gg, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (IMX, BBz, IMX, BBz))], "%s e. LW" % BBz)
    nrom = c.st("syl2anc", [sP, c.st("syl", [nnacl_l(p, c, Mm, sM, "suc %s" % Qq, c.st("syl", [sQ, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Qq, Qq))], "suc %s e. _om" % Qq)),
                                             p.st("peano2", [], "( ( %s +o suc %s ) e. _om -> suc ( %s +o suc %s ) e. _om )" % (Mm, Qq, Mm, Qq))], "suc ( %s +o suc %s ) e. _om" % (Mm, Qq)),
                            p.st("nnacl", [], "( ( %s e. _om /\\ suc ( %s +o suc %s ) e. _om ) -> %s e. _om )" % (Pp, Mm, Qq, NR))], "%s e. _om" % NR)
    xD = c.st("simpld", [xtshr_g(p, c, RTG2, rtK, NR, nrom, kpRT, R0, r0, "z'", g("z' e. %s" % XTl(RTG2, NR, R0, "s", "U")), "s", sS, "U", sU)], "z' e. %s" % D2)
    IFG = "if ( %s e. LW , %s , (/) )" % (BBz, BBz)
    IFGd = "if ( %s e. LW , %s , (/) )" % (BBx, BBx)
    ifL = c.st("ifcld", [ggL, c.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "%s e. LW" % IFG)
    fv1 = c.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (FRBx, FRBx)), p.st("!cong", [], "( x' = z' -> %s = %s )" % (IFGd, IFG)), xD, ifL], "( %s ` z' ) = %s" % (FRBx, IFG))
    fv2 = c.st("eqtrd", [fv1, c.st("iftrued", [ggL], "%s = %s" % (IFG, BBz))], "( %s ` z' ) = %s" % (FRBx, BBz))
    c.st("eleqtrrd", [c.st("eqeltrd", [fv2, gg], "( %s ` z' ) e. %s" % (FRBx, IMX)), bveq], KVRBPT_C)
    p.done()


from k27f import MKo
from k27e import KMNR_H, KMNR_C, RC1
from k27h import RESJ as RESJh
MKALL = "A. j' e. %s %s" % (Mm, MKo("j'"))
KVRBTYP_H = ((HD_t[0], (("s e. %s" % D1, "T e. %s" % D3), MKALL)), ("U e. %s" % D3, SEMb))
GGb = TB(HDG_t)[1][1]
assert GGb == "A. k e. %s ( %s ` k ) e. KEx" % (Mm, MNRF)
KRTR = "( KRtr ` D )"
VRBs = "( %s ` s )" % k28a.VRB("D", "T", "U")
KVRBTYP_C = "%s e. %s" % (VRBs, KIl(KRTR, R0, "s", "U"))


def gen_kvrbtyp():
    p = P("kvrbtyp", "The value of the recursor with induction hypotheses of an inductive declaration lies in the value of the recursor "
          "type, at constant values ` U ` that give the type former and the constructors their values, under semantic hypotheses "
          "on the declaration.")
    c = Ctx(p, KVRBTYP_H)
    g = c.get
    sS, sT, sU, sD = g("s e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V")
    sP, sQ, sM = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm)
    BODY0 = k28a.VRBbody("D", "T", "U")
    BODYs = CUl(KRTR, NR, FRBx, R0, "s", "U")
    assert BODY0 == "( s e. %s |-> %s )" % (D1, BODYs)
    vrv = c.st("syl3anc", [sD, c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sU], "U e. _V"),
                           p.st("kvrbval", [], "( ( D e. _V /\\ T e. _V /\\ U e. _V ) -> %s = %s )" % (k28a.VRB("D", "T", "U"), BODY0))], "%s = %s" % (k28a.VRB("D", "T", "U"), BODY0))
    v1 = c.st("fveq1d", [vrv], "%s = ( %s ` s )" % (VRBs, BODY0))
    v2 = c.st("sylancl", [sS, p.st("fvex", [], "%s e. _V" % BODYs), p.st("fvmpt2", [p.st("eqid", [], "%s = %s" % (BODY0, BODY0))], "( ( s e. %s /\\ %s e. _V ) -> ( %s ` s ) = %s )" % (D1, BODYs, BODY0, BODYs))],
              "( %s ` s ) = %s" % (BODY0, BODYs))
    vS = c.st("eqtrd", [v1, v2], "%s = %s" % (VRBs, BODYs))
    kr = c.st("syl", [sD, p.st("krtrg", [], "( D e. _V -> %s = %s )" % (KRTR, RTG2))], "%s = %s" % (KRTR, RTG2))
    vS2, _ = rw(p, c, vS, "%s = %s" % (VRBs, BODYs), kr, KRTR, RTG2)
    CUV = CUl(RTG2, NR, FRBx, R0, "s", "U")
    # FRB e. FD
    IFGd = "if ( %s e. LW , %s , (/) )" % (BBx, BBx)
    cx = Ctx(p, (c.t, "x' e. %s" % D2))
    cy = Ctx(p, (cx.t, "%s e. LW" % BBx))
    cn = Ctx(p, (cx.t, "-. %s e. LW" % BBx))
    ifl = p.st("ifclda", [cy.get("%s e. LW" % BBx), cn.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( %s -> %s e. LW )" % (cx.H, IFGd))
    frD = k16d.fd_of(p, c, FRBx, "x'", IFGd, ifl)
    # the minor premises are expressions (kmnr)
    gc, mka = g(GC), g(MKALL)

    def pgg(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        cM = c2.get("c e. %s" % Mm)
        cO = elnn_l(p, c2, "c", cM, Mm, L(sM, "%s e. _om" % Mm))
        gca = rsp_at(p, c2, "j'", "c", Mm, GCo, L(gc, GC), cM)
        mkc = rsp_at(p, c2, "j'", "c", Mm, MKo, L(mka, MKALL), cM)
        g1 = c2.st("simpld", [gca], "( %s e. KEx /\\ %s e. _om )" % (Cs("c"), Fs("c")))
        g2 = c2.st("simprd", [gca], "( %s e. _om /\\ %s /\\ %s )" % (Ks("c"), KPS(Cs("c"), "( %s +o %s )" % (Pp, Fs("c"))), k16d.SPA_(Bs("c"), Qq)))
        fx = {"c e. _om": cO, "%s e. KEx" % Cs("c"): c2.st("simpld", [g1], "%s e. KEx" % Cs("c")), "%s e. _om" % Fs("c"): c2.st("simprd", [g1], "%s e. _om" % Fs("c")),
              "%s e. _om" % Ks("c"): c2.st("simp1d", [g2], "%s e. _om" % Ks("c")), KPS(Cs("c"), "( %s +o %s )" % (Pp, Fs("c"))): c2.st("simp2d", [g2], KPS(Cs("c"), "( %s +o %s )" % (Pp, Fs("c")))),
              k16d.SPA_(Bs("c"), Qq): c2.st("simp3d", [g2], k16d.SPA_(Bs("c"), Qq)), MKo("c"): mkc}
        MH = tinst(KMNR_H, {"J": "c", "S": "s"})
        assert tinst(KMNR_H[1], {"J": "c"}) == MKo("c")
        km = kasm.apply(p, c2, "kmnr", MH, tinst(KMNR_C, {"J": "c", "S": "s"}), fx)
        MC2 = "( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx )" % (RESJh("c"), tinst(RC1, {"J": "c"}), MNR("c"))
        mk = c2.st("simp3d", [c2.st("simp2d", [km], MC2)], "%s e. KEx" % MNR("c"))
        fv = fvmpt_at(p, c2, "a'", MNRF, MNR, "c", cO, p.st("fvex", [], "%s e. _V" % MNR("c")))
        return c2.st("eqeltrd", [fv, mk], "( %s ` c ) e. KEx" % MNRF)
    gg = ral_intro(p, c, "k", "c", Mm, lambda k: "( %s ` %s ) e. KEx" % (MNRF, k), pgg)
    # every reached valuation
    XR = XTl(RTG2, NR, R0, "s", "U")

    def pz(c2):
        return kasm.apply(p, c2, "kvrbpt", KVRBPT_H, KVRBPT_C, {GGb: up(p, gg, GGb, [c.H, c2.H])})
    BQ = lambda q: "( %s ` %s ) e. %s" % (FRBx, q, KIl(BD(RTG2, NR), q, "s", "U"))
    allq = ral_intro(p, c, "q0", "z'", XR, BQ, pz)
    kr2 = kasm.apply(p, c, "krtgsh", TB(HDG_t), TB(KRTGSH_C), {GGb: gg})
    r1 = c.st("simp1d", [kr2], "( %s e. KEx /\\ %s )" % (RTG2, KPS(RTG2, NR)))
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RTG2), c.st("simprd", [r1], KPS(RTG2, NR))
    # kcutyp with its bound variables renamed: FRB binds e , r , k and q
    KPk = lambda e: tinst(KPS(e, NR), {"k": "k0"})
    KCb = lambda e, r: "( ( %s /\\ A. q0 e. %s ( %s ` q0 ) e. %s ) -> %s e. %s )" % (KPk(e), XTl(e, NR, r, "s", "U"), FRBx, KIl(BD(e, NR), "q0", "s", "U"), CUl(e, NR, FRBx, r, "s", "U"), KIl(e, r, "s", "U"))
    KCc = "( ( s e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FRBx, FD)
    nrom = c.st("syl2anc", [sP, c.st("syl", [nnacl_l(p, c, Mm, sM, "suc %s" % Qq, c.st("syl", [sQ, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Qq, Qq))], "suc %s e. _om" % Qq)),
                                            p.st("peano2", [], "( ( %s +o suc %s ) e. _om -> suc ( %s +o suc %s ) e. _om )" % (Mm, Qq, Mm, Qq))], "suc ( %s +o suc %s ) e. _om" % (Mm, Qq)),
                            p.st("nnacl", [], "( ( %s e. _om /\\ suc ( %s +o suc %s ) e. _om ) -> %s e. _om )" % (Pp, Mm, Qq, NR))], "%s e. _om" % NR)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    ALLK = "A. e0 e. KEx A. l0 e. %s %s" % (D2, KCb("e0", "l0"))
    k0 = c.st("sylc", [nrom, c.st("jca", [c.st("jca", [sS, sU], "( s e. %s /\\ U e. %s )" % (D1, D3)), frD], KCc), p.st("kcutyp", [], "( %s e. _om -> ( %s -> %s ) )" % (NR, KCc, ALLK))], ALLK)
    k1 = rsp_at(p, c, "e0", RTG2, "KEx", lambda e: "A. l0 e. %s %s" % (D2, KCb(e, "l0")), k0, rtK)
    kc = rsp_at(p, c, "l0", R0, D2, lambda r: KCb(RTG2, r), k1, r0)
    KB = lambda k: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (RTG2, k)
    assert KPS(RTG2, NR) == "A. k e. %s %s" % (NR, KB("k")) and KPk(RTG2) == "A. k0 e. %s %s" % (NR, KB("k0"))
    kpk = c.st("sylib", [kpRT, p.st("cbvralvw", [p.st("!cong", [], "( k = k0 -> ( %s <-> %s ) )" % (KB("k"), KB("k0")))], "( %s <-> %s )" % (KPS(RTG2, NR), KPk(RTG2)))], KPk(RTG2))
    ct = c.st("mpd", [c.st("jca", [kpk, allq], "( %s /\\ A. q0 e. %s ( %s ` q0 ) e. %s )" % (KPk(RTG2), XR, FRBx, KIl(BD(RTG2, NR), "q0", "s", "U"))), kc], "%s e. %s" % (CUV, KIl(RTG2, R0, "s", "U")))
    t1 = c.st("eqeltrd", [vS2, ct], "%s e. %s" % (VRBs, KIl(RTG2, R0, "s", "U")))
    rw(p, c, t1, "%s e. %s" % (VRBs, KIl(RTG2, R0, "s", "U")), c.st("eqcomd", [kr], "%s = %s" % (RTG2, KRTR)), RTG2, KRTR)
    p.done()


if __name__ == "__main__":
    gen_kvrbctx()
    gen_kvrbcy()
    gen_kvrbpt()
    gen_kvrbtyp()
    open("k28o.msrc", "w").write("\n".join(kh.L) + "\n")
