#!/usr/bin/env python3
"""Step 4c, M5 (k44, twenty-first part): rule ` J ` of a mutual block at a
valuation ` r' ` of its binders (k30w for a mutual block).  ` kmiovz ` :
with the recursor's valuation ` z' ` at the constructor's tree, the left
and right sides' bodies have the same value ( ` kmiovl ` , ` kmiorc ` ,
` kmiovr ` , with the children's values ` G ` introduced by ` isseti ` and
eliminated by ` exlimdv ` ), which lies in the rule type's body
( ` kmiovt ` ); ` kmiovg ` : the same with ` z' ` from ` kmiozz ` ;
` kmiov ` : at ` r' ` , with the constructor's valuation ` ZC ` and its
tree's children from ` kmiozc ` and ` kmiocb ` .  The per-former facts
` ALLE ` of ` kmiovr ` are a hypothesis throughout, at ` H := G1 ` in
` kmiov ` .  Writes k44u.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, trep, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import PARt
from k41h import Pp, Mm, NF, Cs
from k16c import XTl, KIl
import k16d
import k44f as k30f
import k44g as k30g
import k44i
import k44l as k30n
import k44m as k30o
import k44r as k30t
import k44s as k30u
import k44t as k30v
from k44r import SG, fJ, KIOG_L, KIOG_H, KIOMV_C, MV, Z0jZ, TGXZ, SHZg, rule_basics, OJ, TBO, Qq, NN, As, NFM
from k44t import KIOZ_L, KIOZ_H, ZXz, ZZq, Z00, XSz, GLM, LGLM, KIOVL_C, KIOGP_C, KIOVT_C, LBr, YBr, WG, pick, NR
from k44b import NJc
from k41g import MTF, MNRF
from karith import Arith

ALLE = k30u.ALLE
MZR = {"W": k30f.RV, "H": k30f.G1, "Z": k30f.ZC}
ALLEc = tinst(ALLE, MZR)


grp = k30o.grp
RTG2 = k30v.RTG2
SPM = "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
XRr = k44i.XRm
KIOV = "( %s = %s /\\ %s e. %s )" % (WG(LBr), WG(XRr), WG(LBr), WG(YBr))


def gen_kmiovz():
    p = P("kmiovz", "At a valuation ` W ` of the binders of rule ` J ` of a mutual block with the recursor's valuation ` z' ` at the constructor's tree: the left side's body takes the value of the right side's body, in the value of the type's body.")
    c = Ctx(p, (KIOZ_H, ALLE))
    SV = "g'"
    MG = {"G": SV}
    GLMs = tinst(GLM, MG)
    cg = Ctx(p, (c.t, GLMs))
    lv = kasm.apply(p, cg, "kmiovl", tinst(k30v.KIOL_H, MG), tinst(KIOVL_C, MG), {})
    gp = kasm.apply(p, cg, "kmiogp", tinst(k30v.KIOL_H, MG), tinst(KIOGP_C, MG), {})
    GPIs, GRECs = tinst(k30u.GPIf, MG), tinst(k30u.GRECf, MG)
    gpi = cg.st("simpld", [gp], GPIs)
    grc = cg.st("simprd", [gp], GRECs)
    rc = kasm.apply(p, cg, "kmiorc", tinst(k30u.KIOR_H, MG), tinst(k30u.KIORC_C, MG), {GPIs: gpi, GRECs: grc})
    rv = kasm.apply(p, cg, "kmiovr", tinst(k30u.KIOVR_H, MG), tinst(k30u.KIOVR_C, MG), {GPIs: gpi, GRECs: grc, tinst(k30u.KIORC_C, MG): rc})
    EQ = "%s = %s" % (WG(LBr), WG(XRr))
    eq = cg.st("eqtr4d", [lv, rv], EQ)
    im = p.st("ex", [eq], "( %s -> ( %s -> %s ) )" % (c.H, GLMs, EQ))
    ex = p.st("exlimdv", [im], "( %s -> ( E. %s %s -> %s ) )" % (c.H, SV, GLMs, EQ))
    BRXz = LGLM[len("LamL x e. "):LGLM.index(" ( ( ( KMlb")]
    BODY = LGLM[len("LamL x e. %s " % BRXz):]
    assert LGLM == "LamL x e. %s %s" % (BRXz, BODY)
    BRf = BRXz[2:BRXz.index(' " { ')]
    brV = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % BRf), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BRf, BRXz))], "%s e. _V" % BRXz)
    bV = p.st("rgenw", [p.st("ovex", [], "%s e. _V" % BODY)], "A. x e. %s %s e. _V" % (BRXz, BODY))
    lV = p.st("mp2an", [brV, bV, p.st("lamlex", [], "( ( %s e. _V /\\ A. x e. %s %s e. _V ) -> %s e. _V )" % (BRXz, BRXz, BODY, LGLM))], "%s e. _V" % LGLM)
    ise = p.st("isseti", [lV], "E. %s %s" % (SV, GLMs))
    e2 = c.st("mpd", [c.st("a1i", [ise], "E. %s %s" % (SV, GLMs)), ex], EQ)
    ty = kasm.apply(p, c, "kmiovt", KIOZ_H, KIOVT_C, {})
    c.st("jca", [e2, ty], KIOV)
    p.done()


def gen_kmiovg():
    p = P("kmiovg", "At a valuation ` W ` of the binders of rule ` J ` of a mutual block with the constructor's valuation ` Z ` and the children ` A ` of its tree: the left side's body takes the value of the right side's body, in the value of the type's body.")
    c = Ctx(p, (KIOG_H, ALLE))
    g = c.get
    mv = kasm.apply(p, c, "kmiomv", KIOG_H, KIOMV_C, {})
    FIB = k30t.FIB
    mF = c.st("simp2d", [mv], "%s e. ( %s ` %s )" % (MV, FIB, Z0jZ))
    mL = c.st("simp3d", [mv], "%s e. LW" % MV)
    tgx = g(TGXZ)
    z0X = c.st("simpld", [tgx], "%s e. %s" % (Z0jZ, XTl(As, NN, R0, SG, "T")))
    PW = tinst(k30t.TT["PW"], k30t.SUBZ)
    pws = c.st("simprd", [tgx], "%s = %s" % (PW, SHZg))
    HP = "( w e. _om |-> ( H ` ( %s +o w ) ) )" % NFM
    assert PARt("H", NFM) == HP and PW == PARt(Z0jZ, Qq)
    php = c.st("eqtrd", [pws, g(k30t.SHG)], "%s = %s" % (PW, HP))
    MZ = {"V": "H", "H": MTF, "G": MNRF, "X": Z0jZ, "A": MV, "E": OJ}
    KZH = tinst(k30g.KIOZZ_H, MZ)
    KZC = tinst(k30g.KIOZZ_C, MZ)
    fz = {"%s e. %s" % (Z0jZ, XTl(As, NN, R0, SG, "T")): z0X, "%s = %s" % (PARt(Z0jZ, Qq), HP): php, "%s e. ( %s ` %s )" % (MV, TBO(k30g.FIB), Z0jZ): mF, "%s e. LW" % MV: mL}
    miss = kasm.missing(c, KZH, fz)
    assert not miss, [m_[:200] for m_ in miss]
    zz = kasm.apply(p, c, "kmiozz", KZH, KZC, fz)
    PSI = "( %s /\\ %s /\\ %s )" % (ZZq, Z00, XSz)
    XZ = XTl(RTG2, NR, R0, "s", "U")
    assert KZC == "E. z' e. %s %s" % (XZ, PSI), KZC[:300]
    cz = Ctx(p, ((c.t, ZXz), PSI))
    chz = [c.H, tstr((c.t, ZXz)), cz.H]
    psi = cz.get(PSI)
    fx = {ZZq: cz.st("simp1d", [psi], ZZq), Z00: cz.st("simp2d", [psi], Z00), XSz: cz.st("simp3d", [psi], XSz)}
    r = kasm.apply(p, cz, "kmiovz", (KIOZ_H, ALLE), KIOV, fx)
    rl = p.st("rexlimdva", [p.st("ex", [r], "( %s -> ( %s -> %s ) )" % (tstr((c.t, ZXz)), PSI, KIOV))], "( %s -> ( %s -> %s ) )" % (c.H, KZC, KIOV))
    c.st("mpd", [zz, rl], KIOV)
    p.done()


def gen_kmiov():
    p = P("kmiov", "At a valuation ` r' ` reached through the binders of rule ` J ` of a mutual block, of the recursor with induction hypotheses: the left side's body takes the value of the right side's body, in the value of the type's body.")
    c = Ctx(p, (k30t.KIOV_H, ALLEc))
    g = c.get
    f = rule_basics(p, c)
    sS, sU, sT, sD, jM, sP, sM, sQ, sgd = f["sS"], f["sU"], f["sT"], f["sD"], f["jM"], f["sP"], f["sM"], f["sQ"], f["sgd"]
    RV, G1, ZC, GP = k30f.RV, k30f.G1, k30f.ZC, k30f.GP
    kz = kasm.apply(p, c, "kmiozc", k30f.KIOZC_H, k30f.KIOZC_C, {})
    KZ1 = "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (RV, D2, G1, XTl(RTG2, SPM, R0, "s", "U"), RV, XTl(k30f.LFJ, fJ, G1, "s", "U"))
    KZ2 = "( %s e. %s /\\ %s e. %s /\\ %s = %s )" % (GP, k30t.XCPs, ZC, XTl(Cs("J"), NJc, R0, SG, "U"), k30f.SHZ, GP)
    assert k30f.KIOZC_C == "( %s /\\ %s )" % (KZ1, KZ2)
    k1, k2 = c.st("simpld", [kz], KZ1), c.st("simprd", [kz], KZ2)
    rD, g1X, rL = c.st("simp1d", [k1], "%s e. %s" % (RV, D2)), c.st("simp2d", [k1], "%s e. %s" % (G1, XTl(RTG2, SPM, R0, "s", "U"))), c.st("simp3d", [k1], "%s e. %s" % (RV, XTl(k30f.LFJ, fJ, G1, "s", "U")))
    gpX, zcX, shg = c.st("simp1d", [k2], "%s e. %s" % (GP, k30t.XCPs)), c.st("simp2d", [k2], "%s e. %s" % (ZC, XTl(Cs("J"), NJc, R0, SG, "U"))), c.st("simp3d", [k2], "%s = %s" % (k30f.SHZ, GP))
    cb = kasm.apply(p, c, "kmiocb", k30t.KIOV_H, k30t.KIOCB_C, {})
    XTCs = k30t.XTCs
    assert XTCs == XTl(Cs("J"), NJc, R0, SG, "U")
    TGTq = lambda q: tinst(trep(k30t.TT["TGT"], "z", q), {"S": SG})
    tgt = rsp_at(p, c, "q", ZC, XTCs, TGTq, c.st("simpld", [cb], k30t.KCBs), zcX)
    lab = rsp_at(p, c, "q", ZC, XTCs, k30t.LABq, c.st("simprd", [cb], "A. q e. %s %s" % (XTCs, k30t.LABq("q"))), zcX)
    MZ = {"W": RV, "H": G1, "Z": ZC}
    TGXc = tinst(TGXZ, MZ)
    TGEc = tinst(tinst(k30t.TT["TGE"], k30t.SUBZ), MZ)
    assert TGTq(ZC) == "( %s /\\ %s )" % (TGXc, TGEc)
    tgx, tge = c.st("simpld", [tgt], TGXc), c.st("simprd", [tgt], TGEc)
    # the rule's facts at r'
    r0 = f["r0"]
    zcD = c.st("simpld", [k16d.xtshr_g(p, c, Cs("J"), f["cK"], NJc, c.st("syl2anc", [sP, f["fO"], p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, fJ, NJc))], "%s e. _om" % NJc),
                                       f["kpc"], R0, r0, ZC, zcX, SG, sgd, "U", sU)], "%s e. %s" % (ZC, D2))
    WSHb = lambda v: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (RV, fJ, v, G1, v)
    fv = pick(set(tstr(c.t).split()), 2)

    def pws(c2):
        ch = [c.H, c2.H]
        vo = c2.get("%s e. _om" % fv[0])
        return c2.st("eqcomd", [k16d.fvmpt_at(p, c2, "b'", G1, lambda b: "( %s ` ( %s +o %s ) )" % (RV, fJ, b), fv[0], vo, p.st("fvex", [], "( %s ` ( %s +o %s ) ) e. _V" % (RV, fJ, fv[0])))], WSHb(fv[0]))
    wsh = ral_intro(p, c, "v", fv[0], "_om", WSHb, pws)
    ZCb = lambda x: "( %s ` if ( %s e. %s , %s , ( %s +o %s ) ) )" % (RV, x, fJ, x, NFM, x)
    FVb = lambda o: "( %s ` %s ) = ( %s ` %s )" % (ZC, o, RV, o)

    def pfv(c2):
        ch = [c.H, c2.H]
        L = lambda lab_, st: up(p, lab_, st, ch)
        oF = c2.get("%s e. %s" % (fv[0], fJ))
        oo = c2.st("syl2anc", [oF, L(f["fO"], "%s e. _om" % fJ), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (fv[0], fJ, fJ, fv[0]))], "%s e. _om" % fv[0])
        a = k16d.fvmpt_at(p, c2, "c'", ZC, ZCb, fv[0], oo, p.st("fvex", [], "%s e. _V" % ZCb(fv[0])))
        b = c2.st("fveq2d", [c2.st("iftrued", [oF], "if ( %s e. %s , %s , ( %s +o %s ) ) = %s" % (fv[0], fJ, fv[0], NFM, fv[0], fv[0]))], "%s = ( %s ` %s )" % (ZCb(fv[0]), RV, fv[0]))
        return c2.st("eqtrd", [a, b], FVb(fv[0]))
    fvz = ral_intro(p, c, "o", fv[0], fJ, FVb, pfv)
    PRb = lambda j: "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o ( %s +o %s ) ) )" % (ZC, fJ, j, RV, fJ, NFM, j)

    def ppr(c2):
        ch = [c.H, c2.H]
        L = lambda lab_, st: up(p, lab_, st, ch)
        jo = c2.get("%s e. _om" % fv[0])
        fO2 = L(f["fO"], "%s e. _om" % fJ)
        A = Arith(p, c2, {fJ: fO2, Mm: L(sM, "%s e. _om" % Mm), NF: L(f["sN"], "%s e. _om" % NF), fv[0]: jo})
        fj = A.mem("( %s +o %s )" % (fJ, fv[0]))
        a = k16d.fvmpt_at(p, c2, "c'", ZC, ZCb, "( %s +o %s )" % (fJ, fv[0]), fj, p.st("fvex", [], "%s e. _V" % ZCb("( %s +o %s )" % (fJ, fv[0]))))
        from k17c import notin_add
        nin = notin_add(p, c2, fJ, fO2, fv[0], jo)
        FJ = "( %s +o %s )" % (fJ, fv[0])
        b = c2.st("fveq2d", [c2.st("iffalsed", [nin], "if ( %s e. %s , %s , ( %s +o %s ) ) = ( %s +o %s )" % (FJ, fJ, FJ, NFM, FJ, NFM, FJ))], "%s = ( %s ` ( %s +o %s ) )" % (ZCb(FJ), RV, NFM, FJ))
        e = c2.st("fveq2d", [A.eq("( %s +o %s )" % (NFM, FJ), "( %s +o ( %s +o %s ) )" % (fJ, NFM, fv[0]))], "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o ( %s +o %s ) ) )" % (RV, NFM, FJ, RV, fJ, NFM, fv[0]))
        return c2.st("eqtrd", [c2.st("eqtrd", [a, b], "( %s ` %s ) = ( %s ` ( %s +o %s ) )" % (ZC, FJ, RV, NFM, FJ)), e], PRb(fv[0]))
    prm = ral_intro(p, c, "j", fv[0], "_om", PRb, ppr)
    shx = c.st("eqeltrd", [shg, gpX], "%s e. %s" % (k30f.SHZ, k30t.XCPs))
    assert k30f.GP == PARt(G1, NFM)
    facts = {}
    RULEo = [TBO(l) for l in k30o.RULE]
    for l, lab_ in ((RULEo[0], rD), (RULEo[1], wsh), (RULEo[2], g1X), (RULEo[3], zcD), (RULEo[4], fvz), (RULEo[5], prm),
                    (k30t.WLF, rL), (k30t.ZXg, zcX), (k30t.SHX, shx), (k30t.SHG, shg), (TGXZ, tgx), (k30t.LABZZ, lab)):
        facts[tinst(l, MZ)] = lab_
    assert tinst(RULEo[1], MZ) == "A. v e. _om %s" % WSHb("v")
    assert tinst(RULEo[4], MZ) == "A. o e. %s %s" % (fJ, FVb("o"))
    assert tinst(RULEo[5], MZ) == "A. j e. _om %s" % PRb("j")
    # the tree's children
    MBXc = tinst(k30t.MBXZ, MZ)
    PHg = lambda a: tinst(tinst(k30t.TT["PHf"](a), k30t.SUBZ), MZ)
    assert TGEc == "E. g e. %s %s" % (MBXc, PHg("g"))
    pv = pick(set(tstr(c.t).split()) | set(PHg("g").split()))[0]
    cbe = p.st("cbvrexvw", [p.st("!cong", [], "( g = %s -> ( %s <-> %s ) )" % (pv, PHg("g"), PHg(pv)))], "( %s <-> E. %s e. %s %s )" % (TGEc, pv, MBXc, PHg(pv)))
    tge2 = c.st("sylib", [tge, cbe], "E. %s e. %s %s" % (pv, MBXc, PHg(pv)))
    KIOVc = tinst(KIOV, MZ)
    ca = Ctx(p, ((c.t, "%s e. %s" % (pv, MBXc)), PHg(pv)))
    cha = [c.H, tstr((c.t, "%s e. %s" % (pv, MBXc))), ca.H]
    fa = {k_: up(p, v_, k_, cha) for k_, v_ in facts.items()}
    fa["%s e. %s" % (pv, MBXc)] = up(p, ca.get("%s e. %s" % (pv, MBXc)), "%s e. %s" % (pv, MBXc), [tstr((c.t, "%s e. %s" % (pv, MBXc))), ca.H])
    fa[PHg(pv)] = ca.get(PHg(pv))
    MG = dict(MZ, A=pv)
    assert tinst(ALLE, MG) == ALLEc
    KG = tinst((KIOG_H, ALLE), MG)
    miss = kasm.missing(ca, KG, fa)
    assert not miss, [m_[:200] for m_ in miss]
    r = kasm.apply(p, ca, "kmiovg", KG, tinst(KIOV, MG), fa)
    assert tinst(KIOV, MG) == KIOVc
    rl = p.st("rexlimdva", [p.st("ex", [r], "( %s -> ( %s -> %s ) )" % (tstr((c.t, "%s e. %s" % (pv, MBXc))), PHg(pv), KIOVc))], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c.H, pv, MBXc, PHg(pv), KIOVc))
    c.st("mpd", [tge2, rl], KIOVc)
    p.done()





if __name__ == "__main__":
    gen_kmiovz()
    gen_kmiovg()
    gen_kmiov()
    open("k44u.msrc", "w").write("\n".join(kh.L) + "\n")
