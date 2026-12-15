#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), seventeenth part:
the induction hypothesis of a recursive field ` K ` on the right side of
rule ` J ` has, at the rule's valuation ` W ` , the value of the recursor's
step for that field ( ` kioih ` ), by ` kcutr ` .  ` kdagrc ` : the domain
hypothesis of ` kcutr ` carries over to telescopes with the same first
binder types; ` kiocod ` : the right side's induction hypothesis is the
iterated lambda over the field's lifted domain of the body ` CODR ` of
k30o; ` kiodag ` : the binder types agree ( ` kdagl ` , with the read-back
bases equal by ` kihbase ` and the fields' valuation ` E ` agreeing with
` W ` on the fields and below them); ` kiofag ` : the bodies agree
( ` kihbr ` gives the branch, ` kihfag ` the body's value, and the
children's values ` G ` are the W recursion at the children).
Writes k30q.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, FD, KPS, rw, up, trep
from k13c import ral_intro, rsp_at, XT as XT13, CU
from k16a import BD, DM, LIFT, INSL, RC, SPA
from k16b import Pp, Qq, Mm, USp, KLO, Fs, Cs
from k16c import XTl, KIl
from k16d import elnn_l, fvmpt_at, xtshr_g
import k27h as H
import k28a
import k28d
import k28i
import k28j
import k28k
import k30a
import k30c
import k30i
import k30j
import k30o
import k30p
from k30o import grp, conj_split
from k24a import LB
from karith import Arith

fJ = Fs("J")
SG, SHZ, LABZ, BX = k30o.SG, k30o.SHZ, k30o.LABZ, k30o.BX
NE, DMK, SBK, BKq, CODR, CB, HDK, FLD = k30o.NE, k30o.DMK, k30o.SBK, k30o.BKq, k30o.CODR, k30o.CB, k30o.HDK, k30o.FLD
assert NE == k28j.NYKK and DMK == k28j.DMK
# the parameters' valuation and the label with the bound variable f (kihbr, kihbase forbid v there)
assert SHZ.split().count("v") == 2 and LABZ.split().count("v") == 4
SHZf = tsub(SHZ, {"v": "f"})
LABZf = tsub(LABZ, {"v": "f"})
BXf = trep(trep(BX, SHZ, SHZf), LABZ, LABZf)
# the state of the induction hypotheses' valuation after K fields, at the levels s from the fields' valuation E
IASK = tsub(k28i.IAS("K"), {"S": "s", "X": "E"})
assert "a" not in IASK.split()
IASKa = tsub(IASK, {"q": "a"})
RRK = k28a.RRd("D", "J", "K")
IHVK = k28i.IHV("K", IASK, "G", "s", "U")
WGK = KIl(k30i.IHT("K"), "W", "s", "U")
assert tsub(k30i.IHB("K"), {"S": "s", "X": "E"}) == "( -. %s -> ( %s = %s /\\ %s e. LW ) )" % (H.NOREC("J", "K"), WGK, IHVK, IHVK)
# the k28 names at this instance
MAPK = {"S": SG, "Z": SHZf, "X": LABZf, "W": "E", "R": RRK, "H": IASKa}
MAPKq = dict(MAPK, H=IASK)
assert tinst(k28d.BRX, MAPK) == BXf
KZLI = [tinst(l, MAPK) for l in leaves(k28d.KZL_CTX)]
SGEQi = tinst(k28k.SGEQ, MAPK)
HGi = tinst(k28k.HG, MAPK)
W1i = tinst(k28j.W1, MAPK)
W2i = tinst(k28k.W2, MAPK)
HSHq = tinst(k28j.HSH, MAPKq)
HSHa = tinst(k28j.HSH, MAPK)
RPJ = k28k.RPJ
K28 = KZLI + ["s e. %s" % D1, SGEQi, HGi, "E e. %s" % D2, W1i, W2i, "K e. %s" % RPJ, "%s e. _om" % RRK, "%s e. %s" % (IASK, D2), HSHq, "G e. LW"]
# the fields' valuation and the rule's valuation, the children's values, the constructor's tree's children
FVW = "A. o e. %s ( E ` o ) = ( W ` o )" % fJ
FVP = "A. y e. _om ( -. y e. %s -> ( E ` ( suc J +o y ) ) = ( W ` ( suc %s +o y ) ) )" % (fJ, Mm)
REC1 = k30o.REC1
assert tsub(REC1("( F ` B )"), {"F": "A", "B": "x"}) == REC1("( A ` x )") and "x" not in REC1("( A ` B )").split()
GREC = "A. x e. %s ( G \" { x } ) = %s" % (BX, REC1("( A ` x )"))
LABL = "%s e. %s" % (LABZ, LB("D", SG, "T", SHZ))
TT = k30c.kcbtree_terms()
SUBZ = {"S": SG, "z": "Z"}
CHGA = tinst(TT["CHG"]("A"), SUBZ)
assert CHGA.startswith("A. y e. %s " % BX)
CHBy = CHGA[len("A. y e. %s " % BX):]
LINK = [FVW, FVP, GREC, LABL, CHGA]
FAG0 = [l for l in leaves(k30o.KIHFAG_H) if l not in k30o.BRY and l not in k30o.FLDK[1:]]


def _uniq(xs):
    out = []
    for x in xs:
        if x not in out:
            out.append(x)
    return out


KIOIH_L = _uniq(FAG0 + K28 + LINK)
KIOIH_H = grp(KIOIH_L)
assert leaves(KIOIH_H) == KIOIH_L


# ------------------------------------------------------------------ kdagrc
DMEQ = lambda e, f, n: "A. k e. %s %s = %s" % (n, DM(e, "k"), DM(f, "k"))
KDAGRC_H = ((("S e. %s" % D1, "T e. %s" % D3), ("E e. KEx", "F e. KEx", "N e. _om"), (KPS("E", "N"), KPS("F", "N"), DMEQ("E", "F", "N"))),
            (("Y e. KEx", "Z e. KEx"), (KPS("Y", "N"), KPS("Z", "N"), DMEQ("Y", "Z", "N"))), ("R e. %s" % D2, "V e. %s" % D2, k30a.DAG("F", "Z", "R", "V", "N")))
KDAGRC_C = k30a.DAG("E", "Y", "R", "V", "N")


def gen_kdagrc():
    p = P("kdagrc", "The domain hypothesis of ` kcutr ` carries over to telescopes with the same first ` N ` binder types.")
    c = Ctx(p, KDAGRC_H)
    g = c.get
    sS, sT, sN, sR, sV = g("S e. %s" % D1), g("T e. %s" % D3), g("N e. _om"), g("R e. %s" % D2), g("V e. %s" % D2)
    dag = g(k30a.DAG("F", "Z", "R", "V", "N"))
    ordN = c.st("syl", [sN, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N")
    BODY = lambda e, f, o, r, u: "A. q e. %s A. h e. %s %s" % (XT13(e, o, r), XT13(f, o, u), k30a.DAGB(e, f, o, r, u))
    assert KDAGRC_C == "A. o e. N %s" % BODY("E", "Y", "o", "R", "V")

    def po(ca):
        ch = [c.H, ca.H]
        L = lambda lab, s_: up(p, lab, s_, ch)
        aN = ca.get("a e. N")
        aO = elnn_l(p, ca, "a", aN, "N", L(sN, "N e. _om"))
        ass = ca.st("syl2anc", [L(ordN, "Ord N"), aN, p.st("ordelss", [], "( ( Ord N /\\ a e. N ) -> a C_ N )")], "a C_ N")

        def res(st_n, st_a):
            return ca.st("mpd", [L(g(st_n), st_n), ca.st("syl", [ass, p.st("ssralv", [], "( a C_ N -> ( %s -> %s ) )" % (st_n, st_a))], "( %s -> %s )" % (st_n, st_a))], st_a)

        def xteq(e, f, r, rl):
            ke, kf = res(KPS(e, "N"), KPS(e, "a")), res(KPS(f, "N"), KPS(f, "a"))
            dq = res(DMEQ(e, f, "N"), DMEQ(e, f, "a"))
            XE = "%s = %s" % (XT13(e, "a", r), XT13(f, "a", r))
            return ca.st("syl3anc", [ca.st("3jca", [L(sS, "S e. %s" % D1), rl, L(sT, "T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, r, D2, D3)),
                                     ca.st("3jca", [L(g("%s e. KEx" % e), "%s e. KEx" % e), L(g("%s e. KEx" % f), "%s e. KEx" % f), aO], "( %s e. KEx /\\ %s e. KEx /\\ a e. _om )" % (e, f)),
                                     ca.st("3jca", [ke, kf, dq], "( %s /\\ %s /\\ %s )" % (KPS(e, "a"), KPS(f, "a"), DMEQ(e, f, "a"))),
                                     p.st("kxtdm", [], "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ a e. _om ) /\\ ( %s /\\ %s /\\ %s ) ) -> %s )" % (
                                         D1, r, D2, D3, e, f, KPS(e, "a"), KPS(f, "a"), DMEQ(e, f, "a"), XE))], XE)
        x1 = xteq("E", "F", "R", L(sR, "R e. %s" % D2))
        x2 = xteq("Y", "Z", "V", L(sV, "V e. %s" % D2))
        d1 = rsp_at(p, ca, "k", "a", "N", lambda k: "%s = %s" % (DM("E", k), DM("F", k)), L(g(DMEQ("E", "F", "N")), DMEQ("E", "F", "N")), aN)
        d2 = rsp_at(p, ca, "k", "a", "N", lambda k: "%s = %s" % (DM("Y", k), DM("Z", k)), L(g(DMEQ("Y", "Z", "N")), DMEQ("Y", "Z", "N")), aN)
        old = rsp_at(p, ca, "o", "a", "N", lambda o: BODY("F", "Z", o, "R", "V"), L(dag, k30a.DAG("F", "Z", "R", "V", "N")), aN)
        s0 = BODY("F", "Z", "a", "R", "V")
        l1, s1 = rw(p, ca, old, s0, ca.st("eqcomd", [x1], "%s = %s" % (XT13("F", "a", "R"), XT13("E", "a", "R"))), XT13("F", "a", "R"), XT13("E", "a", "R"))
        l2, s2 = rw(p, ca, l1, s1, ca.st("eqcomd", [x2], "%s = %s" % (XT13("Z", "a", "V"), XT13("Y", "a", "V"))), XT13("Z", "a", "V"), XT13("Y", "a", "V"))
        l3, s3 = rw(p, ca, l2, s2, ca.st("eqcomd", [d1], "%s = %s" % (DM("F", "a"), DM("E", "a"))), DM("F", "a"), DM("E", "a"))
        l4, s4 = rw(p, ca, l3, s3, ca.st("eqcomd", [d2], "%s = %s" % (DM("Z", "a"), DM("Y", "a"))), DM("Z", "a"), DM("Y", "a"))
        assert s4 == BODY("E", "Y", "a", "R", "V"), s4
        return l4
    ral_intro(p, c, "o", "a", "N", lambda o: BODY("E", "Y", o, "R", "V"), po)
    p.done()



# ------------------------------------------------------------------ facts shared by the lemmas below
RCq = RC(BKq, NE, CODR)
KPLq = "( ( KPl ` %s ) ` %s )" % (RCq, NE)
FVC = "( g e. %s |-> %s )" % (D2, KIl(CODR, "g", "s", "U"))
GQ = k28k.FQ
GQa = k28k.FQb("a")
NN_ = "( %s +o %s )" % (Pp, Qq)
KN = "( K +o %s )" % NE
B1 = BD(DMK, NE)
SPM = "suc ( %s +o %s )" % (Pp, Mm)
NK = "( %s +o %s )" % (NE, k30o.KSB(fJ, "suc K"))


def basics(p, c):
    """labels of facts about the field K in a context containing KIOIH_H's leaves"""
    from k24b import G3, G3R, g3_at, DM as DM3, NY as NY3
    from k24n import SPKb
    g = c.get
    b = {}
    b["sS"], b["sT"], b["sU"], b["sD"] = g("s e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V")
    b["sP"], b["sQ"], b["sM"], b["jM"] = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("J e. %s" % Mm)
    b["sW"], b["kF"], b["kR"], b["sR"] = g("W e. %s" % D2), g("K e. %s" % fJ), g("K e. %s" % RPJ), g("R e. _om")
    b["sJ"] = elnn_l(p, c, "J", b["jM"], Mm, b["sM"])
    b["fO"], b["bK"], b["kpb"] = g3_at(p, c, "J", b["jM"], g(G3))
    assert k28j.BCP == BD(Cs("J"), Pp)
    b["sF"] = b["fO"]
    b["sK"] = elnn_l(p, c, "K", b["kF"], fJ, b["sF"])
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, k), NY3(DM3("D", o, k)), KPS(DM3("D", o, k), NY3(DM3("D", o, k)), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (k28k.RP("D", o), G3Rb(o, "k")), g(G3R), b["jM"])
    gK = rsp_at(p, c, "k", "K", RPJ, lambda k: G3Rb("J", k), gJ, b["kR"])
    b["dK"], b["nO"] = c.st("simp1d", [gK], "%s e. KEx" % DMK), c.st("simp2d", [gK], "%s e. _om" % NE)
    kpd = c.st("simp3d", [gK], KPS(DMK, NE, "j"))
    b["kpD"] = c.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DMK, DMK))],
                                         "( %s <-> %s )" % (KPS(DMK, NE, "j"), KPS(DMK, NE)))], KPS(DMK, NE))
    b["spk"] = rsp_at(p, c, "k", "K", RPJ, lambda k: SPKb(k), g(k28d.SPKp), b["kR"])
    assert SPKb("K") == k30o.FLDK[4]
    ksb = c.st("syl2anc", [b["sF"], b["kF"], p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (fJ, fJ, SBK, SBK, fJ))],
               "( %s e. _om /\\ ( K +o %s ) = %s )" % (SBK, SBK, fJ))
    b["sB"], b["kbf"] = c.st("simpld", [ksb], "%s e. _om" % SBK), c.st("simprd", [ksb], "( K +o %s ) = %s" % (SBK, fJ))
    b["us"] = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    SBO = k30o.KSB(fJ, "suc K")
    sbr = c.st("simpld", [c.st("syl2anc", [b["sF"], b["kF"], p.st("ksbreg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = K ) )" % (fJ, fJ, SBO, fJ, fJ, SBO))],
                                     "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = K )" % (SBO, fJ, fJ, SBO))], "%s e. %s" % (SBO, fJ))
    b["sbr"] = sbr
    A0 = Arith(p, c, {Pp: b["sP"], Qq: b["sQ"], Mm: b["sM"], fJ: b["sF"], NE: b["nO"], "K": b["sK"], "J": b["sJ"], SBK: b["sB"], "R": b["sR"],
                      SBO: elnn_l(p, c, SBO, sbr, fJ, b["sF"]), RRK: g("%s e. _om" % RRK)})
    b["A0"] = A0
    b["sm1"] = A0.mem("suc %s" % Mm)
    return b


KIOCOD_C = "( ( %s e. KEx /\\ %s /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s /\\ %s ) /\\ ( %s = %s /\\ %s = %s ) )" % (
    BKq, KPS(BKq, NE), CODR, RCq, KPS(RCq, NE), DMEQ(RCq, BKq, NE), BD(RCq, NE), CODR, k30i.IHT("K"), KPLq)


def gen_kiocod():
    from k30j import KBKG_H, KBKG_C, NPIn, KDMLK_H, KDMLK_C, BDG
    from k30m import KIAGLL_H, KIAGLL_C
    import k30m
    import k28p
    from k30e import us1_klo, RECt, US1
    p = P("kiocod", "The right side's induction hypothesis of a recursive field is the iterated lambda over the field's lifted domain of the body of ` kihfag ` .")
    c = Ctx(p, KIOIH_H)
    b = basics(p, c)
    g = c.get
    A0 = b["A0"]
    # kbkg
    mB = {"X": DMK, "G": USp, "A": "suc %s" % Mm, "K": "K", "L": SBK}
    KBC = tsub(KBKG_C, mB)
    kbg = kasm.apply(p, c, "kbkg", tinst(KBKG_H, mB), KBC, {"%s e. KEx" % DMK: b["dK"], "%s e. %s" % (USp, KLO): b["us"], "suc %s e. _om" % Mm: b["sm1"], "K e. _om": b["sK"], "%s e. _om" % SBK: b["sB"]})
    NX = NPIn(DMK)
    pk = conj_split(KBC)
    nyx = c.st("simpld", [c.st("simp1d", [kbg], pk[0])], "%s = %s" % (NE, NX))
    npb = c.st("simprd", [c.st("simp1d", [kbg], pk[0])], "%s = %s" % (NPIn(BKq), NX))
    nxe = c.st("eqcomd", [nyx], "%s = %s" % (NX, NE))
    npe = c.st("eqtrd", [npb, nxe], "%s = %s" % (NPIn(BKq), NE))
    k2 = c.st("simp2d", [kbg], pk[1])
    bkK = c.st("simpld", [k2], "%s e. KEx" % BKq)
    kpB, _ = rw(p, c, c.st("simprd", [k2], KPS(BKq, NX)), KPS(BKq, NX), nxe, NX, NE)
    bdq, BDQ = rw(p, c, c.st("simp3d", [kbg], pk[2]), pk[2], nxe, NX, NE)
    EE = trep(tsub(BDG, mB), NX, NE)
    assert BDQ == "%s = %s" % (CB, EE)
    # the body's head and spine ( kiagll )
    b1K = c.st("syl3anc", [b["dK"], b["nO"], b["kpD"], p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (DMK, NE, KPS(DMK, NE), B1))], "%s e. KEx" % B1)
    sp1 = conj_split(conj_split(k30o.FLDK[4])[0])[0]
    spH = c.st("simpld", [c.st("simpld", [b["spk"]], conj_split(k30o.FLDK[4])[0])], sp1)
    assert sp1 == SPA(B1, k28p.NN)
    qss = c.st("syl2anc", [b["sQ"], b["sP"], p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, k28p.NN))], "%s C_ %s" % (Qq, k28p.NN))
    spQ = c.st("mpd", [spH, c.st("syl", [qss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Qq, k28p.NN, sp1, SPA(B1, Qq)))], "( %s -> %s )" % (sp1, SPA(B1, Qq)))], SPA(B1, Qq))
    knO = A0.mem(KN)
    mA = {"S": "s", "T": "U", "R": "W", "X": B1, "O": Qq, "G": USp, "A": "suc %s" % Mm, "C": KN, "L": SBK, "N": NE}
    KAC = tsub(KIAGLL_C, mA)
    kag = kasm.apply(p, c, "kiagll", tinst(KIAGLL_H, mA), KAC, {"%s e. KEx" % B1: b1K, SPA(B1, Qq): spQ, "%s e. %s" % (USp, KLO): b["us"],
                                                                  "suc %s e. _om" % Mm: b["sm1"], "%s e. _om" % KN: knO, "%s e. _om" % SBK: b["sB"], "%s e. _om" % NE: b["nO"]})
    pa = conj_split(KAC)
    assert tsub(k30m.EE, mA) == EE
    eeK = c.st("simpld", [c.st("simpld", [kag], pa[0])], "%s e. KEx" % EE)
    spE = c.st("simprd", [c.st("simpld", [kag], pa[0])], SPA(EE, Qq))
    cbK, _ = rw(p, c, eeK, "%s e. KEx" % EE, c.st("eqcomd", [bdq], "%s = %s" % (EE, CB)), EE, CB)
    spC, _ = rw(p, c, spE, SPA(EE, Qq), c.st("eqcomd", [bdq], "%s = %s" % (EE, CB)), EE, CB)
    # CODR is an expression
    reK = c.st("syl2anc", [b["sR"], c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( R e. _om /\\ %s e. %s ) -> %s e. KEx )" % (US1, KLO, RECt("R")))], "%s e. KEx" % RECt("R"))
    NEF = "( %s +o %s )" % (NE, fJ)
    assert HDK == "( ( KBa ` <. %s , %s >. ) ` %s )" % (RECt("R"), SPM, NEF)
    hdK = c.st("syl3anc", [reK, A0.mem(SPM), A0.mem(NEF), p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (RECt("R"), SPM, NEF, HDK))], "%s e. KEx" % HDK)
    RSC = "( ( KRs ` %s ) ` <. %s , %s >. )" % (CB, Qq, HDK)
    W0 = "( s e. %s /\\ W e. %s /\\ U e. %s )" % (D1, D2, D3)
    KIRS = "( %s e. KEx /\\ ( ( KI ` %s ) ` <. s , <. W , U >. >. ) = ( KAw ` <. ( ( KI ` %s ) ` <. s , <. W , U >. >. ) , <. %s , ( w e. _om |-> if ( ( %s KAg w ) e. KEx , ( ( KI ` ( %s KAg w ) ) ` <. s , <. W , U >. >. ) , (/) ) ) >. >. ) )" % (
        RSC, RSC, HDK, Qq, CB, CB)
    rsK = c.st("simpld", [c.st("syl2anc", [c.st("jca", [c.st("3jca", [b["sS"], b["sW"], b["sU"]], W0), hdK], "( %s /\\ %s e. KEx )" % (W0, HDK)),
                                           c.st("3jca", [cbK, b["sQ"], spC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CB, Qq, SPA(CB, Qq))),
                                           p.st("kirs", [], "( ( ( %s /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (W0, HDK, CB, Qq, SPA(CB, Qq), KIRS))], KIRS)],
                 "%s e. KEx" % RSC)
    nkO = A0.mem(NK)
    flK0 = c.st("syl", [nkO, p.st("kexbv", [], "( %s e. _om -> <. (/) , %s >. e. KEx )" % (NK, NK))], "<. (/) , %s >. e. KEx" % NK)
    z0 = A0.mem("(/)")
    assert FLD == "( ( KBa ` <. <. (/) , %s >. , %s >. ) ` (/) )" % (NK, NE)
    flK = c.st("syl3anc", [flK0, b["nO"], z0, p.st("kbaex", [], "( ( <. (/) , %s >. e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (NK, NE, FLD))], "%s e. KEx" % FLD)
    assert CODR == "<. 3o , <. %s , %s >. >." % (RSC, FLD)
    BIN = "( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (CODR, RSC, FLD, RSC, FLD)
    codK = c.st("simp1d", [c.st("syl2anc", [rsK, flK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (RSC, FLD, BIN))], BIN)], "%s e. KEx" % CODR)
    # kdmrc
    KD = "( %s e. KEx /\\ %s /\\ ( %s /\\ %s = %s ) )" % (RCq, KPS(RCq, NE), DMEQ(RCq, BKq, NE), BD(RCq, NE), CODR)
    kd = c.st("syl2anc", [c.st("3jca", [bkK, b["nO"], kpB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BKq, NE, KPS(BKq, NE))), codK,
                          p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (BKq, NE, KPS(BKq, NE), CODR, KD))], KD)
    rcK, kpR = c.st("simp1d", [kd], "%s e. KEx" % RCq), c.st("simp2d", [kd], KPS(RCq, NE))
    kd3 = c.st("simp3d", [kd], "( %s /\\ %s = %s )" % (DMEQ(RCq, BKq, NE), BD(RCq, NE), CODR))
    dmq, bdr = c.st("simpld", [kd3], DMEQ(RCq, BKq, NE)), c.st("simprd", [kd3], "%s = %s" % (BD(RCq, NE), CODR))
    # the right side's induction hypothesis: its telescope is BKq
    CJ = Cs("J")
    IX = INSL(CJ, USp)
    PF = "( %s +o %s )" % (Pp, fJ)
    cK, kpc = g("%s e. KEx" % CJ), g(KPS(CJ, PF))
    pss = c.st("syl2anc", [b["sP"], b["sF"], p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, PF))], "%s C_ %s" % (Pp, PF))
    kpP = c.st("mpd", [kpc, c.st("syl", [pss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, PF, KPS(CJ, PF), KPS(CJ, Pp)))], "( %s -> %s )" % (KPS(CJ, PF), KPS(CJ, Pp)))], KPS(CJ, Pp))
    BCP = BD(CJ, Pp)
    KI1 = "( %s e. KEx /\\ %s /\\ ( %s /\\ %s = %s ) )" % (IX, KPS(IX, Pp), "A. k e. %s %s = %s" % (Pp, DM(IX, "k"), INSL(DM(CJ, "k"), USp)), BD(IX, Pp), INSL(BCP, USp))
    ki1 = c.st("syl2anc", [c.st("3jca", [cK, b["sP"], kpP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, Pp, KPS(CJ, Pp))), b["us"],
                           p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (CJ, Pp, KPS(CJ, Pp), USp, KLO, KI1))], KI1)
    bdi = c.st("simprd", [c.st("simp3d", [ki1], "( %s /\\ %s = %s )" % ("A. k e. %s %s = %s" % (Pp, DM(IX, "k"), INSL(DM(CJ, "k"), USp)), BD(IX, Pp), INSL(BCP, USp)))],
               "%s = %s" % (BD(IX, Pp), INSL(BCP, USp)))
    mL = {"E": BCP, "F": fJ, "K": "K", "C": "suc %s" % Mm, "G": USp}
    KLC = tsub(KDMLK_C, mL)
    kl = kasm.apply(p, c, "kdmlk", tinst(KDMLK_H, mL), KLC, {"%s e. KEx" % BCP: b["bK"], "%s e. _om" % fJ: b["sF"], KPS(BCP, fJ): b["kpb"], "suc %s e. _om" % Mm: b["sm1"], "%s e. %s" % (USp, KLO): b["us"]})
    LFJ0 = LIFT(BD(IX, Pp), "suc %s" % Mm, "(/)")
    LFJ1 = LIFT(INSL(BCP, USp), "suc %s" % Mm, "(/)")
    BB0 = LIFT(DM(LFJ0, "K"), SBK, "(/)")
    BB1 = LIFT(DM(LFJ1, "K"), SBK, "(/)")
    assert KLC == "%s = %s" % (DM(LFJ1, "K"), LIFT(INSL(DMK, USp), "suc %s" % Mm, "K"))
    e1 = c.st("syl", [bdi, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BD(IX, Pp), INSL(BCP, USp), BB0, BB1))], "%s = %s" % (BB0, BB1))
    e2 = c.st("syl", [kl, p.st("!cong", [], "( %s = %s -> %s = %s )" % (DM(LFJ1, "K"), LIFT(INSL(DMK, USp), "suc %s" % Mm, "K"), BB1, BKq))], "%s = %s" % (BB1, BKq))
    bbq = c.st("eqtrd", [e1, e2], "%s = %s" % (BB0, BKq))
    IHT = k30i.IHT("K")
    assert BB0 in IHT
    IHT1 = trep(IHT, BB0, BKq)
    assert IHT1 == IHT.replace(BB0, BKq)
    t1 = c.st("syl", [bbq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BB0, BKq, IHT, IHT1))], "%s = %s" % (IHT, IHT1))
    t2 = c.st("syl", [npe, p.st("!cong", [], "( %s = %s -> %s = %s )" % (NPIn(BKq), NE, IHT1, KPLq))], "%s = %s" % (IHT1, KPLq))
    assert trep(IHT1, NPIn(BKq), NE) == KPLq
    tq = c.st("eqtrd", [t1, t2], "%s = %s" % (IHT, KPLq))
    c.st("3jca", [c.st("3jca", [bkK, kpB, codK], "( %s e. KEx /\\ %s /\\ %s e. KEx )" % (BKq, KPS(BKq, NE), CODR)),
                  c.st("3jca", [rcK, kpR, dmq], "( %s e. KEx /\\ %s /\\ %s )" % (RCq, KPS(RCq, NE), DMEQ(RCq, BKq, NE))),
                  c.st("jca", [bdr, tq], "( %s = %s /\\ %s = %s )" % (BD(RCq, NE), CODR, IHT, KPLq))], KIOCOD_C)
    p.done()



# ------------------------------------------------------------------ the state with its children's bound variable renamed
NYce = k28i.NYc("e")
QMe = "( q e. %s |-> ( G \" { <. e , ( q KTu %s ) >. } ) )" % (D2, NYce)
QMa = tsub(QMe, {"q": "a"})
MPIq = tsub(k28i.MPI, {"S": "s"})
MPIa = tsub(MPIq, {"q": "a"})
assert QMe in MPIq and IASK == "( seqom ( %s , E ) ` K )" % MPIq and IASKa == "( seqom ( %s , E ) ` K )" % MPIa
HDm = "( e e. _om , b e. _V |-> "
assert MPIq.startswith(HDm) and MPIq.endswith(" )")
MBq, MBa = MPIq[len(HDm):-2], MPIa[len(HDm):-2]


def ias_eq(p):
    """|- IASK = IASKa"""
    inner = p.st("cbvmptv", [p.st("!cong", [], "( q = a -> ( G \" { <. e , ( q KTu %s ) >. } ) = ( G \" { <. e , ( a KTu %s ) >. } ) )" % (NYce, NYce))], "%s = %s" % (QMe, QMa))
    cd = p.st("ax-mp", [inner, p.st("!cong", [], "( %s = %s -> %s = %s )" % (QMe, QMa, MBq, MBa))], "%s = %s" % (MBq, MBa))
    mp = p.st("mpoeq3ia", [p.st("a1i", [cd], "( ( e e. _om /\\ b e. _V ) -> %s = %s )" % (MBq, MBa))], "%s = %s" % (MPIq, MPIa))
    return p.st("ax-mp", [mp, p.st("!cong", [], "( %s = %s -> %s = %s )" % (MPIq, MPIa, IASK, IASKa))], "%s = %s" % (IASK, IASKa))


def ias_facts(p, c):
    """( H -> IASKa e. D2 ) and ( H -> HSHa ) from the hypotheses on IASK"""
    e = c.st("a1i", [ias_eq(p)], "%s = %s" % (IASK, IASKa))
    iD = c.st("eqeltrrd", [e, c.get("%s e. %s" % (IASK, D2))], "%s e. %s" % (IASKa, D2))
    hs, HS = rw(p, c, c.get(HSHq), HSHq, e, IASK, IASKa)
    assert HS == HSHa
    return iD, hs, e


def right_facts(p, c, b):
    """kihk and kbkdom at K with R := RRK: IHMK , BKKr and their binders"""
    from k27d import KIHEX_C
    g = c.get
    KC = tinst(tsub(KIHEX_C, {"E": "K", "N": NE}), MAPK)
    ke = kasm.apply(p, c, "kihk", tinst(k28k.KIHK_H, MAPK), KC, {})
    r = {}
    r["IHMK"], r["BKKr"], r["NYmr"] = IHMK, BKKr, NYmr
    e1 = c.st("simp1d", [ke], "( %s e. KEx /\\ %s e. KEx /\\ %s = %s )" % (IHMK, BKKr, NYmr, NE))
    e2 = c.st("simp2d", [ke], "( %s /\\ %s /\\ %s = %s )" % (KPS(BKKr, NYmr), KPS(IHMK, NYmr), BD(IHMK, NYmr), tinst(H.CODIH("J", "K", "R", "m'"), MAPK)))
    dmI = c.st("simp3d", [ke], DMEQ(IHMK, BKKr, NYmr))
    r["ihK"], r["bkK"], nye = c.st("simp1d", [e1], "%s e. KEx" % IHMK), c.st("simp2d", [e1], "%s e. KEx" % BKKr), c.st("simp3d", [e1], "%s = %s" % (NYmr, NE))
    r["nye"] = nye
    kpI0 = c.st("simp2d", [e2], KPS(IHMK, NYmr))
    kpB0 = c.st("simp1d", [e2], KPS(BKKr, NYmr))
    rq = lambda A_: p.st("raleq", [], "( %s = %s -> ( %s <-> %s ) )" % (NYmr, NE, A_(NYmr), A_(NE)))
    r["kpI"] = c.st("mpbid", [kpI0, c.st("syl", [nye, rq(lambda n: KPS(IHMK, n))], "( %s <-> %s )" % (KPS(IHMK, NYmr), KPS(IHMK, NE)))], KPS(IHMK, NE))
    r["kpB"] = c.st("mpbid", [kpB0, c.st("syl", [nye, rq(lambda n: KPS(BKKr, n))], "( %s <-> %s )" % (KPS(BKKr, NYmr), KPS(BKKr, NE)))], KPS(BKKr, NE))
    r["dmI"] = c.st("mpbid", [dmI, c.st("syl", [nye, rq(lambda n: DMEQ(IHMK, BKKr, n))], "( %s <-> %s )" % (DMEQ(IHMK, BKKr, NYmr), DMEQ(IHMK, BKKr, NE)))], DMEQ(IHMK, BKKr, NE))
    mR = {"R": RRK}
    KBC = tsub(k28j.KBKD_C, mR)
    kb = kasm.apply(p, c, "kbkdom", tinst(k28j.KBKD_H, mR), KBC, {"J e. _om": b["sJ"], "%s e. _om" % fJ: b["sF"], "%s e. KEx" % DMK: b["dK"], "%s e. _om" % NE: b["nO"], KPS(DMK, NE): b["kpD"]})
    dml = c.st("simpld", [c.st("simp1d", [kb], conj_split(KBC)[0])], "%s = %s" % (k28j.DMLK, k28j.LIFTD))
    r["bkl"] = c.st("syl", [dml, p.st("!cong", [], "( %s = %s -> %s = %s )" % (k28j.DMLK, k28j.LIFTD, BKKr, BKL))], "%s = %s" % (BKKr, BKL))
    return r


IHMK = H.IHm("J", "K", RRK)
BKKr = tsub(k28j.BKK, {"R": RRK})
NYmr = tsub(k28j.NYm, {"R": RRK})
LLr = tsub(k28j.LL, {"R": RRK})
BKL = LIFT(k28j.LIFTD, LLr, "(/)")
DAGst = lambda e, f, r, u: tinst(k30a.DAG("E", "Z", "R", "V", "N"), {"E": e, "Z": f, "R": r, "V": u, "N": NE, "S": "s", "T": "U"})
KIODAG_C = DAGst(RCq, IHMK, "W", IASKa)
ZLK = tinst(k28d.ZLn("K"), MAPK)
ZLF = tinst(k28d.ZLn(fJ), MAPK)
W1bi = lambda y: trep(tinst(k28j.W1b("y"), MAPK), "y", y)
RBL = k30j.RBASE("W", SBK, "suc %s" % Mm)


def gen_kiodag():
    from k30j import KDAGL_H, KDAGL_C
    p = P("kiodag", "The binder types of the right side's induction hypothesis of a recursive field at the rule's valuation and those of the recursor's step at the "
          "state of the induction hypotheses' valuation agree at valuations reached with equal tuples.")
    c = Ctx(p, KIOIH_H)
    b = basics(p, c)
    g = c.get
    A0 = b["A0"]
    cod = kasm.apply(p, c, "kiocod", KIOIH_H, KIOCOD_C, {})
    pc = conj_split(KIOCOD_C)
    c1, c2 = c.st("simp1d", [cod], pc[0]), c.st("simp2d", [cod], pc[1])
    bkqK, kpq = c.st("simp1d", [c1], "%s e. KEx" % BKq), c.st("simp2d", [c1], KPS(BKq, NE))
    rcK, kpR, dmR = c.st("simp1d", [c2], "%s e. KEx" % RCq), c.st("simp2d", [c2], KPS(RCq, NE)), c.st("simp3d", [c2], DMEQ(RCq, BKq, NE))
    iD, hsa, _ = ias_facts(p, c)
    r = right_facts(p, c, b)
    # the read-back base at the rule's valuation
    YLW = "( w e. _om |-> ( W ` ( %s +o w ) ) )" % SBK
    IFd = "if ( d e. K , d , ( suc %s +o d ) )" % Mm
    TGT = "( %s ` %s ) = ( %s ` d )" % (YLW, IFd, ZLK)
    cn = Ctx(p, (c.t, "d e. _om"))
    ch = [c.H, cn.H]
    L = lambda lab, s_: up(p, lab, s_, ch)
    dO = cn.get("d e. _om")
    A = Arith(p, cn, {SBK: L(b["sB"], "%s e. _om" % SBK), "K": L(b["sK"], "K e. _om"), "J": L(b["sJ"], "J e. _om"), Mm: L(b["sM"], "%s e. _om" % Mm), fJ: L(b["sF"], "%s e. _om" % fJ), "d": dO})
    SV = "( %s +o d )" % SBK
    svO = A.mem(SV)

    def fvYL(cc, x, xl):
        return cc.st("syl", [xl, p.st("fvmpt", [p.st("!cong", [], "( w = %s -> ( W ` ( %s +o w ) ) = ( W ` ( %s +o %s ) ) )" % (x, SBK, SBK, x)), p.st("eqid", [], "%s = %s" % (YLW, YLW)),
                                               p.st("fvex", [], "( W ` ( %s +o %s ) ) e. _V" % (SBK, x))], "( %s e. _om -> ( %s ` %s ) = ( W ` ( %s +o %s ) ) )" % (x, YLW, x, SBK, x))],
                     "( %s ` %s ) = ( W ` ( %s +o %s ) )" % (YLW, x, SBK, x))
    ob = cn.st("syl3anc", [dO, L(b["sK"], "K e. _om"), L(b["sB"], "%s e. _om" % SBK), p.st("nnaord", [], "( ( d e. _om /\\ K e. _om /\\ %s e. _om ) -> ( d e. K <-> %s e. ( %s +o K ) ) )" % (SBK, SV, SBK))],
               "( d e. K <-> %s e. ( %s +o K ) )" % (SV, SBK))
    ob2, OB2 = rw(p, cn, ob, "( d e. K <-> %s e. ( %s +o K ) )" % (SV, SBK), cn.st("eqtrd", [A.eq("( %s +o K )" % SBK, "( K +o %s )" % SBK), L(b["kbf"], "( K +o %s ) = %s" % (SBK, fJ))], "( %s +o K ) = %s" % (SBK, fJ)), "( %s +o K )" % SBK, fJ)
    assert OB2 == "( d e. K <-> %s e. %s )" % (SV, fJ)
    ZLS = tinst(k28d.ZLn("( K +o %s )" % SBK), MAPK)
    zs = cn.st("syl2anc", [L(b["sK"], "K e. _om"), L(b["sB"], "%s e. _om" % SBK), p.st("kzlsh", [], "( ( K e. _om /\\ %s e. _om ) -> A. w e. _om ( %s ` ( w +o %s ) ) = ( %s ` w ) )" % (SBK, ZLS, SBK, ZLK))],
               "A. w e. _om ( %s ` ( w +o %s ) ) = ( %s ` w )" % (ZLS, SBK, ZLK))
    zv = rsp_at(p, cn, "w", "d", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (ZLS, w, SBK, ZLK, w), zs, dO)
    z1, Z1 = rw(p, cn, zv, "( %s ` ( d +o %s ) ) = ( %s ` d )" % (ZLS, SBK, ZLK), L(b["kbf"], "( K +o %s ) = %s" % (SBK, fJ)), "( K +o %s )" % SBK, fJ)
    z2, Z2 = rw(p, cn, z1, Z1, A.eq("( d +o %s )" % SBK, SV), "( d +o %s )" % SBK, SV)
    assert Z2 == "( %s ` %s ) = ( %s ` d )" % (ZLF, SV, ZLK)
    w1v = rsp_at(p, cn, "y", SV, "_om", W1bi, L(g(W1i), W1i), svO)
    IFS = "if ( %s e. %s , %s , ( suc J +o %s ) )" % (SV, fJ, SV, SV)
    # d e. K
    k1 = Ctx(p, (cn.t, "d e. K"))
    ch1 = ch + [k1.H]
    L1 = lambda lab, s_: up(p, lab, s_, [cn.H, k1.H])
    dK_ = k1.get("d e. K")
    i1 = k1.st("iftrued", [dK_], "%s = d" % IFd)
    f1 = k1.st("eqtrd", [k1.st("fveq2d", [i1], "( %s ` %s ) = ( %s ` d )" % (YLW, IFd, YLW)), fvYL(k1, "d", L1(dO, "d e. _om"))], "( %s ` %s ) = ( W ` %s )" % (YLW, IFd, SV))
    inF = k1.st("mpbid", [dK_, L1(ob2, OB2)], "%s e. %s" % (SV, fJ))
    fvw = rsp_at(p, k1, "o", SV, fJ, lambda o: "( E ` %s ) = ( W ` %s )" % (o, o), up(p, g(FVW), FVW, ch1), inF)
    ws1 = k1.st("fveq2d", [k1.st("iftrued", [inF], "%s = %s" % (IFS, SV))], "( E ` %s ) = ( E ` %s )" % (IFS, SV))
    w1s = k1.st("eqtr3d", [ws1, L1(w1v, W1bi(SV))], "( E ` %s ) = ( %s ` %s )" % (SV, ZLF, SV))
    t1 = k1.st("eqtr3d", [fvw, w1s], "( W ` %s ) = ( %s ` %s )" % (SV, ZLF, SV))
    g1 = k1.st("eqtrd", [k1.st("eqtrd", [f1, t1], "( %s ` %s ) = ( %s ` %s )" % (YLW, IFd, ZLF, SV)), L1(z2, Z2)], TGT)
    # -. d e. K
    k2 = Ctx(p, (cn.t, "-. d e. K"))
    ch2 = ch + [k2.H]
    L2 = lambda lab, s_: up(p, lab, s_, [cn.H, k2.H])
    A2 = Arith(p, k2, {SBK: up(p, b["sB"], "%s e. _om" % SBK, ch2), Mm: up(p, b["sM"], "%s e. _om" % Mm, ch2), "d": L2(dO, "d e. _om")})
    nK = k2.get("-. d e. K")
    MD = "( suc %s +o d )" % Mm
    i2 = k2.st("iffalsed", [nK], "%s = %s" % (IFd, MD))
    f2 = k2.st("eqtrd", [k2.st("fveq2d", [i2], "( %s ` %s ) = ( %s ` %s )" % (YLW, IFd, YLW, MD)), fvYL(k2, MD, A2.mem(MD))], "( %s ` %s ) = ( W ` ( %s +o %s ) )" % (YLW, IFd, SBK, MD))
    MS = "( suc %s +o %s )" % (Mm, SV)
    a2 = k2.st("fveq2d", [A2.eq("( %s +o %s )" % (SBK, MD), MS)], "( W ` ( %s +o %s ) ) = ( W ` %s )" % (SBK, MD, MS))
    nF = k2.st("mtbid", [nK, L2(ob2, OB2)], "-. %s e. %s" % (SV, fJ))
    JS = "( suc J +o %s )" % SV
    FVPb = lambda y: "( -. %s e. %s -> ( E ` ( suc J +o %s ) ) = ( W ` ( suc %s +o %s ) ) )" % (y, fJ, y, Mm, y)
    fvp = k2.st("mpd", [nF, rsp_at(p, k2, "y", SV, "_om", FVPb, up(p, g(FVP), FVP, ch2), L2(svO, "%s e. _om" % SV))], "( E ` %s ) = ( W ` %s )" % (JS, MS))
    ws2 = k2.st("fveq2d", [k2.st("iffalsed", [nF], "%s = %s" % (IFS, JS))], "( E ` %s ) = ( E ` %s )" % (IFS, JS))
    w2s = k2.st("eqtr3d", [ws2, L2(w1v, W1bi(SV))], "( E ` %s ) = ( %s ` %s )" % (JS, ZLF, SV))
    t2 = k2.st("eqtr3d", [fvp, w2s], "( W ` %s ) = ( %s ` %s )" % (MS, ZLF, SV))
    g2 = k2.st("eqtrd", [k2.st("eqtrd", [k2.st("eqtrd", [f2, a2], "( %s ` %s ) = ( W ` %s )" % (YLW, IFd, MS)), t2], "( %s ` %s ) = ( %s ` %s )" % (YLW, IFd, ZLF, SV)), L2(z2, Z2)], TGT)
    gv = p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (cn.H, TGT))
    LD = "( d e. _om |-> ( %s ` %s ) )" % (YLW, IFd)
    RD = "( d e. _om |-> ( %s ` d ) )" % ZLK
    RV = "( v e. _om |-> ( %s ` v ) )" % ZLK
    mp = p.st("mpteq2dva", [gv], "( %s -> %s = %s )" % (c.H, LD, RD))
    cl = p.st("cbvmptv", [p.st("!cong", [], "( d = v -> ( %s ` %s ) = ( %s ` if ( v e. K , v , ( suc %s +o v ) ) ) )" % (YLW, IFd, YLW, Mm))], "%s = %s" % (LD, RBL))
    cr = p.st("cbvmptv", [p.st("!cong", [], "( d = v -> ( %s ` d ) = ( %s ` v ) )" % (ZLK, ZLK))], "%s = %s" % (RD, RV))
    rbl = c.st("eqtr3d", [c.st("a1i", [cl], "%s = %s" % (LD, RBL)), c.st("eqtrd", [mp, c.st("a1i", [cr], "%s = %s" % (RD, RV))], "%s = %s" % (LD, RV))], "%s = %s" % (RBL, RV))
    # the read-back base at the state ( kihbase )
    Y2r = tinst(k28j.Y2, MAPK)
    RBR = k30j.RBASE(IASKa, LLr, "suc J")
    assert Y2r == RBR
    KBC = tinst(k28j.KIHB_C, MAPK)
    assert KBC == "%s = %s" % (Y2r, RV)
    ib = kasm.apply(p, c, "kihbase", tinst(k28j.KIHB_H, MAPK), KBC, {"J e. _om": b["sJ"], "%s e. _om" % fJ: b["sF"], HSHa: hsa})
    rbe = c.st("eqtr4d", [rbl, ib], "%s = %s" % (RBL, RBR))
    # kdagl
    mD = {"S": "s", "T": "U", "X": DMK, "N": NE, "G": USp, "A": "suc %s" % Mm, "B": "suc J", "K": "K", "L": SBK, "M": LLr, "R": "W", "V": IASKa}
    KDC = tinst(KDAGL_C, mD)
    assert KDC == DAGst(BKq, BKL, "W", IASKa)
    kd = kasm.apply(p, c, "kdagl", tinst(KDAGL_H, mD), KDC, {"%s e. KEx" % DMK: b["dK"], "%s e. _om" % NE: b["nO"], KPS(DMK, NE): b["kpD"], "%s e. %s" % (USp, KLO): b["us"],
                                                              "suc %s e. _om" % Mm: b["sm1"], "suc J e. _om": A0.mem("suc J"), "K e. _om": b["sK"], "%s e. _om" % SBK: b["sB"],
                                                              "%s e. _om" % LLr: A0.mem(LLr), "%s e. %s" % (IASKa, D2): iD, "%s = %s" % (RBL, RBR): rbe})
    kd2, KD2 = rw(p, c, kd, KDC, c.st("eqcomd", [r["bkl"]], "%s = %s" % (BKL, BKKr)), BKL, BKKr)
    assert KD2 == DAGst(BKq, BKKr, "W", IASKa)
    # kdagrc
    mR = {"S": "s", "T": "U", "E": RCq, "F": BKq, "N": NE, "Y": IHMK, "Z": BKKr, "R": "W", "V": IASKa}
    KRC = tinst(KDAGRC_C, mR)
    assert KRC == KIODAG_C
    kasm.apply(p, c, "kdagrc", tinst(KDAGRC_H, mR), KRC, {"%s e. KEx" % RCq: rcK, "%s e. KEx" % BKq: bkqK, "%s e. _om" % NE: b["nO"], KPS(RCq, NE): kpR, KPS(BKq, NE): kpq,
                                                         DMEQ(RCq, BKq, NE): dmR, "%s e. KEx" % IHMK: r["ihK"], "%s e. KEx" % BKKr: r["bkK"], KPS(IHMK, NE): r["kpI"],
                                                         KPS(BKKr, NE): r["kpB"], DMEQ(IHMK, BKKr, NE): r["dmI"], "%s e. %s" % (IASKa, D2): iD, KD2: kd2})
    p.done()



# ------------------------------------------------------------------ kiofag
from k16d import CUl
FAGst = lambda e, f, r, u: tinst(k30a.FAG("E", "Z", "R", "V", "N"), {"E": e, "Z": f, "R": r, "V": u, "N": NE, "S": "s", "T": "U", "F": FVC, "G": GQa})
KIOFAG_C = FAGst(RCq, IHMK, "W", IASKa)
XTL = XTl(RCq, NE, "W", "s", "U")
XTR = XTl(IHMK, NE, IASKa, "s", "U")
FAGBi = lambda q, h: "( ( %s KTu %s ) = ( %s KTu %s ) -> ( %s ` %s ) = ( %s ` %s ) )" % (q, NE, h, NE, FVC, q, GQa, h)
assert KIOFAG_C == "A. q e. %s A. h e. %s %s" % (XTL, XTR, FAGBi("q", "h"))
MLv = LABZ[len("<. J , ( "):-len(" KTu %s ) >." % fJ)]
assert LABZ == "<. J , ( %s KTu %s ) >." % (MLv, fJ)
MLf = tsub(MLv, {"v": "f"})


def bx_eq(p):
    """|- BXf = BX"""
    es = p.st("cbvmptv", [p.st("!cong", [], "( f = v -> ( Z ` ( %s +o f ) ) = ( Z ` ( %s +o v ) ) )" % (fJ, fJ))], "%s = %s" % (SHZf, SHZ))
    MBf, MBv = MLf[len("( f e. _om |-> "):-2], MLv[len("( v e. _om |-> "):-2]
    el = p.st("cbvmptv", [p.st("!cong", [], "( f = v -> %s = %s )" % (MBf, MBv))], "%s = %s" % (MLf, MLv))
    BX1 = trep(BXf, SHZf, SHZ)
    assert trep(BX1, MLf, MLv) == BX
    a = p.st("ax-mp", [es, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SHZf, SHZ, BXf, BX1))], "%s = %s" % (BXf, BX1))
    b_ = p.st("ax-mp", [el, p.st("!cong", [], "( %s = %s -> %s = %s )" % (MLf, MLv, BX1, BX))], "%s = %s" % (BX1, BX))
    return p.st("eqtri", [a, b_], "%s = %s" % (BXf, BX))


def xteq_l(p, c, b, E, El, kpE, F_, Fl, kpF, dmq, R, Rl):
    """( H -> XT(E,NE,R)(s,U) = XT(F,NE,R)(s,U) ) by kxtdm"""
    XE = "%s = %s" % (XTl(E, NE, R, "s", "U"), XTl(F_, NE, R, "s", "U"))
    return c.st("syl3anc", [c.st("3jca", [b["sS"], Rl, b["sU"]], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R, D2, D3)),
                            c.st("3jca", [El, Fl, b["nO"]], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (E, F_, NE)),
                            c.st("3jca", [kpE, kpF, dmq], "( %s /\\ %s /\\ %s )" % (KPS(E, NE), KPS(F_, NE), DMEQ(E, F_, NE))),
                            p.st("kxtdm", [], "( ( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s /\\ %s ) ) -> %s )" % (
                                D1, R, D2, D3, E, F_, NE, KPS(E, NE), KPS(F_, NE), DMEQ(E, F_, NE), XE))], XE)


def gen_kiofag():
    p = P("kiofag", "The bodies of the right side's induction hypothesis of a recursive field at the rule's valuation and of the recursor's step at the state of "
          "the induction hypotheses' valuation agree at valuations reached through their binders with equal tuples.")
    c = Ctx(p, KIOIH_H)
    b = basics(p, c)
    g = c.get
    cod = kasm.apply(p, c, "kiocod", KIOIH_H, KIOCOD_C, {})
    pc = conj_split(KIOCOD_C)
    c1, c2 = c.st("simp1d", [cod], pc[0]), c.st("simp2d", [cod], pc[1])
    bkqK, kpq = c.st("simp1d", [c1], "%s e. KEx" % BKq), c.st("simp2d", [c1], KPS(BKq, NE))
    rcK, kpR, dmR = c.st("simp1d", [c2], "%s e. KEx" % RCq), c.st("simp2d", [c2], KPS(RCq, NE)), c.st("simp3d", [c2], DMEQ(RCq, BKq, NE))
    iD, hsa, _ = ias_facts(p, c)
    r = right_facts(p, c, b)
    xl = xteq_l(p, c, b, RCq, rcK, kpR, BKq, bkqK, kpq, dmR, "W", b["sW"])
    xr = xteq_l(p, c, b, IHMK, r["ihK"], r["kpI"], BKKr, r["bkK"], r["kpB"], r["dmI"], IASKa, iD)
    nyr = c.st("eqcomd", [r["nye"]], "%s = %s" % (NE, NYmr))
    bxe = c.st("a1i", [bx_eq(p)], "%s = %s" % (BXf, BX))
    gL = g("G e. LW")
    B0 = "<. K , ( d KTu %s ) >." % NE
    B1_ = "<. K , ( l KTu %s ) >." % NE
    TUd = "( d KTu %s ) = ( l KTu %s )" % (NE, NE)

    def pq(cq):
        ch = [c.H, cq.H]
        L = lambda lab, s_: up(p, lab, s_, ch)
        dX = cq.get("d e. %s" % XTL)
        dXq = cq.st("eleqtrd", [dX, L(xl, "%s = %s" % (XTL, XTl(BKq, NE, "W", "s", "U")))], "d e. %s" % XTl(BKq, NE, "W", "s", "U"))
        dD = cq.st("simpld", [xtshr_g(p, cq, BKq, L(bkqK, "%s e. KEx" % BKq), NE, L(b["nO"], "%s e. _om" % NE), L(kpq, KPS(BKq, NE)), "W", L(b["sW"], "W e. %s" % D2),
                                      "d", dXq, "s", L(b["sS"], "s e. %s" % D1), "U", L(b["sU"], "U e. %s" % D3))], "d e. %s" % D2)

        def ph(chh):
            ch2 = ch + [chh.H]
            L2 = lambda lab, s_: up(p, lab, s_, ch2)
            Lq = lambda lab, s_: up(p, lab, s_, [cq.H, chh.H])
            lX = chh.get("l e. %s" % XTR)
            lXb = chh.st("eleqtrd", [lX, L2(xr, "%s = %s" % (XTR, XTl(BKKr, NE, IASKa, "s", "U")))], "l e. %s" % XTl(BKKr, NE, IASKa, "s", "U"))
            lXk, LXK = rw(p, chh, lXb, "l e. %s" % XTl(BKKr, NE, IASKa, "s", "U"), L2(nyr, "%s = %s" % (NE, NYmr)), NE, NYmr)
            assert LXK == "l e. %s" % XTl(BKKr, NYmr, IASKa, "s", "U")
            lD = chh.st("simpld", [xtshr_g(p, chh, BKKr, L2(r["bkK"], "%s e. KEx" % BKKr), NE, L2(b["nO"], "%s e. _om" % NE), L2(r["kpB"], KPS(BKKr, NE)), IASKa, L2(iD, "%s e. %s" % (IASKa, D2)),
                                          "l", lXb, "s", L2(b["sS"], "s e. %s" % D1), "U", L2(b["sU"], "U e. %s" % D3))], "l e. %s" % D2)
            ct = Ctx(p, (chh.t, TUd))
            ch3 = ch2 + [ct.H]
            L3 = lambda lab, s_: up(p, lab, s_, ch3)
            Lh = lambda lab, s_: up(p, lab, s_, [chh.H, ct.H])
            tu = ct.get(TUd)
            # the branch ( kihbr )
            MAPQ = dict(MAPK, Q="l")
            KBRC = tinst(k30p.KIHBR_C, MAPQ)
            assert KBRC == "%s e. %s" % (B1_, BXf)
            kbr = kasm.apply(p, ct, "kihbr", tinst(k28k.KIHQ_H, MAPQ), KBRC, {LXK: Lh(lXk, LXK), "%s e. %s" % (IASKa, D2): L3(iD, "%s e. %s" % (IASKa, D2)), HSHa: L3(hsa, HSHa)})
            bx, _ = rw(p, ct, kbr, KBRC, L3(bxe, "%s = %s" % (BXf, BX)), BXf, BX)
            b0e = ct.st("opeq2d", [tu], "%s = %s" % (B0, B1_))
            b0X = ct.st("eqeltrd", [b0e, bx], "%s e. %s" % (B0, BX))
            # the body at d ( kihfag )
            chb = rsp_at(p, ct, "y", B0, BX, lambda y: tsub(CHBy, {"y": y}), L3(g(CHGA), CHGA), b0X)
            mF = {"V": "d", "B": B0, "F": "A"}
            KFC = tinst(k30o.KIHFAG_C, mF)
            assert KFC == "%s = %s" % (KIl(CODR, "d", "s", "U"), REC1("( A ` %s )" % B0))
            fl = k30o.FLDK
            kf = kasm.apply(p, ct, "kihfag", tinst(k30o.KIHFAG_H, mF), KFC,
                            {"d e. %s" % XTl(BKq, NE, "W", "s", "U"): up(p, dXq, "d e. %s" % XTl(BKq, NE, "W", "s", "U"), [cq.H, chh.H, ct.H]),
                             "%s = %s" % (B0, B0): ct.st("eqidd", [], "%s = %s" % (B0, B0)), "%s e. %s" % (B0, BX): b0X, tinst(k30o.CHBY, mF): chb,
                             fl[1]: L3(b["dK"], fl[1]), fl[2]: L3(b["nO"], fl[2]), fl[3]: L3(b["kpD"], fl[3]), fl[4]: L3(b["spk"], fl[4])})
            gr = rsp_at(p, ct, "x", B0, BX, lambda x: "( G \" { %s } ) = %s" % (x, REC1("( A ` %s )" % x)), L3(g(GREC), GREC), b0X)
            dD3 = up(p, dD, "d e. %s" % D2, [cq.H, chh.H, ct.H])
            fvF = ct.st("syl", [dD3, p.st("fvmpt", [p.st("!cong", [], "( g = d -> %s = %s )" % (KIl(CODR, "g", "s", "U"), KIl(CODR, "d", "s", "U"))), p.st("eqid", [], "%s = %s" % (FVC, FVC)),
                                                 p.st("fvex", [], "%s e. _V" % KIl(CODR, "d", "s", "U"))], "( d e. %s -> ( %s ` d ) = %s )" % (D2, FVC, KIl(CODR, "d", "s", "U")))],
                        "( %s ` d ) = %s" % (FVC, KIl(CODR, "d", "s", "U")))
            GA = "( G \" { %s } )" % B1_
            gV = ct.st("syl", [L3(gL, "G e. LW"), p.st("imaexg", [], "( G e. LW -> %s e. _V )" % GA)], "%s e. _V" % GA)
            fvG = ct.st("syl2anc", [Lh(lD, "l e. %s" % D2), gV, p.st("fvmptg", [p.st("!cong", [], "( a = l -> ( G \" { <. K , ( a KTu %s ) >. } ) = %s )" % (NE, GA)), p.st("eqid", [], "%s = %s" % (GQa, GQa))],
                                                                  "( ( l e. %s /\\ %s e. _V ) -> ( %s ` l ) = %s )" % (D2, GA, GQa, GA))], "( %s ` l ) = %s" % (GQa, GA))
            img = ct.st("imaeq2d", [ct.st("sneqd", [ct.st("eqcomd", [b0e], "%s = %s" % (B1_, B0))], "{ %s } = { %s }" % (B1_, B0))], "%s = ( G \" { %s } )" % (GA, B0))
            lhs = ct.st("eqtrd", [fvF, kf], "( %s ` d ) = %s" % (FVC, REC1("( A ` %s )" % B0)))
            rhs = ct.st("eqtrd", [ct.st("eqtrd", [fvG, img], "( %s ` l ) = ( G \" { %s } )" % (GQa, B0)), gr], "( %s ` l ) = %s" % (GQa, REC1("( A ` %s )" % B0)))
            fin = ct.st("eqtr4d", [lhs, rhs], "( %s ` d ) = ( %s ` l )" % (FVC, GQa))
            return p.st("ex", [fin], "( %s -> %s )" % (chh.H, FAGBi("d", "l")))
        return ral_intro(p, cq, "h", "l", XTR, lambda h: FAGBi("d", h), ph)
    ral_intro(p, c, "q", "d", XTL, lambda q: "A. h e. %s %s" % (XTR, FAGBi(q, "h")), pq)
    p.done()


# ------------------------------------------------------------------ kioih
KIOIH_C = "( %s = %s /\\ %s e. LW )" % (WGK, IHVK, IHVK)
CUs = lambda e, F_, r: CUl(e, NE, F_, r, "s", "U")


def gen_kioih():
    import k16d as V
    p = P("kioih", "The right side's induction hypothesis of a recursive field ` K ` of rule ` J ` has, at the rule's valuation, the value of the "
          "recursor's step for that field at the state of the induction hypotheses' valuation.")
    c = Ctx(p, KIOIH_H)
    b = basics(p, c)
    g = c.get
    cod = kasm.apply(p, c, "kiocod", KIOIH_H, KIOCOD_C, {})
    pc = conj_split(KIOCOD_C)
    c1, c2, c3 = c.st("simp1d", [cod], pc[0]), c.st("simp2d", [cod], pc[1]), c.st("simp3d", [cod], pc[2])
    codK = c.st("simp3d", [c1], "%s e. KEx" % CODR)
    rcK, kpR = c.st("simp1d", [c2], "%s e. KEx" % RCq), c.st("simp2d", [c2], KPS(RCq, NE))
    bdr, tq = c.st("simpld", [c3], "%s = %s" % (BD(RCq, NE), CODR)), c.st("simprd", [c3], "%s = %s" % (k30i.IHT("K"), KPLq))
    iD, hsa, ie = ias_facts(p, c)
    r = right_facts(p, c, b)
    kd = kasm.apply(p, c, "kiodag", KIOIH_H, KIODAG_C, {})
    kf = kasm.apply(p, c, "kiofag", KIOIH_H, KIOFAG_C, {})
    sS, sU, sW = b["sS"], b["sU"], b["sW"]
    SU = "( s e. %s /\\ U e. %s )" % (D1, D3)
    su = c.st("jca", [sS, sU], SU)
    # the bodies as functions of the valuation
    fvc = c.st("syl2anc", [su, codK, p.st("kifd", [], "( ( %s /\\ %s e. KEx ) -> %s e. %s )" % (SU, CODR, FVC, FD))], "%s e. %s" % (FVC, FD))
    cd_ = Ctx(p, (c.t, "d e. %s" % D2))
    gL = g("G e. LW")
    FQd = k28k.FQb("d")
    cnl = cd_.st("syl", [up(p, gL, "G e. LW", [c.H, cd_.H]), p.st("kuima", [], "( G e. LW -> ( G \" { <. K , ( d KTu %s ) >. } ) e. LW )" % NE)], "( G \" { <. K , ( d KTu %s ) >. } ) e. LW" % NE)
    cnf = p.st("fmptd", [cnl, p.st("eqid", [], "%s = %s" % (FQd, FQd))], "( %s -> %s : %s --> LW )" % (c.H, FQd, D2))
    cnm = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                         p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FQd, FD, FQd, D2))], "( %s e. %s <-> %s : %s --> LW )" % (FQd, FD, FQd, D2))
    fqd = c.st("mpbird", [cnf, c.st("a1i", [cnm], "( %s e. %s <-> %s : %s --> LW )" % (FQd, FD, FQd, D2))], "%s e. %s" % (FQd, FD))
    cba = p.st("cbvmptv", [p.st("!cong", [], "( d = a -> ( G \" { <. K , ( d KTu %s ) >. } ) = ( G \" { <. K , ( a KTu %s ) >. } ) )" % (NE, NE))], "%s = %s" % (FQd, GQa))
    gqa = c.st("eqeltrrd", [c.st("a1i", [cba], "%s = %s" % (FQd, GQa)), fqd], "%s e. %s" % (GQa, FD))
    # kcutr
    mC = {"S": "s", "T": "U", "F": FVC, "G": GQa, "E": RCq, "N": NE, "Z": IHMK, "R": "W", "V": IASKa}
    KCC = tinst(k30a.KCUTR_C, mC)
    assert KCC == "%s = %s" % (CUs(RCq, FVC, "W"), CUs(IHMK, GQa, IASKa))
    KCH = tinst(k30a.KCUTR_H, mC)
    kc = kasm.apply(p, c, "kcutr", KCH, KCC, {"%s e. %s" % (FVC, FD): fvc, "%s e. %s" % (GQa, FD): gqa, "%s e. KEx" % RCq: rcK, "%s e. _om" % NE: b["nO"], KPS(RCq, NE): kpR,
                                               "%s e. KEx" % IHMK: r["ihK"], KPS(IHMK, NE): r["kpI"], "%s e. %s" % (IASKa, D2): iD, KIODAG_C: kd, KIOFAG_C: kf})
    # the left side through kipl
    FVb = "( g e. %s |-> %s )" % (D2, KIl(BD(RCq, NE), "g", "s", "U"))
    PLB = lambda e, r_: "( %s -> %s = %s )" % (KPS(e, NE), KIl("( ( KPl ` %s ) ` %s )" % (e, NE), r_, "s", "U"), CUl(e, NE, "( g e. %s |-> %s )" % (D2, KIl(BD(e, NE), "g", "s", "U")), r_, "s", "U"))
    k1 = V.ral2_inst(p, c, "kipl", NE, b["nO"], SU, su, "KEx", D2, PLB, RCq, rcK, "W", sW)
    k2 = c.st("mpd", [kpR, k1], "%s = %s" % (KIl(KPLq, "W", "s", "U"), CUs(RCq, FVb, "W")))
    k3 = c.st("syl", [bdr, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BD(RCq, NE), CODR, CUs(RCq, FVb, "W"), CUs(RCq, FVC, "W")))], "%s = %s" % (CUs(RCq, FVb, "W"), CUs(RCq, FVC, "W")))
    k0 = c.st("syl", [tq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (k30i.IHT("K"), KPLq, WGK, KIl(KPLq, "W", "s", "U")))], "%s = %s" % (WGK, KIl(KPLq, "W", "s", "U")))
    lft = c.st("eqtrd", [c.st("eqtrd", [k0, k2], "%s = %s" % (WGK, CUs(RCq, FVb, "W"))), k3], "%s = %s" % (WGK, CUs(RCq, FVC, "W")))
    # the right side: the recursor's step's value
    RRd_ = RRK
    IHe = k28a.IHd("D", "J", "K", RRK)
    NYh = trep(H.NY("J", "K", "RRX", "m'"), "RRX", RRK)
    assert NYh == NYmr
    REST = "<. %s , <. s , <. %s , U >. >. >." % (GQ, IASK)
    assert IHVK == "( ( KCu ` %s ) ` <. %s , %s >. )" % (IHe, NYh, REST)
    jV = c.st("elexd", [b["sJ"]], "J e. _V")
    kV = c.st("elexd", [b["sK"]], "K e. _V")
    ihd = c.st("syl2anc", [c.st("jca", [b["sD"], jV], "( D e. _V /\\ J e. _V )"), c.st("jca", [kV, c.st("a1i", [p.st("fvex", [], "%s e. _V" % RRK)], "%s e. _V" % RRK)], "( K e. _V /\\ %s e. _V )" % RRK),
                           p.st("kihval", [], "( ( ( D e. _V /\\ J e. _V ) /\\ ( K e. _V /\\ %s e. _V ) ) -> %s = %s )" % (RRK, IHe, IHMK))], "%s = %s" % (IHe, IHMK))
    V1 = "( ( KCu ` %s ) ` <. %s , %s >. )" % (IHMK, NYh, REST)
    r1 = c.st("syl", [ihd, p.st("!cong", [], "( %s = %s -> %s = %s )" % (IHe, IHMK, IHVK, V1))], "%s = %s" % (IHVK, V1))
    V2 = "( ( KCu ` %s ) ` <. %s , %s >. )" % (IHMK, NE, REST)
    r2 = c.st("fveq2d", [c.st("opeq1d", [r["nye"]], "<. %s , %s >. = <. %s , %s >." % (NYh, REST, NE, REST))], "%s = %s" % (V1, V2))
    cbq = p.st("cbvmptv", [p.st("!cong", [], "( q = a -> ( G \" { <. K , ( q KTu %s ) >. } ) = ( G \" { <. K , ( a KTu %s ) >. } ) )" % (NE, NE))], "%s = %s" % (GQ, GQa))
    V3 = CUs(IHMK, GQa, IASK)
    assert V2 == CUs(IHMK, GQ, IASK)
    r3 = c.st("syl", [c.st("a1i", [cbq], "%s = %s" % (GQ, GQa)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (GQ, GQa, V2, V3))], "%s = %s" % (V2, V3))
    V4 = CUs(IHMK, GQa, IASKa)
    r4 = c.st("syl", [ie, p.st("!cong", [], "( %s = %s -> %s = %s )" % (IASK, IASKa, V3, V4))], "%s = %s" % (V3, V4))
    rgt = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [r1, r2], "%s = %s" % (IHVK, V2)), r3], "%s = %s" % (IHVK, V3)), r4], "%s = %s" % (IHVK, V4))
    eqf = c.st("eqtr4d", [c.st("eqtrd", [lft, kc], "%s = %s" % (WGK, V4)), rgt], "%s = %s" % (WGK, IHVK))
    # in LW ( kculw )
    CLb = lambda e, r_: "( %s -> %s e. LW )" % (KPS(e, NE), CUl(e, NE, FVC, r_, "s", "U"))
    sfd = c.st("jca", [su, fvc], "( %s /\\ %s e. %s )" % (SU, FVC, FD))
    cl0 = c.st("sylc", [b["nO"], sfd, p.st("kculw", [], "( %s e. _om -> ( ( %s /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NE, SU, FVC, FD, D2, CLb("e", "r")))],
               "A. e e. KEx A. r e. %s %s" % (D2, CLb("e", "r")))
    cl1 = rsp_at(p, c, "e", RCq, "KEx", lambda e: "A. r e. %s %s" % (D2, CLb(e, "r")), cl0, rcK)
    cl2 = rsp_at(p, c, "r", "W", D2, lambda r_: CLb(RCq, r_), cl1, sW)
    lw = c.st("mpd", [kpR, cl2], "%s e. LW" % CUs(RCq, FVC, "W"))
    lw2 = c.st("eqeltrrd", [c.st("eqtr3d", [lft, eqf], "%s = %s" % (CUs(RCq, FVC, "W"), IHVK)), lw], "%s e. LW" % IHVK)
    c.st("jca", [eqf, lw2], KIOIH_C)
    p.done()


if __name__ == "__main__":
    gen_kdagrc()
    gen_kiocod()
    gen_kiodag()
    gen_kiofag()
    gen_kioih()
    open("k30q.msrc", "w").write("\n".join(kh.L) + "\n")
