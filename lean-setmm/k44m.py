#!/usr/bin/env python3
"""Step 4c, M5 (k44, thirteenth part): ` kmihfag ` (k30o's ` kihfag ` for a
mutual block): the body of the right side's induction hypothesis of a
recursive field ` K ` of constructor ` J ` at a valuation ` V ` of its binders
is the W recursion at the child ` ( F ` B ) ` of the constructor's tree at
the branch ` B ` with ` V ` 's tuple.  The recursor called there is the one
of the field's target former, named ` E ` here (hypothesis
` ( KTg ` ... ) = E ` ): the child's facts ( ` kmcbtree ` 's , stated at the
branch's target former) are moved to ` E ` , and ` kmiozz ` , ` kmvrbap ` ,
` kmvrbtr ` , ` kmhhg ` are used at ` E ` with the maps ` MTF ` , ` MNRF ` .
Writes k44m.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, FD, KPS, rw, up, trep
from k13c import AW, ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, LIFT, INSL, SPA, PARt
from k16c import XTl, KIl
from k16d import elnn_l, fvmpt_at, kiba_inst, xtshr_g
from k24a import KSB, ONE
from k41h import Pp, NF, Mm, USp, Fs
from k41e import Qq, NN, As, NFM
from k41f import NRm as NR, RTGm, KMRTGSH_H
from k41g import MTF, MNRF
from k40a import MLB as LB, MCY, MPAR
from k40b import UTD3
from k44f import KLO, sg_d1m
import k42h
import k43b
import k43c
import k43d
import k43g
import k44c
import k44e
import k44g
import k44l
from k30e import kawext_at, rsp_self
from karith import Arith

fJ = Fs("J")
SG = k43b.SG
SGj = k44l.SGj
TBm = lambda x: tinst(x, {"H": MTF, "G": MNRF})
RTG2 = TBm(RTGm)
assert RTG2 == k43d.RTG2
SPM = "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
MNF = "( %s +o %s )" % (Mm, NF)
SBK = KSB(fJ, "K")
DMK = k42h.dmK("K")
NE = "( KNy ` %s )" % DMK
assert NE == k42h.NYK("K")
B1 = k42h.BK("K")
assert B1 == BD(DMK, NE)
TGK = k42h.TGk("K")
TGB = k43g.TGy("B")
EF = lambda x: trep(x, TGB, "E")
MAPE = {"E": DMK}
BKq = tsub(k44l.BKq, MAPE)
RBq = tsub(k44l.RBq, MAPE)
IOq = tsub(k44l.IOq, MAPE)
XTU = tsub(k44l.XTU, MAPE)
FVZ, PRM = k44l.FVZ, k44l.PRM
VT = "( V KTu %s )" % NE
CB = BD(BKq, NE)
HDK = k44e.HD("R", "( %s +o %s )" % (NE, fJ))
FLD = "( ( KBa ` <. <. (/) , ( %s +o %s ) >. , %s >. ) ` (/) )" % (NE, KSB(fJ, "suc K"), NE)
CODR = "<. 3o , <. ( ( KRs ` %s ) ` <. %s , %s >. ) , %s >. >." % (CB, Qq, HDK, FLD)
# the constructor's tree's facts at S := SG , z := Z , moved to the target former E
TT = k44c.kmcbtree_terms()
SUBZ = {"S": SG, "z": "Z"}
CHBY0 = tinst(TT["CHB"]("F", "B"), SUBZ)
CHBY = EF(CHBY0)
BX = tinst(TT["BX"], SUBZ)
E0 = tinst(TT["E0"], SUBZ)
assert E0 == k43b.PR
CHY = EF(tinst(TT["CH"]("B"), SUBZ))
WyY = EF(tinst(tsub(k43g.Wy_, {"y": "B"}), SUBZ))
SHZ = tinst(k43g.SHv, SUBZ)
LABZ = tinst(k43g.LABz, SUBZ)
FIhZ = tinst(k43g.FIth("E"), {"S": SG})
KCH2 = trep(k43g.KCHCB_C, k43g.FIt(k43g.TGy("y")), k43g.FIth(k43g.TGy("y")))
KCHY = EF(tinst(tsub(KCH2, {"y": "B"}), SUBZ))
CYW = MCY("D", SG, "T", WyY, "E")
assert CHBY == "( %s /\\ ( F ` B ) e. %s /\\ ( -. %s -> ( F ` B ) = %s ) )" % (KCHY, CYW, E0, CHY), CHBY[:200]
assert CYW == k43b.CYf(WyY)
PARE = MPAR("D", WyY, "E")
assert PARE == PARt(WyY, Qq)
SPKE = trep(k42h.SPKb("K"), TGK, "E")
VPH = tsub(k44g.VP, {"V": "H"})
FIBz = tinst(k43g.FIt("E"), {"S": SG})
assert FIBz == k43c.FIB
FIBb = FIBz[len("( z e. %s |-> " % D2):-2]
FIBhb = FIhZ[len("( h e. %s |-> " % D2):-2]
# the W recursion with the rule's parameters, motives and minor premises
REC1 = lambda w: trep(trep(k43b.RECz(w), k43b.HH, "H"), k43b.PZ, SHZ)
assert "z'" not in REC1("W").split()
# hypotheses
VRD0 = tuple(l for l in leaves(k43b.VRDb_H) if not l.startswith("z' e. "))
assert len(VRD0) == len(leaves(k43b.VRDb_H)) - 1
SEM = ("T e. %s" % D3,) + tuple(leaves(k43b.SEMm))
EXTRA = tuple(l for l in leaves(TBm(KMRTGSH_H)) if l not in VRD0 and l not in SEM) + (k43c.VALm, "%s e. %s" % (k43c.FIB, FD), "R e. _om", k44e.URb, "J e. %s" % Mm, "%s e. KEx" % RTG2, KPS(RTG2, NR))
WSH = "A. v e. _om ( W ` ( %s +o v ) ) = ( H ` v )" % fJ
RULE = ("W e. %s" % D2, WSH, "H e. %s" % XTl(RTG2, SPM, R0, "s", "U"), "Z e. %s" % D2, FVZ, PRM)
FLDK = ("K e. %s" % fJ, "%s e. KEx" % DMK, "%s e. _om" % NE, KPS(DMK, NE), SPKE, "%s = E" % TGK)
BRY = ("V e. %s" % XTl(BKq, NE, "W", "s", "U"), "B = <. K , %s >." % VT, "B e. %s" % BX, "%s e. %s" % (LABZ, LB("D", SG, "T", SHZ)), CHBY0)
for _x in ("V", "W", "H", "Z", "B", "F", "K", "R"):
    for _l in VRD0 + SEM + EXTRA:
        assert " %s " % _x not in " %s " % _l or (_x, _l) in (("R", "R e. _om"), ("R", k44e.URb)), (_x, _l[:100])


def conj_split(s):
    """the parts of a top-level conjunction ( A /\\ B ) or ( A /\\ B /\\ C )"""
    t = s.split()
    assert t[0] == "(" and t[-1] == ")"
    parts, cur, d = [], [], 0
    for tk in t[1:-1]:
        if tk in ("(", "<.", "{"):
            d += 1
        elif tk in (")", ">.", "}"):
            d -= 1
        if tk == "/\\" and d == 0:
            parts.append(" ".join(cur))
            cur = []
        else:
            cur.append(tk)
    parts.append(" ".join(cur))
    return parts


def xtshr_b(p, c, E, El, N, Nl, kps, R, Rl, X, Xl, s, sl, t, tl, bv="b"):
    """k16d's xtshr_g with the bound variable bv"""
    for x in (E, N, R, X, s, t):
        assert bv not in x.split(), x[:80]
    concl = "( %s e. %s /\\ A. %s e. _om ( %s ` ( %s +o %s ) ) = ( %s ` %s ) )" % (X, D2, bv, X, N, bv, R, bv)
    H1 = "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (s, D1, R, D2, t, D3, E, N, KPS(E, N))
    k = p.st("kxtshr", [], "( ( %s /\\ %s e. %s ) -> %s )" % (H1, X, XTl(E, N, R, s, t), concl))
    a = c.st("jca", [c.st("3jca", [sl, Rl, tl], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (s, D1, R, D2, t, D3)), c.st("3jca", [El, Nl, kps], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N)))], H1)
    return c.st("syl2anc", [a, Xl, k], concl)


def grp(xs):
    xs = list(xs)
    if len(xs) <= 3:
        return tuple(xs) if len(xs) > 1 else xs[0]
    k = (len(xs) + 2) // 3
    return tuple(grp(xs[i:i + k]) for i in range(0, len(xs), k))


KIHFAG_H = (grp(VRD0 + SEM), grp(EXTRA + RULE), grp(FLDK + BRY))
KIHFAG_C = "%s = %s" % (KIl(CODR, "V", "s", "U"), REC1("( F ` B )"))


def gen_kmihfag():
    from k43b import GC, GCo, g3_from_gc, VRDb_H
    from k41h import Cs
    from k41a import Bs
    from k40a import MVQ as VQ, MUT as UT
    from k40c import G3, KVQXT_H, g3_at
    from k40f import KVYXT_H, KVYXT_C
    from k24m import KPVPOS_H, KPVPOS_C
    from k44d import KVRBTR_H, KVRBTR_C
    from k44g import KIOZZ_H, KIOZZ_C
    from k30j import KBKG_H, KBKG_C, NPIn
    from k44k import KHHG_H, KHHG_C, ZG as k30l_ZG
    from k30m import KIAGLL_H, KIAGLL_C
    from k44l import KIHRB_H, KIHRB_C, SHk
    from k44e import KVRBAP_H, KVRBAP_C
    p = P("kmihfag", "The body of the right side's induction hypothesis of a recursive field of a constructor of a mutual block, at a valuation of its binders, is the W recursion at the "
          "constructor's tree's child at the branch with that valuation's tuple.")
    c = Ctx(p, KIHFAG_H)
    g = c.get
    sS, sT, sU, sD = g("s e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V")
    sP, sQ, sM, sN = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("%s e. _om" % NF)
    sW, wsh, sH, sZ = g("W e. %s" % D2), g(WSH), g("H e. %s" % XTl(RTG2, SPM, R0, "s", "U")), g("Z e. %s" % D2)
    fvz, prm = g(FVZ), g(PRM)
    kF, dK, nO, kpD, spk = g("K e. %s" % fJ), g("%s e. KEx" % DMK), g("%s e. _om" % NE), g(KPS(DMK, NE)), g(SPKE)
    vX, bEq, bB, lL, chb0 = [g(x) for x in BRY]
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    sgd = sg_d1m(p, c, sS)
    ejc = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> ( ( KEv ` ( %s ` j ) ) ` s ) = ( ( KEv ` ( %s ` j' ) ) ` s ) )" % (USp, USp))], "%s = %s" % (SGj, SG))
    ej = c.st("a1i", [ejc], "%s = %s" % (SGj, SG))
    jM, gc = g("J e. %s" % Mm), g(GC)
    gcj = rsp_at(p, c, "j'", "J", Mm, GCo, gc, jM)
    sF = c.st("simprd", [c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs("J"), fJ))], "%s e. _om" % fJ)
    sJ = elnn_l(p, c, "J", jM, Mm, sM)
    sK = elnn_l(p, c, "K", kF, fJ, sF)
    g3 = g3_from_gc(p, c, gc)
    utD = g(UTD3)
    NN_ = "( %s +o %s )" % (Pp, Qq)
    A0 = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM, NF: sN, fJ: sF, NE: nO})
    nnO = A0.mem(NN_)
    # ---- the branch's components
    kV = c.st("elexd", [sK], "K e. _V")
    tV = c.st("a1i", [p.st("ovex", [], "%s e. _V" % VT)], "%s e. _V" % VT)
    b1 = c.st("eqtrd", [c.st("fveq2d", [bEq], "( 1st ` B ) = ( 1st ` <. K , %s >. )" % VT),
                        c.st("syl2anc", [kV, tV, p.st("op1stg", [], "( ( K e. _V /\\ %s e. _V ) -> ( 1st ` <. K , %s >. ) = K )" % (VT, VT))], "( 1st ` <. K , %s >. ) = K" % VT)], "( 1st ` B ) = K")
    b2 = c.st("eqtrd", [c.st("fveq2d", [bEq], "( 2nd ` B ) = ( 2nd ` <. K , %s >. )" % VT),
                        c.st("syl2anc", [kV, tV, p.st("op2ndg", [], "( ( K e. _V /\\ %s e. _V ) -> ( 2nd ` <. K , %s >. ) = %s )" % (VT, VT, VT))], "( 2nd ` <. K , %s >. ) = %s" % (VT, VT))], "( 2nd ` B ) = %s" % VT)
    tgb = c.st("eqtrd", [c.st("syl", [b1, p.st("!cong", [], "( ( 1st ` B ) = K -> %s = %s )" % (TGB, TGK))], "%s = %s" % (TGB, TGK)), g("%s = E" % TGK)], "%s = E" % TGB)
    chb, CHB1 = rw(p, c, chb0, CHBY0, tgb, TGB, "E")
    assert CHB1 == CHBY
    TUZ = LABZ[len("<. J , "):-len(" >.")]
    l1 = c.st("syl2anc", [c.st("elexd", [sJ], "J e. _V"), c.st("a1i", [p.st("ovex", [], "%s e. _V" % TUZ)], "%s e. _V" % TUZ),
                          p.st("op1stg", [], "( ( J e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = J )" % (TUZ, LABZ))], "( 1st ` %s ) = J" % LABZ)
    # ---- the read-back valuation ( kihrb )
    kr = kasm.apply(p, c, "kmihrb", tinst(KIHRB_H, MAPE), tsub(KIHRB_C, MAPE), {"%s e. _om" % fJ: sF})
    rbX = c.st("simp1d", [kr], "%s e. %s" % (RBq, XTU))
    io = c.st("simp2d", [kr], "%s = %s" % (IOq, RBq))
    SHkZ = tsub(SHk, MAPE)
    shkD = c.st("syl2anc", [sZ, c.st("simpld", [c.st("syl2anc", [sF, kF, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (fJ, fJ, SBK, SBK, fJ))],
                                                      "( %s e. _om /\\ ( K +o %s ) = %s )" % (SBK, SBK, fJ))], "%s e. _om" % SBK),
                            p.st("kshncl", [], "( ( Z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, SBK, SHkZ, D2))], "%s e. %s" % (SHkZ, D2))
    rbD = c.st("simpld", [xtshr_g(p, c, DMK, dK, NE, nO, kpD, SHkZ, shkD, RBq, rbX, SG, sgd, "U", sU)], "%s e. %s" % (RBq, D2))
    # ---- the child's index valuation
    kch = c.st("simp1d", [chb], KCHY)
    fyC = c.st("simp2d", [chb], "( F ` B ) e. %s" % CYW)
    fyE = c.st("simp3d", [chb], "( -. %s -> ( F ` B ) = %s )" % (E0, CHY))
    KC0 = conj_split(KCHY)[0]
    assert conj_split(KC0) == ["%s e. %s" % (WyY, XTl(As, NN, R0, SG, "T")), "%s e. ( %s ` %s )" % (CHY, FIhZ, WyY), "%s e. %s" % (WyY, D2)]
    kcp = c.st("simpld", [kch], KC0)
    wX = c.st("simp1d", [kcp], "%s e. %s" % (WyY, XTl(As, NN, R0, SG, "T")))
    chF = c.st("simp2d", [kcp], "%s e. ( %s ` %s )" % (CHY, FIhZ, WyY))
    kR = c.st("simprd", [kch], conj_split(KCHY)[1])
    pW = c.st("simpld", [kR], "%s = %s" % (PARE, SHZ))
    # ---- the child's index valuation at the read-back valuation
    Wy1 = trep(WyY, "( 1st ` B )", "K")
    Wy2 = trep(Wy1, "( 2nd ` B )", VT)
    Wy3 = trep(Wy2, IOq, RBq)
    e1 = c.st("syl", [b1, p.st("!cong", [], "( ( 1st ` B ) = K -> %s = %s )" % (WyY, Wy1))], "%s = %s" % (WyY, Wy1))
    e2 = c.st("syl", [b2, p.st("!cong", [], "( ( 2nd ` B ) = %s -> %s = %s )" % (VT, Wy1, Wy2))], "%s = %s" % (Wy1, Wy2))
    e3 = c.st("syl", [io, p.st("!cong", [], "( %s = %s -> %s = %s )" % (IOq, RBq, Wy2, Wy3))], "%s = %s" % (Wy2, Wy3))
    eW = c.st("eqtrd", [c.st("eqtrd", [e1, e2], "%s = %s" % (WyY, Wy2)), e3], "%s = %s" % (WyY, Wy3))
    Gy = "( c' e. _om |-> ( %s KAg ( KSb ` <. %s , suc c' >. ) ) )" % (B1, NN)
    KPV = "( KPv ` <. %s , <. ( k e. _om |-> if ( ( %s ` k ) e. KEx , ( ( KI ` ( %s ` k ) ) ` <. %s , <. %s , T >. >. ) , (/) ) ) , %s >. >. )" % (R0, Gy, Gy, SG, RBq, NN)
    assert Wy3 == KPV, (Wy3[:300], KPV[:300])
    b1K = c.st("syl3anc", [dK, nO, kpD, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (DMK, NE, KPS(DMK, NE), B1))], "%s e. KEx" % B1)
    sp1 = conj_split(conj_split(SPKE)[0])[0]
    spH = c.st("simpld", [c.st("simpld", [spk], conj_split(SPKE)[0])], sp1)
    NMK = conj_split(conj_split(SPKE)[1])[1]
    nmk = c.st("simprd", [c.st("simprd", [spk], conj_split(SPKE)[1])], NMK)
    SHG = "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( %s ` k ) )" % (NN, NN, NN, B1, Gy)
    shg = c.st("syl", [nnO, p.st("kgsh", [], "( %s e. _om -> %s )" % (NN, SHG))], SHG)
    GKX = "A. k e. %s ( %s ` k ) e. KEx" % (NN, Gy)
    gkx = c.st("syl3anc", [b1K, nnO, spH, p.st("kgkx", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (B1, NN, sp1, GKX))], GKX)
    gyV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % Gy)], "%s e. _V" % Gy)
    AGK = "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (B1, NN, NN, B1)
    agk = c.st("simprd", [c.st("syl3anc", [b1K, nnO, spH, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (B1, NN, sp1, AGK))], AGK)], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, B1))
    qss = c.st("syl2anc", [sQ, sP, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))
    # kiagll : the call's index arguments through the lifts
    KN = "( K +o %s )" % NE
    knO = c.st("syl2anc", [sK, nO, p.st("nnacl", [], "( ( K e. _om /\\ %s e. _om ) -> %s e. _om )" % (NE, KN))], "%s e. _om" % KN)
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    sm1 = A0.mem(NFM)
    ksb = c.st("syl2anc", [sF, kF, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (fJ, fJ, SBK, SBK, fJ))], "( %s e. _om /\\ ( K +o %s ) = %s )" % (SBK, SBK, fJ))
    sB, kbf = c.st("simpld", [ksb], "%s e. _om" % SBK), c.st("simprd", [ksb], "( K +o %s ) = %s" % (SBK, fJ))
    # kbkg : the binders and the body of the induction hypothesis's telescope
    mB = {"X": DMK, "G": USp, "A": NFM, "K": "K", "L": SBK}
    KBC = tsub(KBKG_C, mB)
    kbg = kasm.apply(p, c, "kbkg", tinst(KBKG_H, mB), KBC, {"%s e. %s" % (USp, KLO): us, "%s e. _om" % NFM: sm1, "K e. _om": sK, "%s e. _om" % SBK: sB})
    NX = NPIn(DMK)
    pk = conj_split(KBC)
    nyx = c.st("simpld", [c.st("simp1d", [kbg], pk[0])], "%s = %s" % (NE, NX))
    nxe = c.st("eqcomd", [nyx], "%s = %s" % (NX, NE))
    k2 = c.st("simp2d", [kbg], pk[1])
    bkK = c.st("simpld", [k2], "%s e. KEx" % BKq)
    kpB, _ = rw(p, c, c.st("simprd", [k2], KPS(BKq, NX)), KPS(BKq, NX), nxe, NX, NE)
    bd0 = c.st("simp3d", [kbg], pk[2])
    bdq, BDQ = rw(p, c, bd0, pk[2], nxe, NX, NE)
    from k30j import BDG
    import k30m
    EE = trep(tsub(BDG, mB), NX, NE)
    assert BDQ == "%s = %s" % (CB, EE)
    vsh = xtshr_g(p, c, BKq, bkK, NE, nO, kpB, "W", sW, "V", vX, "s", sS, "U", sU)
    vD = c.st("simpld", [vsh], "V e. %s" % D2)
    VSH = "A. v e. _om ( V ` ( %s +o v ) ) = ( W ` v )" % NE
    vs = c.st("simprd", [vsh], VSH)
    # kiagll
    mA = {"S": "s", "T": "U", "R": "V", "X": B1, "O": Qq, "G": USp, "A": NFM, "C": KN, "L": SBK, "N": NE}
    KAC = tsub(KIAGLL_C, mA)
    spQ = c.st("mpd", [spH, c.st("syl", [qss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Qq, NN, sp1, SPA(B1, Qq)))], "( %s -> %s )" % (sp1, SPA(B1, Qq)))], SPA(B1, Qq))
    assert sp1 == SPA(B1, NN)
    kag = kasm.apply(p, c, "kiagll", tinst(KIAGLL_H, mA), KAC, {"V e. %s" % D2: vD, "%s e. KEx" % B1: b1K, SPA(B1, Qq): spQ, "%s e. %s" % (USp, KLO): us,
                                                                  "%s e. _om" % NFM: sm1, "%s e. _om" % KN: knO, "%s e. _om" % SBK: sB})
    pa = conj_split(KAC)
    assert tsub(k30m.EE, mA) == EE
    assert pa[0] == "( %s e. KEx /\\ %s )" % (EE, SPA(EE, Qq)), pa[0][:200]
    eeK = c.st("simpld", [c.st("simpld", [kag], pa[0])], "%s e. KEx" % EE)
    spE = c.st("simprd", [c.st("simpld", [kag], pa[0])], SPA(EE, Qq))
    cbK, _ = rw(p, c, eeK, "%s e. KEx" % EE, c.st("eqcomd", [bdq], "%s = %s" % (EE, CB)), EE, CB)
    spC, _ = rw(p, c, spE, SPA(EE, Qq), c.st("eqcomd", [bdq], "%s = %s" % (EE, CB)), EE, CB)
    agA = c.st("simprd", [kag], pa[1])
    import k30m
    AGBm = lambda o: tsub(k30m.AGB(o), mA)
    # the index values: the call's index arguments' values are the child's index valuation's entries
    XTI = lambda o: "%s = ( %s ` %s )" % (KIl("( %s KAg %s )" % (CB, o), "V", "s", "U"), WyY, o)

    def pix(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        dQ = c2.get("d e. %s" % Qq)
        dN = c2.st("sseldd", [L(qss, "%s C_ %s" % (Qq, NN)), dQ], "d e. %s" % NN)
        w1 = c2.st("fveq1d", [L(eW, "%s = %s" % (WyY, Wy3))], "( %s ` d ) = ( %s ` d )" % (WyY, Wy3))
        mP = {"S": SG, "R": RBq, "T": "T", "N": NN, "G": Gy, "B": B1, "C": "d"}
        KPC = tsub(KPVPOS_C, mP)
        assert KPC == "( %s ` d ) = %s" % (Wy3, KIl("( %s KAg d )" % B1, RBq, SG, "T")), KPC[:200]
        kp = kasm.apply(p, c2, "kpvpos", tinst(KPVPOS_H, mP), KPC, {"%s e. %s" % (SG, D1): L(sgd, "%s e. %s" % (SG, D1)), "%s e. %s" % (RBq, D2): L(rbD, "%s e. %s" % (RBq, D2)),
                                                                   "%s e. _om" % NN: L(nnO, "%s e. _om" % NN), "%s e. _V" % Gy: L(gyV, "%s e. _V" % Gy), SHG: L(shg, SHG), GKX: L(gkx, GKX), "d e. %s" % NN: dN})
        ZB = "( %s KAg d )" % B1
        zK = rsp_at(p, c2, "o", "d", NN, lambda o: "( %s KAg %s ) e. KEx" % (B1, o), L(agk, "A. o e. %s ( %s KAg o ) e. KEx" % (NN, B1)), dN)
        nmd = rsp_at(p, c2, "o", "d", NN, lambda o: "( ( KNm ` ( %s KAg %s ) ) ` Y ) = 1o" % (B1, o), L(nmk, NMK), dN)
        KM = "( ( ( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ A. o e. Y ( T ` o ) = ( U ` o ) ) ) -> %s = %s )" % (
            ZB, ZB, SG, D1, RBq, D2, D3, D3, KIl(ZB, RBq, SG, "T"), KIl(ZB, RBq, SG, "U"))
        km = c2.st("syl3anc", [c2.st("3jca", [zK, c2.get("Y e. ~P _om"), nmd], "( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o )" % (ZB, ZB)),
                               c2.st("jca", [L(sgd, "%s e. %s" % (SG, D1)), L(rbD, "%s e. %s" % (RBq, D2))], "( %s e. %s /\\ %s e. %s )" % (SG, D1, RBq, D2)),
                               c2.st("jca", [c2.st("jca", [c2.get("T e. %s" % D3), c2.get("U e. %s" % D3)], "( T e. %s /\\ U e. %s )" % (D3, D3)), c2.get("A. o e. Y ( T ` o ) = ( U ` o )")],
                                     "( ( T e. %s /\\ U e. %s ) /\\ A. o e. Y ( T ` o ) = ( U ` o ) )" % (D3, D3)),
                               p.st("kinmo", [], KM)], "%s = %s" % (KIl(ZB, RBq, SG, "T"), KIl(ZB, RBq, SG, "U")))
        ka0 = rsp_at(p, c2, "o", "d", Qq, AGBm, L(agA, "A. o e. %s %s" % (Qq, AGBm("o"))), dQ)
        ka = c2.st("simprd", [ka0], "%s = %s" % (KIl("( %s KAg d )" % EE, "V", "s", "U"), KIl(ZB, RBq, SGj, "U")))
        ka2, KA2 = rw(p, c2, ka, "%s = %s" % (KIl("( %s KAg d )" % EE, "V", "s", "U"), KIl(ZB, RBq, SGj, "U")), L(ej, "%s = %s" % (SGj, SG)), SGj, SG)
        ka3, KA3 = rw(p, c2, ka2, KA2, c2.st("eqcomd", [L(bdq, "%s = %s" % (CB, EE))], "%s = %s" % (EE, CB)), EE, CB)
        return c2.st("eqtr4d", [ka3, c2.st("eqtrd", [c2.st("eqtrd", [w1, kp], "( %s ` d ) = %s" % (WyY, KIl(ZB, RBq, SG, "T"))), km], "( %s ` d ) = %s" % (WyY, KIl(ZB, RBq, SG, "U")))], XTI("d"))
    ixv = ral_intro(p, c, "o", "d", Qq, XTI, pix)
    # the field applied to V 's values is the child's value
    NK = "( %s +o %s )" % (NE, KSB(fJ, "suc K"))
    MINK = "<. (/) , %s >." % NK
    BODK = lambda i_, r_: "%s = %s" % (KIl("( ( KBa ` <. %s , %s >. ) ` %s )" % (MINK, NE, i_), r_, "s", "U"), AW(KIl(MINK, r_, "s", "U"), NE, "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (r_, i_)))
    kb0 = p.st("kiba", [p.st("opex", [], "%s e. _V" % MINK)], "( %s e. _om -> ( ( s e. %s /\\ U e. %s ) -> A. i e. _om A. r e. %s %s ) )" % (NE, D1, D3, D2, BODK("i", "r")))
    kb1 = c.st("sylc", [nO, c.st("jca", [sS, sU], "( s e. %s /\\ U e. %s )" % (D1, D3)), kb0], "A. i e. _om A. r e. %s %s" % (D2, BODK("i", "r")))
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    kb2 = c.st("sylc", [c.st("jca", [z0, vD], "( (/) e. _om /\\ V e. %s )" % D2), kb1,
                        p.st("rspc2v", [p.st("!cong", [], "( i = (/) -> ( %s <-> %s ) )" % (BODK("i", "r"), BODK("(/)", "r"))), p.st("!cong", [], "( r = V -> ( %s <-> %s ) )" % (BODK("(/)", "r"), BODK("(/)", "V")))],
                             "( ( (/) e. _om /\\ V e. %s ) -> ( A. i e. _om A. r e. %s %s -> %s ) )" % (D2, D2, BODK("i", "r"), BODK("(/)", "V")))], BODK("(/)", "V"))
    assert KIl("( ( KBa ` <. %s , %s >. ) ` (/) )" % (MINK, NE), "V", "s", "U") == KIl(FLD, "V", "s", "U")
    SVU = "( s e. %s /\\ V e. %s /\\ U e. %s )" % (D1, D2, D3)
    kbt = c.st("syl", [c.st("3jca", [sS, vD, sU], SVU), p.st("kibt", [p.st("ovex", [], "%s e. _V" % NK)], "( %s -> %s = ( V ` %s ) )" % (SVU, KIl(MINK, "V", "s", "U"), NK))],
               "%s = ( V ` %s )" % (KIl(MINK, "V", "s", "U"), NK))
    sbr = c.st("simpld", [c.st("syl2anc", [sF, kF, p.st("ksbreg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = K ) )" % (fJ, fJ, KSB(fJ, "suc K"), fJ, fJ, KSB(fJ, "suc K")))],
                                     "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = K )" % (KSB(fJ, "suc K"), fJ, fJ, KSB(fJ, "suc K")))], "%s e. %s" % (KSB(fJ, "suc K"), fJ))
    SBO = KSB(fJ, "suc K")
    vk = rsp_at(p, c, "v", SBO, "_om", lambda v: "( V ` ( %s +o %s ) ) = ( W ` %s )" % (NE, v, v), vs, elnn_l(p, c, SBO, sbr, fJ, sF))
    wz = rsp_at(p, c, "o", SBO, fJ, lambda o: "( Z ` %s ) = ( W ` %s )" % (o, o), fvz, sbr)
    vz = c.st("eqtr4d", [vk, wz], "( V ` %s ) = ( Z ` %s )" % (NK, SBO))
    Y0V = "( w e. _om |-> ( V ` ( (/) +o w ) ) )"
    AZ = "( Z ` %s )" % SBO
    fl1 = c.st("eqtrd", [kb2, c.st("fveq2d", [c.st("opeq1d", [c.st("eqtrd", [kbt, vz], "%s = %s" % (KIl(MINK, "V", "s", "U"), AZ))],
                                                          "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (KIl(MINK, "V", "s", "U"), NE, Y0V, AZ, NE, Y0V))],
                                         "%s = %s" % (AW(KIl(MINK, "V", "s", "U"), NE, Y0V), AW(AZ, NE, Y0V)))], "%s = %s" % (KIl(FLD, "V", "s", "U"), AW(AZ, NE, Y0V)))
    # the child's value: VY at the branch has V 's tuple ( kvyxt , kvqxt )
    # kvyxt and kvqxt forbid v in the parameters' valuation and the label: rename their bound variable
    SHZw = SHZ.replace("( v e. _om |-> ( Z ` ( %s +o v ) ) )" % fJ, "( w e. _om |-> ( Z ` ( %s +o w ) ) )" % fJ)
    assert SHZw != SHZ and " v " not in " %s " % SHZw
    MLv = LABZ[len("<. J , ( "):-len(" KTu %s ) >." % fJ)]
    assert LABZ == "<. J , ( %s KTu %s ) >." % (MLv, fJ) and MLv.startswith("( v e. _om |-> ")
    MLw = tsub(MLv, {"v": "w"})
    LABZw = "<. J , ( %s KTu %s ) >." % (MLw, fJ)
    assert " v " not in " %s " % LABZw
    esh = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = w -> ( Z ` ( %s +o v ) ) = ( Z ` ( %s +o w ) ) )" % (fJ, fJ))], "%s = %s" % (SHZ, SHZw))], "%s = %s" % (SHZ, SHZw))
    MBv, MBw = MLv[len("( v e. _om |-> "):-2], MLw[len("( w e. _om |-> "):-2]
    eml = p.st("cbvmptv", [p.st("!cong", [], "( v = w -> %s = %s )" % (MBv, MBw))], "%s = %s" % (MLv, MLw))
    elab = c.st("a1i", [p.st("ax-mp", [eml, p.st("!cong", [], "( %s = %s -> %s = %s )" % (MLv, MLw, LABZ, LABZw))], "%s = %s" % (LABZ, LABZw))], "%s = %s" % (LABZ, LABZw))
    shzD = c.st("syl2anc", [sZ, sF, p.st("kshncl", [], "( ( Z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, SHZ, D2))], "%s e. %s" % (SHZ, D2))
    shzwD, _ = rw(p, c, shzD, "%s e. %s" % (SHZ, D2), esh, SHZ, SHZw)
    lLa, LLA = rw(p, c, lL, "%s e. %s" % (LABZ, LB("D", SG, "T", SHZ)), esh, SHZ, SHZw)
    lLw, LLW = rw(p, c, lLa, LLA, elab, LABZ, LABZw)
    bBa, BBA = rw(p, c, bB, "B e. %s" % BX, esh, SHZ, SHZw)
    bBw, BBW = rw(p, c, bBa, BBA, elab, LABZ, LABZw)
    mY = {"S": SG, "Z": SHZw, "X": LABZw, "Y": "B"}
    lbf = {"S e. %s" % D1: sgd, "%s e. %s" % (SG, D1): sgd, G3: g3, "%s e. %s" % (SHZw, D2): shzwD, LLW: lLw, BBW: bBw}
    KYCw = tsub(KVYXT_C, mY)
    kyH = tinst(KVYXT_H, mY)
    assert leaves(kyH)[-1] == BBW
    kyw = kasm.apply(p, c, "kmvyxt", kyH, KYCw, lbf)
    esr = c.st("eqcomd", [esh], "%s = %s" % (SHZw, SHZ))
    elr = c.st("eqcomd", [elab], "%s = %s" % (LABZw, LABZ))
    pyw = conj_split(conj_split(KYCw)[1])
    vyXw = c.st("simpld", [c.st("simprd", [kyw], conj_split(KYCw)[1])], pyw[0])
    vyTw = c.st("simprd", [c.st("simprd", [kyw], conj_split(KYCw)[1])], pyw[1])
    TUZw = LABZw[len("<. J , "):-len(" >.")]
    l1w = c.st("syl2anc", [c.st("elexd", [sJ], "J e. _V"), c.st("a1i", [p.st("ovex", [], "%s e. _V" % TUZw)], "%s e. _V" % TUZw),
                           p.st("op1stg", [], "( ( J e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = J )" % (TUZw, LABZw))], "( 1st ` %s ) = J" % LABZw)
    vyT0, VT0 = rw(p, c, vyTw, pyw[1], esr, SHZw, SHZ)
    vyT1a, VT1a = rw(p, c, vyT0, VT0, elr, LABZw, LABZ)
    vyT1, VYT1 = rw(p, c, vyT1a, VT1a, l1, "( 1st ` %s )" % LABZ, "J")
    vyT2, VYT2 = rw(p, c, vyT1, VYT1, b1, "( 1st ` B )", "K")
    vyT3, VYT3 = rw(p, c, vyT2, VYT2, b2, "( 2nd ` B )", VT)
    VYB = VQ("D", SG, "T", SHZ, "<. %s , B >." % LABZ).replace("KMvq", "KMvy")
    VYBw = VQ("D", SG, "T", SHZw, "<. %s , B >." % LABZw).replace("KMvq", "KMvy")
    assert VYT3 == "%s = ( %s KTu %s )" % (VT, VYB, NE), VYT3[-300:]
    vyX1, VYX1 = rw(p, c, vyXw, pyw[0], l1w, "( 1st ` %s )" % LABZw, "J")
    vyX2, VYX2 = rw(p, c, vyX1, VYX1, b1, "( 1st ` B )", "K")
    VQLw = VQ("D", SG, "T", SHZw, LABZw)
    BASEVw = "( v e. _om |-> ( %s ` ( %s +o v ) ) )" % (VQLw, SBK)
    UTt = UT("D", "T")
    assert VYX2 == "%s e. %s" % (VYBw, XTl(DMK, NE, BASEVw, SG, UTt)), VYX2[-400:]
    VQg = VQ("D", "S", "T", "Z", "X")
    X1x = "( 1st ` X )"
    KVQC = "( %s e. %s /\\ ( 2nd ` X ) = ( %s KTu %s ) )" % (VQg, XTl(BD(Cs(X1x), Pp), Fs(X1x), "Z", "S", UTt), VQg, Fs(X1x))
    kqw = kasm.apply(p, c, "kmvqxt", tinst(KVQXT_H, mY), tsub(KVQC, mY), lbf)
    vq0 = c.st("simpld", [kqw], conj_split(tsub(KVQC, mY))[0])
    vq1, VQ1 = rw(p, c, vq0, conj_split(tsub(KVQC, mY))[0], l1w, "( 1st ` %s )" % LABZw, "J")
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    vqD = c.st("simpld", [xtshr_b(p, c, BD(Cs("J"), Pp), bK, fJ, fO, kpb, SHZw, shzwD, VQLw, vq1, SG, sgd, UTt, utD)], "%s e. %s" % (VQLw, D2))
    baseD = c.st("syl2anc", [vqD, sB, p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (VQLw, D2, SBK, BASEVw, D2))], "%s e. %s" % (BASEVw, D2))
    vyDw = c.st("simpld", [xtshr_b(p, c, DMK, dK, NE, nO, kpD, BASEVw, baseD, VYBw, vyX2, SG, sgd, UTt, utD)], "%s e. %s" % (VYBw, D2))
    vyD0, VD0 = rw(p, c, vyDw, "%s e. %s" % (VYBw, D2), esr, SHZw, SHZ)
    vyD, VD1 = rw(p, c, vyD0, VD0, elr, LABZw, LABZ)
    assert VD1 == "%s e. %s" % (VYB, D2)
    TI = "( ( ( V e. _V /\\ %s e. _V ) /\\ %s e. _om ) -> ( %s = ( %s KTu %s ) -> A. k e. %s ( V ` k ) = ( %s ` k ) ) )" % (VYB, NE, VT, VYB, NE, NE, VYB)
    ti = c.st("sylc", [c.st("jca", [c.st("jca", [c.st("elexd", [vD], "V e. _V"), c.st("elexd", [vyD], "%s e. _V" % VYB)], "( V e. _V /\\ %s e. _V )" % VYB), nO],
                                       "( ( V e. _V /\\ %s e. _V ) /\\ %s e. _om )" % (VYB, NE)), vyT3, p.st("ktuinj", [], TI)], "A. k e. %s ( V ` k ) = ( %s ` k )" % (NE, VYB))
    y0D = c.st("syl2anc", [vD, z0, p.st("kshncl", [], "( ( V e. %s /\\ (/) e. _om ) -> %s e. %s )" % (D2, Y0V, D2))], "%s e. %s" % (Y0V, D2))

    def pyv(c2):
        ch = [c.H, c2.H]
        bl = c2.get("d e. %s" % NE)
        bo = elnn_l(p, c2, "d", bl, NE, up(p, nO, "%s e. _om" % NE, ch))
        a = rsp_at(p, c2, "k", "d", NE, lambda k: "( V ` %s ) = ( %s ` %s )" % (k, VYB, k), up(p, ti, "A. k e. %s ( V ` k ) = ( %s ` k )" % (NE, VYB), ch), bl)
        b_ = c2.st("eqtrd", [fvmpt_at(p, c2, "w", Y0V, lambda w: "( V ` ( (/) +o %s ) )" % w, "d", bo, p.st("fvex", [], "( V ` ( (/) +o d ) ) e. _V")),
                             c2.st("fveq2d", [c2.st("syl", [bo, p.st("nna0r", [], "( d e. _om -> ( (/) +o d ) = d )")], "( (/) +o d ) = d")], "( V ` ( (/) +o d ) ) = ( V ` d )")], "( %s ` d ) = ( V ` d )" % Y0V)
        return c2.st("eqtr4d", [c2.st("eqcomd", [a], "( %s ` d ) = ( V ` d )" % VYB), b_], "( %s ` d ) = ( %s ` d )" % (VYB, Y0V))
    pyy = ral_intro(p, c, "o", "d", NE, lambda o: "( %s ` %s ) = ( %s ` %s )" % (VYB, o, Y0V, o), pyv)
    azV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % AZ)], "%s e. _V" % AZ)
    kx = kawext_at(p, c, NE, nO, Y0V, y0D, AZ, azV, VYB, vyD, pyy)
    CH1 = trep(CHY, "( 1st ` B )", "K")
    assert CH1 == AW(AZ, NE, VYB), (CH1[:300], AW(AZ, NE, VYB)[:300])
    ch1 = c.st("syl", [b1, p.st("!cong", [], "( ( 1st ` B ) = K -> %s = %s )" % (CHY, CH1))], "%s = %s" % (CHY, CH1))
    chfl = c.st("eqtr4d", [c.st("eqtrd", [ch1, kx], "%s = %s" % (CHY, AW(AZ, NE, Y0V))), fl1], "%s = %s" % (CHY, KIl(FLD, "V", "s", "U")))
    # ---- kiozz : the recursor's valuation at the child
    WSHe = "A. e e. _om ( W ` ( %s +o e ) ) = ( H ` e )" % fJ
    wshe = c.st("sylib", [wsh, p.st("cbvralvw", [p.st("!cong", [], "( v = e -> ( ( W ` ( %s +o v ) ) = ( H ` v ) <-> ( W ` ( %s +o e ) ) = ( H ` e ) ) )" % (fJ, fJ))], "( %s <-> %s )" % (WSH, WSHe))], WSHe)
    cv = Ctx(p, (c.t, "f e. _om"))
    chv = [c.H, cv.H]
    vO = cv.get("f e. _om")
    Av = Arith(p, cv, {fJ: up(p, sF, "%s e. _om" % fJ, chv), Mm: up(p, sM, "%s e. _om" % Mm, chv), NF: up(p, sN, "%s e. _om" % NF, chv), "f": vO})
    MV = "( %s +o f )" % NFM
    pr = rsp_at(p, cv, "j", "f", "_om", lambda j: "( Z ` ( %s +o %s ) ) = ( W ` ( %s +o ( %s +o %s ) ) )" % (fJ, j, fJ, NFM, j), up(p, prm, PRM, chv), vO)
    wh = rsp_at(p, cv, "e", MV, "_om", lambda v: "( W ` ( %s +o %s ) ) = ( H ` %s )" % (fJ, v, v), up(p, wshe, WSHe, chv), Av.mem(MV))
    zh = cv.st("eqtrd", [pr, wh], "( Z ` ( %s +o f ) ) = ( H ` %s )" % (fJ, MV))
    SHZf = "( f e. _om |-> ( Z ` ( %s +o f ) ) )" % fJ
    SHZw2 = "( f e. _om |-> ( H ` %s ) )" % MV
    mp = p.st("mpteq2dva", [zh], "( %s -> %s = %s )" % (c.H, SHZf, SHZw2))
    c1_ = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = f -> ( Z ` ( %s +o v ) ) = ( Z ` ( %s +o f ) ) )" % (fJ, fJ))], "%s = %s" % (SHZ, SHZf))], "%s = %s" % (SHZ, SHZf))
    c2_ = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( f = w -> ( H ` %s ) = ( H ` ( %s +o w ) ) )" % (MV, NFM))], "%s = %s" % (SHZw2, VPH))], "%s = %s" % (SHZw2, VPH))
    hpe = c.st("eqtrd", [c.st("eqtrd", [c1_, mp], "%s = %s" % (SHZ, SHZw2)), c2_], "%s = %s" % (SHZ, VPH))
    pwh = c.st("eqtrd", [pW, hpe], "%s = %s" % (PARE, VPH))
    fihz = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( z = h -> %s = %s )" % (FIBb, FIBhb))], "%s = %s" % (k43c.FIB, FIhZ))], "%s = %s" % (k43c.FIB, FIhZ))
    chB, _ = rw(p, c, chF, "%s e. ( %s ` %s )" % (CHY, FIhZ, WyY), c.st("eqcomd", [fihz], "%s = %s" % (FIhZ, k43c.FIB)), FIhZ, k43c.FIB)
    azL = c.st("syl", [sZ, p.st("kfvlw", [], "( Z e. %s -> %s e. LW )" % (D2, AZ))], "%s e. LW" % AZ)
    a1L = c.st("syl3anc", [nO, azL, c.st("a1i", [p.st("fvex", [], "%s e. _V" % VYB)], "%s e. _V" % VYB),
                           p.st("kawlw2", [], "( ( %s e. _om /\\ %s e. LW /\\ %s e. _V ) -> %s e. LW )" % (NE, AZ, VYB, AW(AZ, NE, VYB)))], "%s e. LW" % AW(AZ, NE, VYB))
    chL = c.st("eqeltrd", [ch1, a1L], "%s e. LW" % CHY)
    # kiozz forbids v in the major premise's value: the child's value with the renamed parameters and label
    CHYw = trep(trep(CHY, SHZ, SHZw), LABZ, LABZw)
    assert " v " not in " %s " % CHYw
    ec1 = c.st("syl", [esh, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SHZ, SHZw, CHY, trep(CHY, SHZ, SHZw)))], "%s = %s" % (CHY, trep(CHY, SHZ, SHZw)))
    ec2 = c.st("syl", [elab, p.st("!cong", [], "( %s = %s -> %s = %s )" % (LABZ, LABZw, trep(CHY, SHZ, SHZw), CHYw))], "%s = %s" % (trep(CHY, SHZ, SHZw), CHYw))
    ecw = c.st("eqtrd", [ec1, ec2], "%s = %s" % (CHY, CHYw))
    chBw, _ = rw(p, c, chB, "%s e. ( %s ` %s )" % (CHY, k43c.FIB, WyY), ecw, CHY, CHYw)
    chLw, _ = rw(p, c, chL, "%s e. LW" % CHY, ecw, CHY, CHYw)
    mZ = {"X": WyY, "A": CHYw, "V": "H", "H": MTF, "G": MNRF}
    KZC = tsub(KIOZZ_C, mZ)
    kz = kasm.apply(p, c, "kmiozz", tinst(KIOZZ_H, mZ), KZC, {"%s e. %s" % (WyY, XTl(As, NN, R0, SG, "T")): wX, "%s = %s" % (PARE, VPH): pwh,
                                                             "%s e. ( %s ` %s )" % (CHYw, k43c.FIB, WyY): chBw, "%s e. LW" % CHYw: chLw})
    XZ = XTl(RTG2, NR, R0, "s", "U")
    BODY = KZC[len("E. z' e. %s " % XZ):]
    assert KZC == "E. z' e. %s %s" % (XZ, BODY)
    # ---- at the child's valuation z'
    c3 = Ctx(p, ((c.t, "z' e. %s" % XZ), BODY))
    ch3 = [c.H, c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    zX = c3.get("z' e. %s" % XZ)
    pb = conj_split(BODY)
    zz, z0z, zhh = c3.st("simp1d", [c3.get(BODY)], pb[0]), c3.st("simp2d", [c3.get(BODY)], pb[1]), c3.st("simp3d", [c3.get(BODY)], pb[2])
    NEF = "( %s +o %s )" % (NE, fJ)
    A3 = Arith(p, c3, {NE: L3(nO, "%s e. _om" % NE), fJ: L3(sF, "%s e. _om" % fJ)})
    nefO = A3.mem(NEF)

    def pzsh(c4):
        ch4 = ch3 + [c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        bS = c4.get("g e. %s" % SPM)
        bo = c4.st("syl2anc", [bS, L4(A0.mem(SPM), "%s e. _om" % SPM), p.st("elnn", [], "( ( g e. %s /\\ %s e. _om ) -> g e. _om )" % (SPM, SPM))], "g e. _om")
        A4 = Arith(p, c4, {NE: L4(nO, "%s e. _om" % NE), fJ: L4(sF, "%s e. _om" % fJ), "g": bo})
        a = rsp_at(p, c4, "v", "g", SPM, lambda v: "( z' ` ( suc %s +o %s ) ) = ( H ` %s )" % (Qq, v, v), up(p, zhh, pb[2], [c3.H, c4.H]), bS)
        e1 = c4.st("fveq2d", [A4.eq("( %s +o g )" % NEF, "( %s +o ( %s +o g ) )" % (NE, fJ))], "( V ` ( %s +o g ) ) = ( V ` ( %s +o ( %s +o g ) ) )" % (NEF, NE, fJ))
        e2 = rsp_at(p, c4, "v", "( %s +o g )" % fJ, "_om", lambda v: "( V ` ( %s +o %s ) ) = ( W ` %s )" % (NE, v, v), L4(vs, VSH), A4.mem("( %s +o g )" % fJ))
        e3 = rsp_at(p, c4, "v", "g", "_om", lambda v: "( W ` ( %s +o %s ) ) = ( H ` %s )" % (fJ, v, v), L4(wsh, WSH), bo)
        return c4.st("eqtr4d", [a, c4.st("eqtrd", [c4.st("eqtrd", [e1, e2], "( V ` ( %s +o g ) ) = ( W ` ( %s +o g ) )" % (NEF, fJ)), e3], "( V ` ( %s +o g ) ) = ( H ` g )" % NEF)],
                       "( z' ` ( suc %s +o g ) ) = ( V ` ( %s +o g ) )" % (Qq, NEF))
    zsh = ral_intro(p, c3, "v", "g", SPM, lambda v: "( z' ` ( suc %s +o %s ) ) = ( V ` ( %s +o %s ) )" % (Qq, v, NEF, v), pzsh)

    def pzix(c4):
        ch4 = ch3 + [c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        dQ = c4.get("d e. %s" % Qq)
        do = c4.st("syl2anc", [dQ, L4(sQ, "%s e. _om" % Qq), p.st("elnn", [], "( ( d e. %s /\\ %s e. _om ) -> d e. _om )" % (Qq, Qq))], "d e. _om")
        X1z = k43b.X1
        IFq = "if ( d e. %s , d , ( %s +o d ) )" % (Qq, MNF)
        f1 = fvmpt_at(p, c4, "q'", k43b.ZZ, lambda q: "( %s ` if ( %s e. %s , %s , ( %s +o %s ) ) )" % (X1z, q, Qq, q, MNF, q), "d", do, p.st("fvex", [], "( %s ` %s ) e. _V" % (X1z, IFq)))
        f2 = c4.st("fveq2d", [c4.st("iftrued", [dQ], "%s = d" % IFq)], "( %s ` %s ) = ( %s ` d )" % (X1z, IFq, X1z))
        f3 = fvmpt_at(p, c4, "u'", X1z, lambda u: "( z' ` ( 1o +o %s ) )" % u, "d", do, p.st("fvex", [], "( z' ` ( 1o +o d ) ) e. _V"))
        A4 = Arith(p, c4, {"d": do})
        f4 = c4.st("fveq2d", [A4.eq("( 1o +o d )", "suc d")], "( z' ` ( 1o +o d ) ) = ( z' ` suc d )")
        zzd = c4.st("eqtrd", [c4.st("eqtrd", [c4.st("eqtrd", [f1, f2], "( %s ` d ) = ( %s ` d )" % (k43b.ZZ, X1z)), f3], "( %s ` d ) = ( z' ` ( 1o +o d ) )" % k43b.ZZ), f4], "( %s ` d ) = ( z' ` suc d )" % k43b.ZZ)
        w = c4.st("fveq1d", [up(p, zz, pb[0], [c3.H, c4.H])], "( %s ` d ) = ( %s ` d )" % (k43b.ZZ, WyY))
        ix = rsp_at(p, c4, "o", "d", Qq, XTI, L4(ixv, "A. o e. %s %s" % (Qq, XTI("o"))), dQ)
        return c4.st("eqtr4d", [c4.st("eqtr3d", [zzd, w], "( z' ` suc d ) = ( %s ` d )" % WyY), ix], "( z' ` suc d ) = %s" % KIl("( %s KAg d )" % CB, "V", "s", "U"))
    zix = ral_intro(p, c3, "o", "d", Qq, lambda o: "( z' ` suc %s ) = %s" % (o, KIl("( %s KAg %s )" % (CB, o), "V", "s", "U")), pzix)
    zch = c3.st("eqtr4d", [z0z, L3(ecw, "%s = %s" % (CHY, CHYw))], "( z' ` (/) ) = %s" % CHY)
    zfl = c3.st("eqtrd", [zch, L3(chfl, "%s = %s" % (CHY, KIl(FLD, "V", "s", "U")))], "( z' ` (/) ) = %s" % KIl(FLD, "V", "s", "U"))
    sboO = elnn_l(p, c, SBO, sbr, fJ, sF)
    nkO = c.st("syl2anc", [nO, sboO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (NE, SBO, NK))], "%s e. _om" % NK)
    mink = c.st("syl", [nkO, p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (NK, MINK))], "%s e. KEx" % MINK)
    flK = c.st("syl3anc", [mink, nO, z0, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (MINK, NE, FLD))], "%s e. KEx" % FLD)
    mV = {"W": "V", "K": NEF, "C": CB, "M": FLD, "Z": "z'"}
    VAPC = tsub(KVRBAP_C, mV)
    assert VAPC == "%s = ( %s ` z' )" % (KIl(CODR, "V", "s", "U"), k43d.FRBx)
    vap = kasm.apply(p, c3, "kmvrbap", tinst(KVRBAP_H, mV), VAPC, {"%s e. KEx" % CB: L3(cbK, "%s e. KEx" % CB), SPA(CB, Qq): L3(spC, SPA(CB, Qq)), "%s e. KEx" % FLD: L3(flK, "%s e. KEx" % FLD),
                                                                   "%s e. _om" % NEF: nefO, "V e. %s" % D2: L3(vD, "V e. %s" % D2),
                                                                   tsub(k44e.ZSH, mV): zsh, tsub(k44e.ZIX, mV): zix, tsub(k44e.Z0, mV): zfl})
    # kvrbtr at z'
    fyz, _ = rw(p, c3, L3(fyC, "( F ` B ) e. %s" % CYW), "( F ` B ) e. %s" % CYW, c3.st("eqcomd", [zz], "%s = %s" % (WyY, k43b.ZZ)), WyY, k43b.ZZ)
    c5 = Ctx(p, (c3.t, "-. %s" % E0))
    x0 = c5.st("eqtr4d", [up(p, zch, "( z' ` (/) ) = %s" % CHY, [c3.H, c5.H]), c5.st("mpd", [c5.get("-. %s" % E0), up(p, fyE, "( -. %s -> ( F ` B ) = %s )" % (E0, CHY), ch3 + [c5.H])], "( F ` B ) = %s" % CHY)],
                   "( z' ` (/) ) = ( F ` B )")
    xw = p.st("ex", [x0], "( %s -> ( -. %s -> ( z' ` (/) ) = ( F ` B ) ) )" % (c3.H, E0))
    mT = {"W": "( F ` B )"}
    TRC = tsub(KVRBTR_C, mT)
    vtr = kasm.apply(p, c3, "kmvrbtr", tinst(KVRBTR_H, mT), TRC, {"( F ` B ) e. %s" % k43b.CYZ: fyz, "( -. %s -> ( z' ` (/) ) = ( F ` B ) )" % E0: xw})
    # khhg and the parameters
    mH = {"Z": "z'", "V": "H", "H": MTF, "G": MNRF}
    hh = kasm.apply(p, c3, "kmhhg", tinst(KHHG_H, mH), tsub(KHHG_C, mH), {tsub(k30l_ZG, mH): zhh})
    HHC = tsub(KHHG_C, mH)
    assert HHC == "%s = H" % k43b.HH
    PZ1 = trep(k43b.PZ, k43b.ZZ, WyY)
    pz1 = c3.st("syl", [zz, p.st("!cong", [], "( %s = %s -> %s = %s )" % (k43b.ZZ, WyY, k43b.PZ, PZ1))], "%s = %s" % (k43b.PZ, PZ1))
    assert PZ1 == "( w0 e. _om |-> ( %s ` ( %s +o w0 ) ) )" % (WyY, Qq)
    pz2 = c3.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w0 = w -> ( %s ` ( %s +o w0 ) ) = ( %s ` ( %s +o w ) ) )" % (WyY, Qq, WyY, Qq))], "%s = %s" % (PZ1, PARE))], "%s = %s" % (PZ1, PARE))
    pzE = c3.st("eqtrd", [c3.st("eqtrd", [pz1, pz2], "%s = %s" % (k43b.PZ, PARE)), L3(pW, "%s = %s" % (PARE, SHZ))], "%s = %s" % (k43b.PZ, SHZ))
    RA = k43b.RECz("( F ` B )")
    RB_ = trep(RA, k43b.HH, "H")
    r1 = c3.st("syl", [hh, p.st("!cong", [], "( %s = H -> %s = %s )" % (k43b.HH, RA, RB_))], "%s = %s" % (RA, RB_))
    RC_ = trep(RB_, k43b.PZ, SHZ)
    assert RC_ == REC1("( F ` B )")
    r2 = c3.st("syl", [pzE, p.st("!cong", [], "( %s = %s -> %s = %s )" % (k43b.PZ, SHZ, RB_, RC_))], "%s = %s" % (RB_, RC_))
    assert TRC == "( %s ` z' ) = %s" % (k43d.FRBx, RA)
    f3 = c3.st("eqtrd", [c3.st("eqtrd", [c3.st("eqtrd", [vap, vtr], "%s = %s" % (KIl(CODR, "V", "s", "U"), RA)), r1], "%s = %s" % (KIl(CODR, "V", "s", "U"), RB_)), r2], KIHFAG_C)
    rx = p.st("rexlimdva2", [f3], "( %s -> ( %s -> %s ) )" % (c.H, KZC, KIHFAG_C))
    c.st("mpd", [kz, rx], KIHFAG_C)
    p.done()


if __name__ == "__main__":
    gen_kmihfag()
    open("k44m.msrc", "w").write("\n".join(kh.L) + "\n")
