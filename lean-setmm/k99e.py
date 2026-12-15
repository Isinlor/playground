#!/usr/bin/env python3
"""v2 copy of Step 4d (k85, sixth part): ksemjw, krmall0's per-level facts ` SEMS ` for
one constructor ` J ` at one level valuation ` s ` : leaves 15, 30, 32, 38
(` ksemsaw ` ), 16 (` khnpw ` ), 29 (` kgv ` ), 31 (` khcw ` ), 36 (` kfamw ` ), 47
(the minor premise's induction hypotheses' binder facts, ` B1 ` of ` PCF ` at
` J ` with the binder counts named) and 74 (Step 4c's rule ` J ` at every
valuation, ` kmiouall ` , with the rule telescope's abbreviation).  The
lemmas' hypotheses in their names (` knames ` ), together.  Writes
k99e.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import rw
from k13c import rsp_at
from k33a import split_tree
from k44m import grp
from k41h import Mm, Fs
from k95b import B1
from k96b import PCF, PCt, PCm
from k79v import KIOTR_H, PVALL, T0
from k81b import KMTL
from k97h import M0, FC, FI, SEMSt, SEMS, I_SEM, YTI, YREN, YTA
from k82c import KGV_H, KGV_C, QAG
from k97l import KSA_H, KSA_C
from k98k import KHCW_H as KHC_H, KHCW_C as KHC_C
from k99a import KHNP_H, KHNP_C
from k99d import KFAM_H, KFAM_C
from knamesw import MAPK, MAPK1, MAPK1W, MIOT, QM
from kalpha import alpha
from k96a import HN
del kh.L[:]

KTW = k92b.KTW

fJ = Fs("J")
KSAm_H, KSAm_C = tinst(KSA_H, MAPK), tinst(KSA_C, MAPK)
KHNPm_H, KHNPm_C = tinst(KHNP_H, M0), tinst(KHNP_C, M0)
KHCm_H, KHCm_C = tinst(KHC_H, MAPK1W), tinst(KHC_C, MAPK1W)
# khcw's hypothesis QDEF at the map's value: an identity
QDm = "%s = %s" % (MAPK1["Q"], MAPK1["Q"])
assert QDm == tinst("Q = %s" % QM, MAPK1W) and QDm in leaves(KHCm_H)
KIOTm_H = tinst(KIOTR_H, MIOT)
PCFm = tinst(PCF, M0)
DHJ = "( H' ` J ) = ( %s +o ( G\" ` J ) )" % fJ
DFJ = "( F' ` J ) = %s" % fJ
assert KSAm_C == tstr(((FC[15], FC[30]), (FC[32], FC[38]))) and KHCm_C == FC[31] and KFAM_C == FC[36] and QAG == FC[29] and tinst(PVALL, M0) == FI[74] == PVALL
_L = []
for _l in (leaves(KSAm_H) + leaves(KHNPm_H) + leaves(KGV_H) + leaves(KHCm_H) + leaves(KFAM_H) + leaves(KIOTm_H) + [DHJ, DFJ, "D e. _V"]):
    if _l not in _L and _l != QDm:
        _L.append(_l)
assert PCFm in _L and "J e. %s" % Mm in _L
KSEMJ_H = grp(_L)
KSEMJ_C = SEMS("J")


def gen_ksemjw():
    p = P("ksemjw", "v2: krmall0's per-level facts for one constructor at one level valuation, from the facts of the nested step.")
    c = Ctx(p, KSEMJ_H)
    g = c.get
    facts = {}
    # 15 , 30 , 32 , 38
    sa = kasm.apply(p, c, "ksemsaw", KSAm_H, KSAm_C, {})
    split_tree(p, c, sa, ((FC[15], FC[30]), (FC[32], FC[38])), facts)
    # 16
    kn = kasm.apply(p, c, "khnpw", KHNPm_H, KHNPm_C, {})
    al, ya = alpha(p, YTI, YREN)
    assert ya == YTA
    kn2, KN2 = rw(p, c, kn, KHNPm_C, c.st("a1i", [al], "%s = %s" % (YTI, YTA)), YTI, YTA)
    assert KN2 == FC[16]
    facts[FC[16]] = kn2
    # 29
    gv = kasm.apply(p, c, "kgv", KGV_H, KGV_C, {})
    REST = KGV_C[len("( V e. ( ( LW ^m ( _om ^m _om ) ) ^m _om ) /\\ "):-2]
    assert KGV_C == "( V e. ( ( LW ^m ( _om ^m _om ) ) ^m _om ) /\\ %s )" % REST and REST.startswith("( %s /\\ " % QAG)
    facts[FC[29]] = c.st("simp1d", [c.st("simprd", [gv], REST)], QAG)
    # 31 , 36
    facts[FC[31]] = kasm.apply(p, c, "khcw", KHCm_H, KHCm_C, {QDm: c.st("a1i", [p.st("eqid", [], QDm)], QDm)})
    facts[FC[36]] = kasm.apply(p, c, "kfamw", KFAM_H, KFAM_C, {})
    # 47: B1 of PCF at J , with the binder counts
    pj = rsp_at(p, c, "j", "J", Mm, lambda j: tinst(tstr(PCt(j)), M0), g(PCFm), g("J e. %s" % Mm))
    pf = {}
    split_tree(p, c, pj, tinst(PCt("J"), M0), pf)
    B1J = tinst(tinst(B1, PCm("J")), M0)
    b1, S1 = rw(p, c, pf[B1J], B1J, g(DHJ), "( H' ` J )", "( %s +o ( G\" ` J ) )" % fJ)
    b2, S2 = rw(p, c, b1, S1, g(DFJ), "( F' ` J )", fJ)
    assert S2 == FC[47], [x for x in zip(S2.split(), FC[47].split()) if x[0] != x[1]][:5]
    facts[FC[47]] = b2
    # 74: Step 4c's rule J at every valuation , the telescope abbreviated
    pv = kasm.apply(p, c, "kmiouall", KIOTm_H, PVALL, {})
    jV = c.st("elexd", [g("J e. %s" % Mm)], "J e. _V")
    tv = c.st("syl2anc", [g("D e. _V"), jV, p.st("kmtlval", [], "( ( D e. _V /\\ J e. _V ) -> %s = %s )" % (KMTL, T0))], "%s = %s" % (KMTL, T0))
    f74, S74 = rw(p, c, pv, PVALL, c.st("eqcomd", [tv], "%s = %s" % (T0, KMTL)), T0, KMTL)
    assert S74 == FC[74]
    facts[FC[74]] = f74
    kasm.build(p, c, SEMSt("J"), facts)
    p.done()


if __name__ == "__main__":
    gen_ksemjw()
    open("k99e.msrc", "w").write("\n".join(kh.L) + "\n")
