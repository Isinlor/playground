#!/usr/bin/env python3
"""Step 4d (k85, sixth part): ksemj, krmall0's per-level facts ` SEMS ` for
one constructor ` J ` at one level valuation ` s ` : leaves 15, 30, 32, 38
(` ksemsa ` ), 16 (` khnp ` ), 29 (` kgv ` ), 31 (` khc ` ), 36 (` kfam ` ), 47
(the minor premise's induction hypotheses' binder facts, ` B1 ` of ` PCF ` at
` J ` with the binder counts named) and 74 (Step 4c's rule ` J ` at every
valuation, ` kmiouall ` , with the rule telescope's abbreviation).  The
lemmas' hypotheses in their names (` knames ` ), together.  Writes
k85f.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import rw
from k13c import rsp_at
from k33a import split_tree
from k44m import grp
from k41h import Mm, Fs
from k73a import B1
from k74b import PCF, PCt, PCm
from k79v import KIOTR_H, PVALL, T0
from k81b import KMTL
from k81c import M0, FC, FI, SEMSt, SEMS, I_SEM, YTI, YREN, YTA
from k82c import KGV_H, KGV_C, QAG
from k83b import KSA_H, KSA_C
from k84h import KHC_H, KHC_C
from k85a import KHNP_H, KHNP_C
from k85e import KFAM_H, KFAM_C
from knames import MAPK, MAPK1, MIOT
from kalpha import alpha
from k74a import HN
del kh.L[:]

fJ = Fs("J")
KSAm_H, KSAm_C = tinst(KSA_H, MAPK), tinst(KSA_C, MAPK)
KHNPm_H, KHNPm_C = tinst(KHNP_H, M0), tinst(KHNP_C, M0)
KHCm_H, KHCm_C = tinst(KHC_H, MAPK1), tinst(KHC_C, MAPK1)
KIOTm_H = tinst(KIOTR_H, MIOT)
PCFm = tinst(PCF, M0)
DHJ = "( H' ` J ) = ( %s +o ( G\" ` J ) )" % fJ
DFJ = "( F' ` J ) = %s" % fJ
assert KSAm_C == tstr(((FC[15], FC[30]), (FC[32], FC[38]))) and KHCm_C == FC[31] and KFAM_C == FC[36] and QAG == FC[29] and tinst(PVALL, M0) == FI[74] == PVALL
_L = []
for _l in (leaves(KSAm_H) + leaves(KHNPm_H) + leaves(KGV_H) + leaves(KHCm_H) + leaves(KFAM_H) + leaves(KIOTm_H) + [DHJ, DFJ, "D e. _V"]):
    if _l not in _L:
        _L.append(_l)
assert PCFm in _L and "J e. %s" % Mm in _L
KSEMJ_H = grp(_L)
KSEMJ_C = SEMS("J")


def gen_ksemj():
    p = P("ksemj", "v1: krmall0's per-level facts for one constructor at one level valuation, from the facts of the nested step.")
    c = Ctx(p, KSEMJ_H)
    g = c.get
    facts = {}
    # 15 , 30 , 32 , 38
    sa = kasm.apply(p, c, "ksemsa", KSAm_H, KSAm_C, {})
    split_tree(p, c, sa, ((FC[15], FC[30]), (FC[32], FC[38])), facts)
    # 16
    kn = kasm.apply(p, c, "khnp", KHNPm_H, KHNPm_C, {})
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
    facts[FC[31]] = kasm.apply(p, c, "khc", KHCm_H, KHCm_C, {})
    facts[FC[36]] = kasm.apply(p, c, "kfam", KFAM_H, KFAM_C, {})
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
    gen_ksemj()
    open("k85f.msrc", "w").write("\n".join(kh.L) + "\n")
