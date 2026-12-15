#!/usr/bin/env python3
"""v2 copy of Step 4d (k85, eighth part): kniotaw, the restored iota rule of every
constructor of the auxiliary block at every level valuation: krmall0w at
each level valuation ` s ` with the preimage map ` ( L" ` s ) ` (its
hypothesis ` SEMSALL ` from ` ksemallw ` ), the Step 4c block facts, the global
facts and ` PJWALL ` .  The hypotheses mention no ` s ` (the restored model
written with its bound variables renamed).  Writes k99g.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, up
from k13c import ral_intro
from k44m import grp
from k97h import FC, FI, I_L0, I_G, PJWALL, KRMALL0_H, KRMALL0_C, SEMSALL
from k82c import TTp
from k99f import KSALL_H, KSALL_C, VTT1, LS, ML
from kalpha import alpha
del kh.L[:]

KTW = k92b.KTW

VTT = "V = %s" % TTp
_L = [FC[i] for i in I_L0] + [FI[i] for i in I_G] + [PJWALL]
assert VTT in _L
_C = []
for _l in [l for l in _L if l != VTT] + leaves(KSALL_H):
    if _l not in _C:
        _C.append(_l)
assert VTT1 in _C
for _l in _C:
    assert "s" not in _l.split(), _l[:200]
KIOTA_H = grp(_C)
KIOTA_C = "A. s e. %s %s" % (D1, KRMALL0_C)
assert tinst(SEMSALL, ML) == KSALL_C


def gen_kniotaw():
    p = P("kniotaw", "v2: the restored iota rule of every constructor of the auxiliary block at every level valuation.")
    c = Ctx(p, KIOTA_H)
    assert "s" not in c.H.split()
    sa = kasm.apply(p, c, "ksemallw", KSALL_H, KSALL_C, {})
    TT1 = tsub(TTp, {"o": "w1", "s": "s1"})
    al, AL = alpha(p, TT1, {"w1": "o", "s1": "s"})
    assert AL == TTp and VTT1 == "V = %s" % TT1
    vtt = c.st("eqtrd", [c.get(VTT1), c.st("a1i", [al], "%s = %s" % (TT1, TTp))], VTT)

    def ps(c2):
        ch = [c.H, c2.H]
        facts = {KSALL_C: up(p, sa, KSALL_C, ch), VTT: up(p, vtt, VTT, ch)}
        H, C = tinst(KRMALL0_H, ML), tinst(KRMALL0_C, ML)
        assert C == KRMALL0_C
        return kasm.apply(p, c2, "krmall0w", H, C, facts)
    ral_intro(p, c, "s", "s", D1, lambda s_: KRMALL0_C, ps)
    p.done()


if __name__ == "__main__":
    gen_kniotaw()
    open("k99g.msrc", "w").write("\n".join(kh.L) + "\n")
