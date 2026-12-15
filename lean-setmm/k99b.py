#!/usr/bin/env python3
"""v2 copy of Step 4d (k85, second part): agreement of the two stages of the nested
step's model.  kgt2w: ` T1 ` is an assignment and ` T' ` agrees with it off
the recursors' names (` kgtw ` 's derivation, ` knupdrw ` ).  kttag: two
assignments that agree on a set of names ` Y ` give, updated at the names of
templates ` M ` that mention only names in ` Y ` , assignments
` TT ( M , T ) ` that agree on ` Y ` (` kinmo ` ).  Writes k99b.msrc."""
import inspect
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k71b import TT, IFo, FSo, KIv
import k97j
from k97j import KGT_H, YR1
del kh.L[:]

KTW = k92b.KTW

# kgt2
KGT2_C = "( T1 e. %s /\\ A. o e. %s ( T' ` o ) = ( T1 ` o ) )" % (D3, YR1)
_src = inspect.getsource(k97j.gen_kgtw)
_old_head = """    p = P("kgtw", "The assignments of the nested step: ` T' ` gives the original constructors their curried values and the recursors their restored values and agrees with Step 4c's model elsewhere.")
"""
_new_head = """    p = P("kgt2w", "The first stage ` T1 ` of the nested step's assignment is an assignment, and the second stage ` T' ` agrees with it off the recursors' names.")
"""
_cut = """    tpD, cj2, co2 = c.st("simp1d", [kr2], c2_), c.st("simp2d", [kr2], CJ2), c.st("simp3d", [kr2], CO2)
"""
assert _src.count(_old_head) == 1 and _src.count(_cut) == 1
_src = _src[:_src.index(_cut) + len(_cut)] + """    c.st("jca", [t1D, co2], KGT2_C)
    p.done()
"""
_src = _src.replace(_old_head, _new_head).replace("def gen_kgtw():", "def gen_kgt2w():")
_ns = dict(vars(k97j))
_ns["KGT2_C"] = KGT2_C
exec(_src, _ns)
gen_kgt2w = _ns["gen_kgt2w"]

# kttag
TTm = lambda t: tinst(TT, {"T": t})
NMY = "A. k e. dom M ( ( KNm ` ( M ` k ) ) ` Y ) = 1o"
KTTAG_H = (("A. k e. dom M ( M ` k ) e. KEx", NMY), ("T e. %s" % D3, "U e. %s" % D3), ("Y e. ~P _om", "A. o e. Y ( T ` o ) = ( U ` o )"))
_UT = set(tstr(KTTAG_H).split()) | set(TTm("T").split()) | set(TTm("U").split())
OV, SV = [v for v in ("x", "y", "z", "w", "a", "b", "f", "g") if v not in _UT][:2]
AGO = lambda o: "( %s ` %s ) = ( %s ` %s )" % (TTm("T"), o, TTm("U"), o)
KTTAG_C = "A. %s e. Y %s" % (OV, AGO(OV))


if __name__ == "__main__":
    gen_kgt2w()
    open("k99b.msrc", "w").write("\n".join(kh.L) + "\n")
