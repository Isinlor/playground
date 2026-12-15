#!/usr/bin/env python3
"""Step 4d (k85, third part): kmrtnm, the recursor type ` ( D KMrt E ) ` of
former ` E ` of a mutual block is an expression whose binders are binder
types and whose binder types mention only names in ` Y ` when the block's
types and names do (the part of ` kmvrbnm ` 's proof before the recursor's
values).  Writes k85c.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr
from k13b import KPS
from k20a import NMS
from k41f import NRm
from k44m import grp
import k47b
from k47b import KMVRBNM_L
del kh.L[:]

KRT = "( D KMrt E )"
_DROP = KMVRBNM_L[-3:]
assert _DROP[0].startswith("U e. ") and _DROP[1].startswith("V e. ") and _DROP[2].startswith("A. o e. Y ( U ` o ) = ( V ` o )")
KMRTNM_H = grp(KMVRBNM_L[:-3])
KMRTNM_C = "( %s e. KEx /\\ %s /\\ %s )" % (KRT, KPS(KRT, NRm), NMS(KRT, NRm))

_src = inspect.getsource(k47b.gen_kmvrbnm)
_rep = [("""    p = P("kmvrbnm", "The value of the recursor of former ` E ` of a mutual block depends only on the values of the constants that the block's types mention.")
    c = Ctx(p, KMVRBNM_H)
""", """    p = P("kmrtnm", "The recursor type of former ` E ` of a mutual block is an expression whose binders are binder types mentioning only names that the block's types mention.")
    c = Ctx(p, KMRTNM_H)
"""),
        ("""    sD, sT, sU, sV, sY, sM, sNF, sP, eN = g("D e. _V"), g("T e. %s" % D3), g("U e. %s" % D3), g("V e. %s" % D3), g(MS), g("%s e. _om" % Mm), g("%s e. _om" % NF), g("%s e. _om" % Pp), g("E e. %s" % NF)
""", """    sD, sT, sY, sM, sNF, sP, eN = g("D e. _V"), g("T e. %s" % D3), g(MS), g("%s e. _om" % Mm), g("%s e. _om" % NF), g("%s e. _om" % Pp), g("E e. %s" % NF)
""")]
for _a, _b in _rep:
    assert _src.count(_a) == 1
    _src = _src.replace(_a, _b)
_cut = """    nmK, _ = rw(p, c, nmsR, NMS(RTG2, NR), krc, RTG2, KRT)
"""
assert _src.count(_cut) == 1
_src = _src[:_src.index(_cut) + len(_cut)] + """    c.st("3jca", [kK, kpK, nmK], KMRTNM_C)
    p.done()
"""
_src = _src.replace("def gen_kmvrbnm():", "def gen_kmrtnm():")
_ns = dict(vars(k47b))
_ns.update(KMRTNM_H=KMRTNM_H, KMRTNM_C=KMRTNM_C)
exec(_src, _ns)
gen_kmrtnm = _ns["gen_kmrtnm"]


if __name__ == "__main__":
    gen_kmrtnm()
    open("k85c.msrc", "w").write("\n".join(kh.L) + "\n")
