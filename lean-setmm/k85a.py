#!/usr/bin/env python3
"""Step 4d (k85, first part): khnp, krecty's hypothesis ` HN ` (the converted
minor premises' typing for every constructor) with the conversion map
` YT ` , from ` PCF ` : the part of ` krectyb ` 's proof before it applies
` krecty ` (` krcvn2 ` for every constructor and the value of ` YT ` ).  It is
krmall0's per-level leaf 16.  Writes k85a.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr
from kasm import tinst
import k74b
from k63a import D1, D3
from k41h import NF, Mm
from k74a import HN
from k74b import PCF, YT
del kh.L[:]

om = lambda x: "%s e. _om" % x
KHNP_H = (("s e. %s" % D1, "U e. %s" % D3, "V e. %s" % D3), (om(Mm), om(NF)), PCF)
KHNP_C = tinst(HN, {"Y'": YT})

_src = inspect.getsource(k74b.gen_krectyb)
_old_head = """    p = P("krectyb", "The typing of a restored recursor with the minor premises converted by ` krcvn2 ` 's map, from the minor premises' binder facts for every constructor.")
    c = Ctx(p, KRECTYB_H)
"""
_new_head = """    p = P("khnp", "The converted minor premises of every constructor lie in their types, from the minor premises' binder facts for every constructor.")
    c = Ctx(p, KHNP_H)
"""
_old_tail = """    hn = ral_intro(p, c, "j", "j1", Mm, HNj, pj)
    m = {"Y'": YT}
    Hk, Ck = tinst(KRECTY_H, m), tinst(KRECTY_C, m)
    assert Hk[2][2] == HNT and Ck == KRECTYB_C
    kasm.apply(p, c, "krecty", Hk, Ck, {HNT: hn})
    p.done()
"""
_new_tail = """    ral_intro(p, c, "j", "j1", Mm, HNj, pj)
    p.done()
"""
assert _src.count(_old_head) == 1 and _src.count(_old_tail) == 1
_src = _src.replace(_old_head, _new_head).replace(_old_tail, _new_tail).replace("def gen_krectyb():", "def gen_khnp():")
_ns = dict(vars(k74b))
_ns["KHNP_H"] = KHNP_H
exec(_src, _ns)
gen_khnp = _ns["gen_khnp"]


if __name__ == "__main__":
    gen_khnp()
    open("k85a.msrc", "w").write("\n".join(kh.L) + "\n")
