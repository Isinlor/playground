#!/usr/bin/env python3
"""v2 copy of Step 4d (k85, first part): khnpw, krecty's hypothesis ` HN ` (the converted
minor premises' typing for every constructor) with the conversion map
` YT ` , from ` PCF ` : the part of ` krectybw ` 's proof before it applies
` krectyw ` (` krcvn2w ` for every constructor and the value of ` YT ` ).  It is
krmall0's per-level leaf 16.  Writes k99a.msrc."""
import inspect
import kh
import k92b
from kh import P
from kind import Ctx, tstr
from kasm import tinst
import k96b
from k63a import D1, D3
from k41h import NF, Mm
from k96a import HN
from k96b import PCF, YT
del kh.L[:]

KTW = k92b.KTW

om = lambda x: "%s e. _om" % x
KHNP_H = (("s e. %s" % D1, "U e. %s" % D3, "V e. %s" % D3), (om(Mm), om(NF)), PCF)
KHNP_C = tinst(HN, {"Y'": YT})

_src = inspect.getsource(k96b.gen_krectybw)
_old_head = """    p = P("krectybw", "The typing of a restored recursor with the minor premises converted by ` krcvn2 ` 's map, from the minor premises' binder facts for every constructor.")
    c = Ctx(p, KRECTYB_H)
"""
_new_head = """    p = P("khnpw", "The converted minor premises of every constructor lie in their types, from the minor premises' binder facts for every constructor.")
    c = Ctx(p, KHNP_H)
"""
_old_tail = """    hn = ral_intro(p, c, "j", "j1", Mm, HNj, pj)
    m = {"Y'": YT}
    Hk, Ck = tinst(KRECTY_H, m), tinst(KRECTY_C, m)
    assert Hk[2][2] == HNT and Ck == KRECTYB_C
    kasm.apply(p, c, "krectyw", Hk, Ck, {HNT: hn})
    p.done()
"""
_new_tail = """    ral_intro(p, c, "j", "j1", Mm, HNj, pj)
    p.done()
"""
assert _src.count(_old_head) == 1 and _src.count(_old_tail) == 1
_src = _src.replace(_old_head, _new_head).replace(_old_tail, _new_tail).replace("def gen_krectybw():", "def gen_khnpw():")
_ns = dict(vars(k96b))
_ns["KHNP_H"] = KHNP_H
exec(_src, _ns)
gen_khnpw = _ns["gen_khnpw"]


if __name__ == "__main__":
    gen_khnpw()
    open("k99a.msrc", "w").write("\n".join(kh.L) + "\n")
