#!/usr/bin/env python3
"""v2 copy of Step 4d (k80, fifth part): krmiorsthw, ` krmiorstw ` with its hypothesis
` HMQ ` discharged by ` khmqallw ` from the minor premise's ` HC ` and the
inverse conversion ` HJI ` at the owner.  Writes k97f.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k96z import HMQ, repl
from k97b import KRMIORST_H, KRMIORST_C
from k97d import HCJ, HJI
from k97e import KHMA_H, KHMA_C
del kh.L[:]

KTW = k92b.KTW

assert HMQ in leaves(KRMIORST_H)
KRMH_H = repl(KRMIORST_H, HMQ, (HCJ, HJI))
KRMH_C = KRMIORST_C


def gen_krmiorsthw():
    p = P("krmiorsthw", "v2: the restored iota rule ` J ` of a nested block holds at the new constant values at every tail, from the minor premise's ` HC ` .")
    c = Ctx(p, KRMH_H)
    hmq = kasm.apply(p, c, "khmqallw", KHMA_H, KHMA_C, {})
    kasm.apply(p, c, "krmiorstw", KRMIORST_H, KRMIORST_C, {HMQ: hmq})
    p.done()


if __name__ == "__main__":
    gen_krmiorsthw()
    open("k97f.msrc", "w").write("\n".join(kh.L) + "\n")
