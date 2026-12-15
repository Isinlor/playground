#!/usr/bin/env python3
"""Step 4d (k80, fifth part): krmiorsth, ` krmiorst ` with its hypothesis
` HMQ ` discharged by ` khmqall ` from the minor premise's ` HC ` and the
inverse conversion ` HJI ` at the owner.  Writes k80e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k79w import HMQ, repl
from k79y import KRMIORST_H, KRMIORST_C
from k80c import HCJ, HJI
from k80d import KHMA_H, KHMA_C
del kh.L[:]

assert HMQ in leaves(KRMIORST_H)
KRMH_H = repl(KRMIORST_H, HMQ, (HCJ, HJI))
KRMH_C = KRMIORST_C


def gen_krmiorsth():
    p = P("krmiorsth", "v1: the restored iota rule ` J ` of a nested block holds at the new constant values at every tail, from the minor premise's ` HC ` .")
    c = Ctx(p, KRMH_H)
    hmq = kasm.apply(p, c, "khmqall", KHMA_H, KHMA_C, {})
    kasm.apply(p, c, "krmiorst", KRMIORST_H, KRMIORST_C, {HMQ: hmq})
    p.done()


if __name__ == "__main__":
    gen_krmiorsth()
    open("k80e.msrc", "w").write("\n".join(kh.L) + "\n")
