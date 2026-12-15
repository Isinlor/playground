#!/usr/bin/env python3
"""Step 4d (k80, fourth part): khmqall, ` krmiotr ` 's ` HMQ ` : at every rule
valuation the major premise's value at the restored constant values lies in
the owner's value and converts to its value at the auxiliary model on the
converted valuation ( ` krcnv ` and ` khmq ` at each rule valuation).
Writes k80d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import up
from k13c import ral_intro
from k77b import KRCNV_H, KRCNV_C
from k79s import KRRHS_H, CN, XTU, XTw
from k79w import HMQ, HMQb, repl
from k80c import KHMQ_H, KHMQ_C, OJD, HCJ, HJI
del kh.L[:]

WX = "w0 e. %s" % XTw
CNX = "%s e. %s" % (CN, XTU)
assert WX in leaves(KRRHS_H) and CNX in leaves(KRRHS_H)
KHMA_H = (repl(repl(KRRHS_H, WX, OJD), CNX, HJI), HCJ)
KHMA_C = HMQ
assert KHMQ_C == HMQb("w0")
_TK = set(tstr(KHMA_H).split())
FR_ = "m1"
assert FR_ not in _TK and "w0" not in [t for l in leaves(KHMA_H) for t in l.split()]


def gen_khmqall():
    p = P("khmqall", "v1: at every rule valuation the major premise's value at the restored constant values lies in the owner's value and converts to its value at the auxiliary model.")
    c = Ctx(p, KHMA_H)

    def prove(c2):
        m = {"w0": FR_}
        fx = c2.get("%s e. %s" % (FR_, XTw))
        HC_, CC_ = tinst(tinst(KRCNV_H, {"R": "G"}), m), tinst(KRCNV_C, m)
        cx = kasm.apply(p, c2, "krcnv", HC_, CC_, {"%s e. %s" % (FR_, XTw): fx})
        return kasm.apply(p, c2, "khmq", tinst(KHMQ_H, m), tinst(KHMQ_C, m), {"%s e. %s" % (FR_, XTw): fx, CC_: cx})
    ral_intro(p, c, "w0", FR_, XTw, HMQb, prove)
    p.done()


if __name__ == "__main__":
    gen_khmqall()
    open("k80d.msrc", "w").write("\n".join(kh.L) + "\n")
