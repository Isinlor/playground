#!/usr/bin/env python3
"""v3 copy of k97a: krmiotrfwp, the restored iota rule ` J `
holds at the restored constant values at every tail (k45f's ` kmiotrf ` with
` krmiotrwp ` in place of ` kmiotr ` : the rule's sides are closed
expressions, ` kmclrl ` , ` kmclrh ` , ` kmclry ` , so their values do not
depend on the tail, ` kdefcl0 ` ).  Writes k107f.msrc."""
import kh
import k92b
import k45f
from k45f import *
from kasm import leaves, tinst, tsub
from kind import tstr
from k107e import KMIOT4P_H as KMIOT4_H, KMIOT4P_C as KMIOT4_C
del kh.L[:]

KTW = k92b.KTW

mS_ = {"S": "s"}
_K4 = set(leaves(KMIOT4_H))
_EX = []
for _H in (k45e.KMCLRL_H, KMCLRH_H, k45e.KMCLR_H):
    for _l in leaves(tinst(_H, mS_)):
        if _l not in _K4 and _l not in _EX:
            _EX.append(_l)
KRMIOTRF_H = (KMIOT4_H, grp(_EX))
WS = lambda e, f: k44x.KIl(e, f, "s", "V")
IOFm = lambda f: "( %s = %s /\\ %s e. %s )" % (WS(RL_, f), WS(RH_, f), WS(RL_, f), WS(RY_, f))
KRMIOTRF_C = "A. f e. %s %s" % (D2, IOFm("f"))
assert KMIOT4_C == "( %s = %s /\\ %s e. %s )" % (WS(RL_, R0), WS(RH_, R0), WS(RL_, R0), WS(RY_, R0))


def gen_krmiotrfwp():
    p = P("krmiotrfwp", "v3: the restored iota rule ` J ` holds at the restored constant values at every tail: its sides are closed ( ` kdefcl0 ` ) and ` krmiotr ` gives it at the tail ` R0 ` .")
    c = Ctx(p, KRMIOTRF_H)
    g = c.get
    kio = kasm.apply(p, c, "krmiotrwp", KMIOT4_H, KMIOT4_C, {})
    mS = {"S": "s"}
    cl = {}
    for (lab, e, H_) in (("kmclrl", RL_, k45e.KMCLRL_H), ("kmclrh", RH_, KMCLRH_H), ("kmclry", RY_, k45e.KMCLR_H)):
        x = kasm.apply(p, c, lab, tinst(H_, mS), CLE(e), {})
        cl[e] = (c.st("simpld", [x], "%s e. KEx" % e), c.st("simprd", [x], CL(e, "(/)")))
    sS, sU = g("s e. %s" % D1), g("V e. %s" % D3)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    W0 = lambda e: WS(e, R0)
    v1, v2 = c.st("simpld", [kio], "%s = %s" % (W0(RL_), W0(RH_))), c.st("simprd", [kio], "%s e. %s" % (W0(RL_), W0(RY_)))
    fv = pick(set(tstr(c.t).split()) | set(KRMIOTRF_C.split()))[0]

    def prove(c2):
        ch = [c.H, c2.H]
        fl = c2.get("%s e. %s" % (fv, D2))
        ee = {}
        for e in (RL_, RH_, RY_):
            eK, eC = up(p, cl[e][0], "%s e. KEx" % e, ch), up(p, cl[e][1], CL(e, "(/)"), ch)
            HY = "( ( %s e. KEx /\\ s e. %s /\\ V e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ %s )" % (e, D1, D3, fv, D2, R0, D2, CL(e, "(/)"))
            h = c2.st("3jca", [c2.st("3jca", [eK, up(p, sS, "s e. %s" % D1, ch), up(p, sU, "V e. %s" % D3, ch)], "( %s e. KEx /\\ s e. %s /\\ V e. %s )" % (e, D1, D3)),
                               c2.st("jca", [fl, up(p, r0, "%s e. %s" % (R0, D2), ch)], "( %s e. %s /\\ %s e. %s )" % (fv, D2, R0, D2)), eC], HY)
            ee[e] = c2.st("syl", [h, p.st("kdefcl0", [], "( %s -> %s = %s )" % (HY, WS(e, fv), W0(e)))], "%s = %s" % (WS(e, fv), W0(e)))
        a = c2.st("eqtr4d", [c2.st("eqtrd", [ee[RL_], up(p, v1, "%s = %s" % (W0(RL_), W0(RH_)), ch)], "%s = %s" % (WS(RL_, fv), W0(RH_))), ee[RH_]],
                  "%s = %s" % (WS(RL_, fv), WS(RH_, fv)))
        b = c2.st("eleqtrrd", [c2.st("eqeltrd", [ee[RL_], up(p, v2, "%s e. %s" % (W0(RL_), W0(RY_)), ch)], "%s e. %s" % (WS(RL_, fv), W0(RY_))), ee[RY_]],
                  "%s e. %s" % (WS(RL_, fv), WS(RY_, fv)))
        return c2.st("jca", [a, b], IOFm(fv))
    ral_intro(p, c, "f", fv, D2, IOFm, prove)
    p.done()


if __name__ == "__main__":
    gen_krmiotrfwp()
    open("k107f.msrc", "w").write("\n".join(kh.L) + "\n")
