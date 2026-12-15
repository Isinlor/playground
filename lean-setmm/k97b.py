#!/usr/bin/env python3
"""v2 copy of Step 4d (k79, twenty-fifth part): krmiorstw, the restored iota rule ` J `
in the nested environment (the auxiliary rule's terms restored by ` KRst `
with the templates ` M' ` ) holds at the new constant values ` T' ` at
every tail, when the restored constant values ` V ` are ` T' ` updated at
the templates' names by the templates' values ( ` krstsem ` at each side
and the type, then ` krmiotrfw ` at ` V ` ).  Writes k97b.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import D1, D2, D3, up, eq_sub
from k13c import ral_intro, rsp_at
from k15b import R0
from k44v import pick
import k45e
import k45f
from k71b import DQ, TM, TC, TT, KRSTSEM_H, KRSTSEM_C
from k97a import KRMIOTRF_H, KRMIOTRF_C, IOFm, WS, mS_
del kh.L[:]

KTW = k92b.KTW

RL_, RH_, RY_ = k45e.RL_, k45f.RH_, k45e.RY_
CLE = k45e.CLE
mR = {"M": "M'", "T": "T'"}
TTp = tinst(TT, mR)
TRp = lambda x: "( ( KRst ` %s ) ` <. (/) , M' >. )" % x
KIt = lambda e, f: "( ( KI ` %s ) ` <. s , <. %s , T' >. >. )" % (e, f)
IOR = lambda f: "( %s = %s /\\ %s e. %s )" % (KIt(TRp(RL_), f), KIt(TRp(RH_), f), KIt(TRp(RL_), f), KIt(TRp(RY_), f))
KRMIORST_H = (KRMIOTRF_H, (("M' e. %s" % DQ, tinst(TM, mR), tinst(TC, mR)), ("T' e. %s" % D3, "V = %s" % TTp)))
KRMIORST_C = "A. f e. %s %s" % (D2, IOR("f"))
for _v in ("M'", "T'"):
    assert _v not in tstr(KRMIOTRF_H).split()


def gen_krmiorstw():
    p = P("krmiorstw", "v2: the restored iota rule ` J ` of a nested block holds at the new constant values at every tail.")
    c = Ctx(p, KRMIORST_H)
    g = c.get
    io = kasm.apply(p, c, "krmiotrfw", KRMIOTRF_H, KRMIOTRF_C, {})
    cl = {}
    for (lab, e, H_) in (("kmclrl", RL_, k45e.KMCLRL_H), ("kmclrh", RH_, k45f.KMCLRH_H), ("kmclry", RY_, k45e.KMCLR_H)):
        x = kasm.apply(p, c, lab, tinst(H_, mS_), CLE(e), {})
        cl[e] = c.st("simpld", [x], "%s e. KEx" % e)
    tv = c.st("eqcomd", [g("V = %s" % TTp)], "%s = V" % TTp)
    fv, ZV = pick(set(tstr(c.t).split()) | set(KRMIORST_C.split()) | set(KRMIOTRF_C.split()) | set(TTp.split()), 2)

    def prove(c2):
        ch = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch)
        fl = c2.get("%s e. %s" % (fv, D2))
        ee = {}
        for e in (RL_, RH_, RY_):
            KZ = lambda z: "%s = ( ( KI ` %s ) ` <. %s , <. %s , %s >. >. )" % (tinst(KIt(TRp(e), fv), {"s": z}), e, z, fv, TTp)

            def pz(c3):
                mk = dict(mR, S=ZV, A=e, R=fv)
                HK, CKs = tinst(KRSTSEM_H, mk), tinst(KRSTSEM_C, mk)
                assert CKs == KZ(ZV)
                ch3 = [c.H, c2.H, c3.H]
                return kasm.apply(p, c3, "krstsem", HK, CKs, {"%s e. KEx" % e: up(p, cl[e], "%s e. KEx" % e, ch3), "%s e. %s" % (fv, D2): up(p, fl, "%s e. %s" % (fv, D2), [c2.H, c3.H])})
            az = ral_intro(p, c2, ZV, ZV, D1, KZ, pz)
            k0 = rsp_at(p, c2, ZV, "s", D1, KZ, az, c2.get("s e. %s" % D1))
            k1, K1 = eq_sub(p, c2, L2(tv, "%s = V" % TTp), TTp, "V", "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, fv, TTp))
            assert K1 == WS(e, fv)
            ee[e] = c2.st("eqtrd", [k0, k1], "%s = %s" % (KIt(TRp(e), fv), WS(e, fv)))
        iv = rsp_at(p, c2, "f", fv, D2, IOFm, L2(io, KRMIOTRF_C), fl)
        v1 = c2.st("simpld", [iv], "%s = %s" % (WS(RL_, fv), WS(RH_, fv)))
        v2 = c2.st("simprd", [iv], "%s e. %s" % (WS(RL_, fv), WS(RY_, fv)))
        a = c2.st("eqtr4d", [c2.st("eqtrd", [ee[RL_], v1], "%s = %s" % (KIt(TRp(RL_), fv), WS(RH_, fv))), ee[RH_]], "%s = %s" % (KIt(TRp(RL_), fv), KIt(TRp(RH_), fv)))
        b = c2.st("eleqtrrd", [c2.st("eqeltrd", [ee[RL_], v2], "%s e. %s" % (KIt(TRp(RL_), fv), WS(RY_, fv))), ee[RY_]], "%s e. %s" % (KIt(TRp(RL_), fv), KIt(TRp(RY_), fv)))
        return c2.st("jca", [a, b], IOR(fv))
    ral_intro(p, c, "f", fv, D2, IOR, prove)
    p.done()


if __name__ == "__main__":
    gen_krmiorstw()
    open("k97b.msrc", "w").write("\n".join(kh.L) + "\n")
