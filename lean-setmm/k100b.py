#!/usr/bin/env python3
"""v2 copy of Step 4d (k87, fifth part): facts for the definition of the nested step's
model.  kvcjw: the values given to the original constructors ( ` VCJ ` , the
curried function of ` kontypw ` over the declared type ) are families in ` LW `
over the level valuations ( ` kculwc ` , ` kfcnfdw ` ); kvrtw: so are the
restored recursors' values ( ` VRT ` , ` KCU ` at the first stage's constant
values; ` kifbfd ` , ` krstmd ` ); kgvk: the restored constant values ` V ` give
an auxiliary constructor's name the value of its template (the recorded
constructor at the occurrence's levels and argument), as ` kgv ` does for the
auxiliary formers.  Writes k100b.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, rw
from k13c import ral_intro, rsp_at
from k13c import CU
from k15b import R0
from k16c import KIl
from k20d import CV1
from k40g import KFCB_H
from k41h import NF, Mm, Ks, Os, Ie, Fs
from k44m import grp
from k94b import FCN
from k71b import TT
from k72a import RT, NS, NFM
from k97i import ORC, VCJ, VALJ, VRT, KCURt, V1X, FCNj
from k82c import TTp, H_85, DE
from k98j import HB
from kalpha import alpha
from kn4cw import split_q, conj_parts
import kn4cw
del kh.L[:]

KTW = k92b.KTW

FD = "( LW ^m %s )" % D2
om = lambda x: "%s e. _om" % x
# kvcj : the facts of kncent's context it needs ( written as there )
LF5 = [l for l in kn4cw.KMADM_L if l.startswith("A. o e. %s ( ( 1st ` ( 2nd ` ( 2nd ` ( ( 2nd ` ( 2nd ` D ) ) ` o ) ) ) ) e. _om /\\ " % Mm)]
assert len(LF5) == 1
LF5 = LF5[0]
CJK = "A. j1 e. %s ( C\" ` j1 ) e. KEx" % ORC
KPSC = "A. j1 e. %s %s" % (ORC, KPS('( C" ` j1 )', Fs("j1")))
_FCB = [l for l in leaves(KFCB_H) if l not in ("S e. %s" % D1, "J e. %s" % Mm)]
KVCJ_H = grp(_FCB + ["U e. %s" % D3, "Z e. %s" % D2, CJK, KPSC])
H_VC = "A. j e. %s %s e. %s" % (ORC, VCJ("j"), CV1)
KCULWC_H = ("N e. _om", ((("S e. %s" % D1, "T e. %s" % D3), "F e. %s" % FD), ("E e. KEx", "R e. %s" % D2)), KPS("E", "N"))
KCULWC_C = "%s e. LW" % CU("E", "N", "F", "R")


def mpt_cv1(p, cc, body_fn, allLW):
    """( cc.H -> ( s e. D1 |-> body ( s ) ) e. CV1 ) from ( cc.H -> A. s e. D1 body ( s ) e. LW )"""
    MP = "( s e. %s |-> %s )" % (D1, body_fn("s"))
    fm = p.st("fmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( A. s e. %s %s e. LW <-> %s : %s --> LW )" % (D1, body_fn("s"), MP, D1))
    em = p.st("elmap", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D1)], "( %s e. %s <-> %s : %s --> LW )" % (MP, CV1, MP, D1))
    ff = cc.st("sylib", [allLW, fm], "%s : %s --> LW" % (MP, D1))
    return cc.st("mpbird", [ff, cc.st("a1i", [em], "( %s e. %s <-> %s : %s --> LW )" % (MP, CV1, MP, D1))], "%s e. %s" % (MP, CV1))


def gen_kvcjw():
    p = P("kvcjw", "v2: the values the nested step's model gives the original constructors are families in ` LW ` over the level valuations.")
    c = Ctx(p, KVCJ_H)
    used = set(c.H.split()) | set(H_VC.split())
    JV, SV = [v for v in ("k1", "v1", "p1", "q1", "y1", "z1") if v not in used][:2]

    def pj(c2):
        jO = c2.get("%s e. %s" % (JV, ORC))
        jM = c2.st("syl", [jO, p.st("elrabi", [], "( %s e. %s -> %s e. %s )" % (JV, ORC, JV, Mm))], "%s e. %s" % (JV, Mm))
        f5 = rsp_at(p, c2, "o", JV, Mm, lambda o: tinst(LF5[len("A. o e. %s " % Mm):], {"o": o}), c2.get(LF5), jM)
        fO = c2.st("simp1d" if len(conj_parts(tinst(LF5[len("A. o e. %s " % Mm):], {"o": JV}))) == 3 else "simpld", [f5], om(Fs(JV)))
        cK = rsp_at(p, c2, "j1", JV, ORC, lambda j: '( C" ` %s ) e. KEx' % j, c2.get(CJK), jO)
        kp = rsp_at(p, c2, "j1", JV, ORC, lambda j: KPS('( C" ` %s )' % j, Fs(j)), c2.get(KPSC), jO)
        VJ = lambda s_: tsub(VALJ(JV), {"s": s_})

        def ps(c3):
            sD = c3.get("%s e. %s" % (SV, D1))
            L3 = lambda lab, st: up(p, lab, st, [c2.H, c3.H])
            m = {"S": SV, "J": JV}
            fc = kasm.apply(p, c3, "kfcnfdw", tinst(KFCB_H, m), "%s e. %s" % (tinst(FCN, m), FD), {"%s e. %s" % (SV, D1): sD, "%s e. %s" % (JV, Mm): L3(jM, "%s e. %s" % (JV, Mm))})
            assert tinst(FCN, m) == tsub(FCNj(JV), {"s": SV})
            mk = {"N": Fs(JV), "S": SV, "T": "U", "F": tinst(FCN, m), "E": '( C" ` %s )' % JV, "R": "Z"}
            assert tinst(KCULWC_C, mk) == "%s e. LW" % VJ(SV)
            return kasm.apply(p, c3, "kculwc", tinst(KCULWC_H, mk), tinst(KCULWC_C, mk), {"%s e. %s" % (SV, D1): sD, "%s e. %s" % (tinst(FCN, m), FD): fc, om(Fs(JV)): L3(fO, om(Fs(JV))),
                                                                                        '( C" ` %s ) e. KEx' % JV: L3(cK, '( C" ` %s ) e. KEx' % JV), KPS('( C" ` %s )' % JV, Fs(JV)): L3(kp, KPS('( C" ` %s )' % JV, Fs(JV)))})
        al = ral_intro(p, c2, "s", SV, D1, lambda s_: "%s e. LW" % VJ(s_), ps)
        assert VCJ(JV) == "( s e. %s |-> %s )" % (D1, VJ("s"))
        return mpt_cv1(p, c2, VJ, al)
    ral_intro(p, c, "j", JV, ORC, lambda j: "%s e. %s" % (VCJ(j), CV1), pj)
    p.done()


KPST = "A. t1 e. %s %s" % (NF, KPS(tinst(RT, {"E": "t1"}), NS))
RTK = "A. t1 e. %s ( D KMrt t1 ) e. KEx" % NF
KVRT_H = (("T1 e. %s" % D3, H_85), (om(NF), om(Mm)), (RTK, KPST))
H_VR = "A. t e. %s %s e. %s" % (NF, VRT("t"), CV1)
B0 = R0


def gen_kvrtw():
    p = P("kvrtw", "v2: the values the nested step's model gives the restored recursors are families in ` LW ` over the level valuations.")
    c = Ctx(p, KVRT_H)
    g = c.get
    used = set(c.H.split()) | set(H_VR.split())
    TV, SV = [v for v in ("k1", "v1", "p1", "q1", "y1", "z1") if v not in used and v not in set(VRT("t").split())][:2]
    TTa = tinst(TT, {"M": "M'", "T": "T1"})
    al, AL = alpha(p, TTa, {"o": "w1", "s": "s1"})
    assert AL == V1X
    md = c.st("syl2anc", [g(H_85), g("T1 e. %s" % D3), p.st("krstmd", [], "( ( %s /\\ T1 e. %s ) -> %s e. %s )" % (H_85, D3, TTa, D3))], "%s e. %s" % (TTa, D3))
    v1D = c.st("eqeltrd", [c.st("a1i", [p.st("eqcomi", [al], "%s = %s" % (V1X, TTa))], "%s = %s" % (V1X, TTa)), md], "%s e. %s" % (V1X, D3))
    nmO = c.st("syl2anc", [g(om(NF)), g(om(Mm)), p.st("nnacl", [], "( ( %s /\\ %s ) -> %s e. _om )" % (om(NF), om(Mm), NFM))], "%s e. _om" % NFM)
    nsO = c.st("syl", [nmO, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (NFM, NS))], "%s e. _om" % NS)
    b0D = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (B0, D2))], "%s e. %s" % (B0, D2))

    def pt(c2):
        ch2 = [c.H, c2.H]
        tN = c2.get("%s e. %s" % (TV, NF))
        RTt = tinst(RT, {"E": TV})
        rK = rsp_at(p, c2, "t1", TV, NF, lambda t: "%s e. KEx" % tinst(RT, {"E": t}), c2.get(RTK), tN)
        kp = rsp_at(p, c2, "t1", TV, NF, lambda t: KPS(tinst(RT, {"E": t}), NS), c2.get(KPST), tN)
        K = KCURt(TV)
        PRE = "( ( KCu ` %s ) ` <. %s , <. " % (RTt, NS)
        POST = " , <. s , <. %s , %s >. >. >. >. )" % (B0, V1X)
        assert K.startswith(PRE) and K.endswith(POST)
        BODY = K[len(PRE):-len(POST)]
        KS = lambda s_: tsub(K, {"s": s_})

        def ps(c3):
            ch3 = ch2 + [c3.H]
            sD = c3.get("%s e. %s" % (SV, D1))
            BS = tsub(BODY, {"s": SV})
            bD = c3.st("a1i", [p.st("kifbfd", [], "%s e. %s" % (BS, FD))], "%s e. %s" % (BS, FD))
            mk = {"N": NS, "S": SV, "T": V1X, "F": BS, "E": RTt, "R": B0}
            assert tinst(KCULWC_C, mk) == "%s e. LW" % KS(SV)
            return kasm.apply(p, c3, "kculwc", tinst(KCULWC_H, mk), tinst(KCULWC_C, mk), {"%s e. %s" % (SV, D1): sD, "%s e. %s" % (BS, FD): bD, "%s e. _om" % NS: up(p, nsO, "%s e. _om" % NS, ch3),
                                                                                        "%s e. %s" % (V1X, D3): up(p, v1D, "%s e. %s" % (V1X, D3), ch3), "%s e. KEx" % RTt: up(p, rK, "%s e. KEx" % RTt, [c2.H, c3.H]),
                                                                                        "%s e. %s" % (B0, D2): up(p, b0D, "%s e. %s" % (B0, D2), ch3), KPS(RTt, NS): up(p, kp, KPS(RTt, NS), [c2.H, c3.H])})
        al2 = ral_intro(p, c2, "s", SV, D1, lambda s_: "%s e. LW" % KS(s_), ps)
        assert VRT(TV) == "( s e. %s |-> %s )" % (D1, KS("s"))
        return mpt_cv1(p, c2, KS, al2)
    ral_intro(p, c, "t", TV, NF, lambda t: "%s e. %s" % (VRT(t), CV1), pt)
    p.done()


if __name__ == "__main__":
    gen_kvcjw()
    gen_kvrtw()
    open("k100b.msrc", "w").write("\n".join(kh.L) + "\n")
