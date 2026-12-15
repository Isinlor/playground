#!/usr/bin/env python3
"""v2 copy of Step 4d (k85, seventh part): ksemallw, krmall0's hypothesis ` SEMSALL ` (the
per-level facts for every level valuation ` s ` and constructor ` j1 ` ) with
the preimage map taken at the level valuation, ` L' = ( L" ` s ) ` : from
` ksemjw ` 's hypotheses, quantified over the level valuations ( ` s0 ` ) and
the constructors ( ` j1 ` ) where they mention them, and the two facts whose
values bind a level variable written with it renamed, so that the
hypotheses mention no ` s ` .  Writes k99f.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, up
from k13c import ral_intro, rsp_at
from k44m import grp
from k41h import Mm, NF
from k97h import SEMS, SEMSALL, SGN
from k95a import SGs
from k41h import USp
from k97j import G_R
from k82c import TTp
from k97i import VRT
from k99e import KSEMJ_H, KSEMJ_C
from kfree import free
from kalpha import alpha
del kh.L[:]

KTW = k92b.KTW

LS = "( L\" ` s )"
ML = {"L'": LS}
SV, JV = "s0", "j1"
_LJ = leaves(KSEMJ_H)
_TOK = set(" ".join(_LJ).split())
assert not set([SV, JV, "j0"]) & _TOK
VTT = "V = %s" % TTp
assert VTT in _LJ and G_R in _LJ
SR = [v for v in ("d1", "e1", "g0", "h0", "k0", "k1", "l0", "m0", "p0", "q0", "r0", "w0", "x1", "y1", "z1") if v not in _TOK and v not in set(VTT.split()) | set(G_R.split())][0]
VTT1 = tsub(VTT, {"o": "w1", "s": "s1"})
assert not set(["w1", "s1"]) & set(VTT.split())
G_R1 = tsub(G_R, {"s": SR})
LQ = "( L\" ` s ) = L'"
assert LQ in _LJ
# the hypotheses: each leaf of ksemj with L' at the level valuation, quantified where it mentions s or J
SPEC = {}
NCT = []
SGD = "%s e. %s" % (SGN, D1)
SGQ = "%s = %s" % (SGN, SGs)
for _l in _LJ:
    if _l in (LQ, "s e. %s" % D1, "J e. %s" % Mm, SGD, SGQ):
        continue
    if _l == VTT:
        SPEC[_l] = ("alpha", VTT1)
        NCT.append(VTT1)
        continue
    if _l == G_R:
        SPEC[_l] = ("alphaR", G_R1)
        NCT.append(G_R1)
        continue
    l2 = tinst(_l, ML)
    fs = "s" in l2.split() and free(l2, "s")
    fj = "J" in l2.split()
    assert not ("s" in l2.split() and not fs), l2[:200]
    q = tinst(l2, {"s": SV, "J": JV})
    if fj:
        q = "A. %s e. %s %s" % (JV, Mm, q)
    if fs:
        q = "A. %s e. %s %s" % (SV, D1, q)
    SPEC[_l] = (("s" if fs else "") + ("J" if fj else ""), q)
    if q not in NCT:
        NCT.append(q)
for _q in NCT:
    assert "s" not in _q.split(), _q[:200]
KSALL_H = grp(NCT)
KSALL_C = tinst(SEMSALL, ML)
assert KSALL_C == "A. s e. %s A. %s e. %s %s" % (D1, JV, Mm, tinst(SEMS(JV), ML))


def gen_ksemallw():
    p = P("ksemallw", "v2: krmall0's per-level facts for every level valuation and constructor, with the preimage map at the level valuation.")
    c = Ctx(p, KSALL_H)
    assert "s" not in c.H.split()

    def ps(c2):
        def pj(c3):
            ch = [c.H, c2.H, c3.H]
            sD, jM = c3.get("s e. %s" % D1), c3.get("j0 e. %s" % Mm)
            MJ = dict(ML, J="j0")
            facts = {"s e. %s" % D1: sD, "j0 e. %s" % Mm: jM, tinst(LQ, MJ): c3.st("a1i", [p.st("eqid", [], "%s = %s" % (LS, LS))], "%s = %s" % (LS, LS))}
            # the level valuation's spellings
            SGB = SGs[len("( n e. _om |-> "):-2]
            assert SGs == "( n e. _om |-> %s )" % SGB and SGN == "( n1 e. _om |-> %s )" % tinst(SGB, {"n": "n1"})
            facts[SGQ] = c3.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( n1 = n -> %s = %s )" % (tinst(SGB, {"n": "n1"}), SGB))], SGQ)], SGQ)
            KLO = "( ( KLv ` _om ) ^m _om )"
            us = c3.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
            SGj = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` s ) )" % USp
            sgj = c3.st("syl2anc", [sD, us, p.st("kusucl", [], "( ( s e. %s /\\ %s e. %s ) -> %s e. %s )" % (D1, USp, KLO, SGj, D1))], "%s e. %s" % (SGj, D1))
            assert SGB == "( ( KEv ` ( %s ` n ) ) ` s )" % USp
            ej = p.st("cbvmptv", [p.st("!cong", [], "( j = n1 -> ( ( KEv ` ( %s ` j ) ) ` s ) = %s )" % (USp, tinst(SGB, {"n": "n1"})))], "%s = %s" % (SGj, SGN))
            facts[SGD] = c3.st("eqeltrrd", [c3.st("a1i", [ej], "%s = %s" % (SGj, SGN)), sgj], SGD)
            for l, (kind, q) in SPEC.items():
                target = tinst(l, MJ)
                if kind == "alpha":
                    TT1 = tsub(TTp, {"o": "w1", "s": "s1"})
                    al, AL = alpha(p, TT1, {"w1": "o", "s1": "s"})
                    assert AL == TTp
                    facts[target] = c3.st("eqtrd", [c3.get(VTT1), c3.st("a1i", [al], "%s = %s" % (TT1, TTp))], VTT)
                    continue
                if kind == "alphaR":
                    TVR = [v for v in ("t'", "w'", "x0", "q0", "g1", "h1") if v not in set(c3.H.split()) | set(VRT("t").split())][0]

                    def pt(ct):
                        tN = ct.get("%s e. %s" % (TVR, NF))
                        g1 = rsp_at(p, ct, "t", TVR, NF, lambda t: "( T' ` ( R ` %s ) ) = %s" % (t, tsub(VRT(t), {"s": SR})), ct.get(G_R1), tN)
                        V1 = tsub(VRT(TVR), {"s": SR})
                        al, AL = alpha(p, V1, {SR: "s"})
                        assert AL == VRT(TVR)
                        return ct.st("eqtrd", [g1, ct.st("a1i", [al], "%s = %s" % (V1, VRT(TVR)))], "( T' ` ( R ` %s ) ) = %s" % (TVR, VRT(TVR)))
                    assert G_R == "A. t e. %s ( T' ` ( R ` t ) ) = %s" % (NF, VRT("t"))
                    facts[target] = ral_intro(p, c3, "t", TVR, NF, lambda t: "( T' ` ( R ` %s ) ) = %s" % (t, VRT(t)), pt)
                    continue
                lab = c3.get(q)
                body = q
                if "s" in kind:
                    inner = body[len("A. %s e. %s " % (SV, D1)):]
                    lab = rsp_at(p, c3, SV, "s", D1, lambda v, inner=inner: tinst(inner, {SV: v}), lab, sD)
                    body = tinst(inner, {SV: "s"})
                if "J" in kind:
                    inner = body[len("A. %s e. %s " % (JV, Mm)):]
                    lab = rsp_at(p, c3, JV, "j0", Mm, lambda v, inner=inner: tinst(inner, {JV: v}), lab, jM)
                    body = tinst(inner, {JV: "j0"})
                assert body == target, (body[:200], target[:200])
                facts[target] = lab
            return kasm.apply(p, c3, "ksemjw", tinst(KSEMJ_H, MJ), tinst(KSEMJ_C, MJ), facts)
        return ral_intro(p, c2, JV, "j0", Mm, lambda j: tinst(SEMS(j), ML), pj)
    ral_intro(p, c, "s", "s", D1, lambda s_: tinst(tinst("A. %s e. %s %s" % (JV, Mm, SEMS(JV)), ML), {"s": s_}), ps)
    p.done()


if __name__ == "__main__":
    gen_ksemallw()
    open("k99f.msrc", "w").write("\n".join(kh.L) + "\n")
