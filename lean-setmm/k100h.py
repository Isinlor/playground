#!/usr/bin/env python3
"""v2 (k100, eighth part): ksrcw, the semantic hypotheses of ` KTw ` 's
lemmas for an auxiliary former with a Step 4b container ( ` SNR ` , ` SRC ` ,
` SR1 ` of k24f, k93g) at Step 4c's model ` U ` , at the container's levels
of the auxiliary block's levels or of the level valuation, at the
occurrence's argument's value ( knargw ) and at the recorded constructor
( ` ( M ` j1 ) ` ): instances of their forms for every level valuation,
constructor of the recorded block, parameter valuation at the record's
witness and model that agrees with the old model ` T ` on the old names
(facts of the record, which mention neither ` U ` nor the argument).
Writes k100h.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tsub
from k13b import D1, D3, up, trep
from k13c import ral_intro, rsp_at
from k15b import R0
from k16c import XTl
from k21b import KIv
from k41h import NF, Os
from k44m import grp
from k97h import SGN
from k87h import CSw
from k87i import Ad, Pd, RT, SGt, VT, UL, VUL, OSN, OSb, MMa, DE, AGD, sgn_in
from kn4cw import UF
from kn4c import split_q, split_bin
from k100f import MDOM, GK
import k100g
del kh.L[:]

SW = lambda t: "( S\" ` %s )" % t
LEVN = (lambda z: z, lambda z: tsub(SGN, {"s": z}))
PRE = lambda x: "A. s0 e. %s A. %s e. %s ( %s -> " % (D1, x, MMa, GK(Os(x)))
OJ, MJ = Os("j1"), "( M ` j1 )"
AGU = "A. o e. %s ( T ` o ) = ( u1 ` o )" % DE
GEN = lambda body: "A. t1 e. %s ( %s -> A. l1 e. %s A. d1 e. dom %s A. z1 e. %s A. u1 e. %s ( %s -> %s ) )" % (
    NF, GK("t1"), D1, CSw("t1"), XTl(Ad("t1"), Pd("t1"), R0, "l1", SW("t1")), D3, AGU, body)


def _targets():
    """( target , body , level kind , general form ) for the members of v2's final context that are SNR , SRC , SR1 at the
    argument , written with the constructor j1 ( kplan's canonical name ) ; their general forms"""
    out = []
    for x in UF:
        t = x.split()
        if not (x.startswith(PRE("m")) and "KUt" in t):
            continue
        bm = x[len(PRE("m")):-2]
        # m and s0 are bound only by the leading quantifiers
        binds = lambda v: [i for i in range(len(t) - 2) if t[i + 1] == v and (t[i] in ("A.", "E.", "E!", "iota_", "{") or (t[i] == "(" and t[i + 2] == "e."))]
        assert "j1" not in t and binds("m") == [8] and binds("s0") == [0], (binds("m"), binds("s0"))
        body = tsub(bm, {"m": "j1"})
        lev = [k for k in (0, 1) if SGt(OJ, LEVN[k]("s0")) in body]
        assert len(lev) == 1, x[:200]
        L = LEVN[lev[0]]("s0")
        LV, ZV = SGt(OJ, L), "( %s KCons %s )" % (R0, KIv(RT(OJ), L, R0, "U"))
        g = trep(trep(trep(trep(trep(body, ZV, "z1"), LV, "l1"), MJ, "d1"), OJ, "t1"), "U", "u1")
        assert not set(g.split()) & {"s0", "j1", "m", "U", "s"}, g[:300]
        assert tsub(tsub(tsub(tsub(tsub(g, {"t1": OJ}), {"l1": LV}), {"d1": MJ}), {"z1": ZV}), {"u1": "U"}) == body
        out.append(("%s%s )" % (PRE("j1"), body), body, lev[0], GEN(g)))
    return out


TGT = _targets()
assert len(TGT) == 6 and len(set(t[3] for t in TGT)) == 3
GENS = []
for _t in TGT:
    if _t[3] not in GENS:
        GENS.append(_t[3])
KSRCW_H = grp(GENS + [MDOM(GK), k100g.KSTM[(0, True)], k100g.KSTM[(1, True)], VUL, OSN, AGD, "U e. %s" % D3])
KSRCW_C = tstr(grp([t[0] for t in TGT]))


def gen_ksrcw():
    p = P("ksrcw", "v2: the semantic hypotheses of the conversion for a former with a Step 4b container, at Step 4c's model, at the occurrence's argument and the recorded constructor, from their forms for every parameter valuation at the record's witness and every model that agrees with the old model on the old names.")
    c = Ctx(p, KSRCW_H)
    used = set(c.H.split()) | set(KSRCW_C.split())
    JV = [v for v in ("k1", "v1", "p1", "q1") if v not in used][0]
    assert "s" not in used
    facts = {}

    def peel(cc, lab, st, val, vl):
        """( cc.H -> body [ v := val ] ) from ( cc.H -> A. v e. A body ) and vl : val e. A"""
        v, d, b = split_q(st)
        return rsp_at(p, cc, v, val, d, lambda u: tsub(b, {v: u}), lab, vl), tsub(b, {v: val})

    def mp_guard(cc, lab, st, gl):
        g, X = split_bin(st, "->")
        return cc.st("mpd", [gl, lab], X), X

    for tgt, body, lev, gen in TGT:
        def ps(c2, body=body, lev=lev, gen=gen):
            def pj(c3):
                jM = c3.get("%s e. %s" % (JV, MMa))
                t = Os(JV)
                c4 = Ctx(p, (c3.t, GK(t)))
                gl = c4.get(GK(t))
                nN = c4.st("simpld", [gl], "-. %s e. N" % t)
                jM4 = up(p, jM, "%s e. %s" % (JV, MMa), [c3.H, c4.H])
                tN = rsp_at(p, c4, "o", JV, MMa, OSb, c4.get(OSN), jM4)
                sD = c4.get("s e. %s" % D1)
                L = LEVN[lev]("s")
                LD = sD if lev == 0 else sgn_in(p, c4, "s")
                rv = rsp_at(p, c4, "e", t, NF, lambda u: "( -. %s e. N -> %s e. %s )" % (u, VT(u), UL), c4.get(VUL), tN)
                vu = c4.st("mpd", [nN, rv], "%s e. %s" % (VT(t), UL))
                LV = SGt(t, L)
                sgd = c4.st("syl2anc", [LD, vu, p.st("kusucl", [], "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (L, D1, VT(t), UL, LV, D1))], "%s e. %s" % (LV, D1))
                MJt = "( M ` %s )" % JV
                rm = rsp_at(p, c4, "m", JV, MMa, lambda m: "( %s -> ( M ` %s ) e. dom %s )" % (GK(Os(m)), m, CSw(Os(m))), c4.get(MDOM(GK)), jM4)
                md = c4.st("mpd", [gl, rm], "%s e. dom %s" % (MJt, CSw(t)))
                # the argument at the witness's parameter domain ( knargw )
                KA = k100g.KSTM[(lev, True)]
                ka, kas = peel(c4, c4.get(KA), KA, "s", sD)
                ka, kas = peel(c4, ka, kas, JV, jM4)
                ka, kas = mp_guard(c4, ka, kas, gl)
                ZV = "( %s KCons %s )" % (R0, KIv(RT(t), L, R0, "U"))
                assert kas == "%s e. %s" % (ZV, XTl(Ad(t), Pd(t), R0, LV, SW(t)))
                g, gs = peel(c4, c4.get(gen), gen, t, tN)
                g, gs = mp_guard(c4, g, gs, gl)
                g, gs = peel(c4, g, gs, LV, sgd)
                g, gs = peel(c4, g, gs, MJt, md)
                g, gs = peel(c4, g, gs, ZV, ka)
                g, gs = peel(c4, g, gs, "U", c4.get("U e. %s" % D3))
                g, gs = mp_guard(c4, g, gs, c4.get(AGD))
                BJ = tsub(tsub(body, {"j1": JV}), {"s0": "s"})
                assert gs == BJ, (gs[:300], BJ[:300])
                return p.st("ex", [g], "( %s -> %s )" % (c3.H, "( %s -> %s )" % (GK(t), BJ)))
            return ral_intro(p, c2, "j1", JV, MMa, lambda j: "( %s -> %s )" % (GK(Os(j)), tsub(tsub(body, {"j1": j}), {"s0": "s"})), pj)
        facts[tgt] = ral_intro(p, c, "s0", "s", D1, lambda z, body=body: "A. j1 e. %s ( %s -> %s )" % (MMa, GK(OJ), tsub(body, {"s0": z})), ps)
    kasm.build(p, c, grp([t[0] for t in TGT]), facts)
    p.done()


if __name__ == "__main__":
    gen_ksrcw()
    open("k100h.msrc", "w").write("\n".join(kh.L) + "\n")
