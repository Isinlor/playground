#!/usr/bin/env python3
"""v3 (k105, sixth part): krectybwp, k96b's ` krectybw ` with parameters:
the typing of a restored recursor with the minor premises converted by
` krcvn2wp ` 's map, from the minor premises' binder facts for every
constructor; the bases of the minor premises hold the parameters'
valuation past the motives ( ` SHZj ` ), which krcvn2wp asks.  Writes
k105f.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import up, eq_sub
from k13c import rsp_at, ral_intro
from k63a import D1, D2, D3
from k105c import NCV, B1, G2
from k105d import A1, A2
from k105d import PQ, IHR, CD, HC, KRCVN2_H, KRCVN_C
from k105e import KRECTY_H, KRECTY_C, HN, HMT, HJ, BRj, MNj, KIa, SHZj
from k41h import NF, Mm
del kh.L[:]

KTW = k92b.KTW

REN = {"v0": "x0", "q0": "x1", "l'": "l1", "p'": "p0", "i": "i0", "u": "u0"}
PCm = lambda j: dict(REN, E=MNj(j), H="( H' ` %s )" % j, F="( F' ` %s )" % j, X="( X' ` %s )" % j, W="( W' ` %s )" % j, P="( P' ` %s )" % j, Q="( Q' ` %s )" % j,
                     O="( O' ` %s )" % j, C="( K' ` %s )" % j, J=j)
PCt = lambda j: tinst((G2, (A1, A2, B1), ((PQ, IHR), (CD, HC), "O e. %s" % NF)), PCm(j))
PCj = lambda j: tstr(PCt(j))
PCF = "A. j e. %s %s" % (Mm, PCj("j"))
Z1_ = "( 1st ` z1 )"
NCVz = tinst(NCV, dict(REN, E=MNj(Z1_), H="( H' ` %s )" % Z1_, X="( X' ` %s )" % Z1_, A="( 1st ` ( 2nd ` z1 ) )", B="( 1st ` ( 2nd ` ( 2nd ` z1 ) ) )", Y="( 2nd ` ( 2nd ` ( 2nd ` z1 ) ) )"))
YT = "( z1 e. _V |-> %s )" % NCVz
KRECTYB_H = (KRECTY_H[0], KRECTY_H[1], (HMT, HJ, PCF))
KRECTYB_C = tinst(KRECTY_C, {"Y'": YT})
assert KRECTY_H[2] == (HMT, HJ, HN)
assert not set(["z1", "x0", "x1", "l1", "p0", "i0", "u0"]) & set(tstr(KRECTY_H).split() + KRECTY_C.split())


def gen_krectybwp():
    p = P("krectybwp", "The typing of a restored recursor with the minor premises converted by ` krcvn2 ` 's map, from the minor premises' binder facts for every constructor.")
    c = Ctx(p, KRECTYB_H)
    om = lambda x: "%s e. _om" % x
    mO, nfO = c.get(om(Mm)), c.get(om(NF))
    HNT = tinst(HN, {"Y'": YT})
    for v in ["j1", "g0", "h0", "y1"]:
        assert v not in c.H.split() and v not in HNT.split(), v

    def leaf_labels(cc, t, lab, out):
        if isinstance(t, str):
            out[t] = lab
            return
        rules = ("simpld", "simprd") if len(t) == 2 else ("simp1d", "simp2d", "simp3d")
        for i, x in enumerate(t):
            leaf_labels(cc, x, cc.st(rules[i], [lab], tstr(x)), out)

    YA = lambda j, a, b, y: "( %s ` <. %s , <. %s , <. %s , %s >. >. >. )" % (YT, j, a, b, y)
    HNy = lambda j, a, b: lambda y: "%s e. ( %s i^i LW )" % (YA(j, a, b, y), KIa(MNj(j), a, "U"))
    HNb = lambda j, a: lambda b: "( ( %s /\\ %s /\\ %s ) -> A. y e. %s %s )" % (BRj(j, a, b), SHZj(j, a), SHZj(j, b), KIa(MNj(j), b, "V"), HNy(j, a, b)("y"))
    HNa = lambda j: lambda a: "A. b e. %s %s" % (D2, HNb(j, a)("b"))
    HNj = lambda j: "A. a e. %s %s" % (D2, HNa(j)("a"))
    assert "A. j e. %s %s" % (Mm, HNj("j")) == HNT

    def pj(c2):
        def pa(c3):
            def pb(c4):
                BRs = (BRj("j1", "g0", "h0"), SHZj("j1", "g0"), SHZj("j1", "h0"))
                c5 = Ctx(p, (c4.t, BRs))

                def py(c6):
                    ch = [c.H, c2.H, c3.H, c4.H, c5.H, c6.H]
                    L = lambda lab, st: up(p, lab, st, ch)
                    j1M = c6.get("j1 e. %s" % Mm)
                    j1O = c6.st("syl2anc", [j1M, L(mO, om(Mm)), p.st("elnn", [], "( ( j1 e. %s /\\ %s e. _om ) -> j1 e. _om )" % (Mm, Mm))], "j1 e. _om")
                    pcj = rsp_at(p, c6, "j", "j1", Mm, PCj, c6.get(PCF), j1M)
                    lv = {}
                    leaf_labels(c6, PCt("j1"), pcj, lv)
                    m2 = dict(PCm("j1"), A="g0", B="h0", Y="y1")
                    Hk, Ck = tinst(KRCVN2_H, m2), tinst(KRCVN_C, m2)
                    lv["j1 e. _om"] = j1O
                    lv[om(NF)] = L(nfO, om(NF))
                    kr = kasm.apply(p, c6, "krcvn2wp", Hk, Ck, lv)
                    NCVi = tinst(NCV, m2)
                    assert Ck == "%s e. ( %s i^i LW )" % (NCVi, KIa(MNj("j1"), "g0", "U")), Ck[:300]
                    # the value of YT at <. j1 , <. g0 , <. h0 , y1 >. >. >.
                    R2 = "<. h0 , y1 >."
                    R1 = "<. g0 , %s >." % R2
                    A6 = "<. j1 , %s >." % R1
                    C6 = tinst(NCVz, {"z1": A6})
                    vx = lambda x: p.st("vex", [], "%s e. _V" % x)
                    ox = lambda x: p.st("opex", [], "%s e. _V" % x)
                    ev = c6.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (YT, YT)), p.st("!cong", [], "( z1 = %s -> %s = %s )" % (A6, NCVz, C6)),
                                           c6.st("a1i", [ox(A6)], "%s e. _V" % A6), c6.st("a1i", [p.st("fvex", [], "%s e. _V" % C6)], "%s e. _V" % C6)], "%s = %s" % (YA("j1", "g0", "h0", "y1"), C6))
                    steps = [("op2nd", [vx("j1"), ox(R1)], "( 2nd ` %s )" % A6, R1), ("op2nd", [vx("g0"), ox(R2)], "( 2nd ` %s )" % R1, R2),
                             ("op1st", [vx("j1"), ox(R1)], "( 1st ` %s )" % A6, "j1"), ("op1st", [vx("g0"), ox(R2)], "( 1st ` %s )" % R1, "g0"),
                             ("op1st", [vx("h0"), vx("y1")], "( 1st ` %s )" % R2, "h0"), ("op2nd", [vx("h0"), vx("y1")], "( 2nd ` %s )" % R2, "y1")]
                    lab, cur = ev, C6
                    for rule, hs, old, new in steps:
                        e1 = c6.st("a1i", [p.st(rule, hs, "%s = %s" % (old, new))], "%s = %s" % (old, new))
                        el, nxt = eq_sub(p, c6, e1, old, new, cur)
                        lab = c6.st("eqtrd", [lab, el], "%s = %s" % (YA("j1", "g0", "h0", "y1"), nxt))
                        cur = nxt
                    assert cur == NCVi, (cur[:300], NCVi[:300])
                    return c6.st("eqeltrd", [lab, kr], HNy("j1", "g0", "h0")("y1"))

                r = ral_intro(p, c5, "y", "y1", KIa(MNj("j1"), "h0", "V"), HNy("j1", "g0", "h0"), py)
                return p.st("ex", [r], "( %s -> %s )" % (c4.H, HNb("j1", "g0")("h0")))
            return ral_intro(p, c3, "b", "h0", D2, HNb("j1", "g0"), pb)
        return ral_intro(p, c2, "a", "g0", D2, HNa("j1"), pa)

    hn = ral_intro(p, c, "j", "j1", Mm, HNj, pj)
    m = {"Y'": YT}
    Hk, Ck = tinst(KRECTY_H, m), tinst(KRECTY_C, m)
    assert Hk[2][2] == HNT and Ck == KRECTYB_C
    kasm.apply(p, c, "krectywp", Hk, Ck, {HNT: hn})
    p.done()


if __name__ == "__main__":
    gen_krectybwp()
    open("k105f.msrc", "w").write("\n".join(kh.L) + "\n")
