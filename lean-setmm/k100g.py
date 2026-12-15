#!/usr/bin/env python3
"""v2 (k100, seventh part): knargw, the arguments of the nested occurrences
at Step 4c's model ` U ` , as ` knarg ` gives them, with the auxiliary
formers in ` K ` apart: knarg's facts with the guard strengthened, for
the formers outside and in ` K ` ; and in ` K ` , the argument's value
extends ` R0 ` to a valuation of the recorded former's parameter at the
record's witness ( ` ( S" ` t ) ` ): knarg gives it at ` U ` , the
parameter's domain takes the same values at ` U ` and at the old model
` T ` , which agree on the names it mentions ( ` kxtnm ` ), and at ` T `
and at the witness (the record's agreement).  Writes k100g.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k15c import DM
from k16c import XTl
from k21b import KIv
from k33a import split_tree
from k41h import NF, Os
from k44m import grp
from k97h import SGN
from k87i import KNARG_H, KNARG_C, BA, S21, S10, S20, S6, Ad, Pd, Qd, RT, VT, SGt, AGD, OSN, OSb, MMa, DE, UL, VUL, QD0, AKX, KPSA, PD1, sgn_in
from kn4c import split_q, split_bin
del kh.L[:]

GN = lambda t: "( -. %s e. N /\\ -. %s e. K )" % (t, t)
GK = lambda t: "( -. %s e. N /\\ %s e. K )" % (t, t)
SW = lambda t: "( S\" ` %s )" % t
DEPO = "%s e. ~P _om" % DE
NMSb = lambda e, m, y: "A. k e. %s ( ( KNm ` %s ) ` %s ) = 1o" % (m, DM(e, "k"), y)
# kxtnm: reached valuations depend only on the constants the binder domains mention
AGR = "A. o e. Y ( T ` o ) = ( U ` o )"
KXTNM_H = ((("S e. %s" % D1, "R e. %s" % D2), ("T e. %s" % D3, "U e. %s" % D3)), (("E e. KEx", "N e. _om", KPS("E", "N")), ("Y e. ~P _om", AGR, NMSb("E", "N", "Y"))))
KXTNM_C = "%s = %s" % (XTl("E", "N", "R", "S", "T"), XTl("E", "N", "R", "S", "U"))
# the record's facts for a former in K : its parameter domain mentions old names, and takes the same values at T and at the witness
NMSAk = "A. t1 e. %s ( %s -> %s )" % (NF, GK("t1"), NMSb(Ad("t1"), Pd("t1"), DE))
XEQb = lambda z, t: "%s = %s" % (XTl(Ad(t), Pd(t), R0, z, "T"), XTl(Ad(t), Pd(t), R0, z, SW(t)))
XEQk = "A. z0 e. %s A. t1 e. %s ( %s -> %s )" % (D1, NF, GK("t1"), XEQb("z0", "t1"))
KNARGW_H = grp(kasm.leaves(KNARG_H) + [AGD, "T e. %s" % D3, DEPO, NMSAk, XEQk])
ARG = lambda s, t: "( %s KCons %s )" % (R0, KIv(RT(t), s, R0, "U"))
XU = lambda s, t: XTl(Ad(t), Pd(t), R0, SGt(t, s), "U")
XS = lambda s, t: XTl(Ad(t), Pd(t), R0, SGt(t, s), SW(t))
assert BA("s", "t") == "( -. t e. N -> %s e. %s )" % (ARG("s", "t"), XU("s", "t"))
BAk = lambda s, t: "( %s -> %s e. %s )" % (GK(t), ARG(s, t), XS(s, t))
LEVS = (lambda z: z, lambda z: tsub(SGN, {"s": z}))
# knarg's facts: ( lev , owner ) -> statement
SRC = {(0, False): S21, (1, False): S10, (0, True): S20, (1, True): S6}
BQ = lambda lev, owner, z: ("A. j1 e. %s %s" % (MMa, BA(LEVS[lev](z), Os("j1"))) if owner else "A. t1 e. %s %s" % (NF, BA(LEVS[lev](z), "t1")))
BQk = lambda lev, owner, z: ("A. j1 e. %s %s" % (MMa, BAk(LEVS[lev](z), Os("j1"))) if owner else "A. t1 e. %s %s" % (NF, BAk(LEVS[lev](z), "t1")))
for (_l, _o), _s in SRC.items():
    assert _s == "A. s0 e. %s %s" % (D1, BQ(_l, _o, "s0")), (_l, _o)
KSTM = {k: "A. s0 e. %s %s" % (D1, BQk(k[0], k[1], "s0")) for k in SRC}


def guarded(st, newg):
    """st = A. x1 e. A1 ... ( -. t e. N -> X ) with the guard newg ( t )"""
    q = split_q(st)
    if q:
        v, d, b = q
        return "A. %s e. %s %s" % (v, d, guarded(b, newg))
    g0, X = split_bin(st, "->")
    assert g0.startswith("-. ") and g0.endswith(" e. N"), g0
    return "( %s -> %s )" % (newg(g0[3:-5]), X)


def strengthen(p, st, newg):
    """|- ( st -> guarded ( st , newg ) )"""
    q = split_q(st)
    if q:
        v, d, b = q
        return p.st("ralimi", [strengthen(p, b, newg)], "( %s -> %s )" % (st, guarded(st, newg)))
    g0, X = split_bin(st, "->")
    G1 = newg(g0[3:-5])
    return p.st("imim1i", [p.st("simpl", [], "( %s -> %s )" % (G1, g0))], "( ( %s -> %s ) -> ( %s -> %s ) )" % (g0, X, G1, X))


NSTM = {k: guarded(s, GN) for k, s in SRC.items()}
USTM = {k: guarded(s, GK) for k, s in SRC.items()}
ORDER = [(0, False), (1, False), (0, True), (1, True)]
KNARGW_T = grp([NSTM[k] for k in ORDER] + [USTM[k] for k in ORDER] + [KSTM[k] for k in ORDER])
KNARGW_C = tstr(KNARGW_T)


def gen_knargw():
    p = P("knargw", "v2: the argument of each nested occurrence has, at Step 4c's model and every level valuation, a value that extends ` R0 ` to a valuation of the recorded former's parameter at the occurrence's levels, the parameter's domain taken at the record's witness for a former with a Step 4b container.")
    c = Ctx(p, KNARGW_H)
    used = set(c.H.split()) | set(KNARGW_C.split())
    TV, JV = [v for v in ("k1", "v1", "p1", "q1") if v not in used][:2]
    assert "s" not in used
    kn = kasm.apply(p, c, "knarg", KNARG_H, KNARG_C, {})
    fk = split_tree(p, c, kn, grp([S21, S10, S20, S6]), {})
    out = {}
    for k in ORDER:
        out[NSTM[k]] = c.st("syl", [fk[SRC[k]], strengthen(p, SRC[k], GN)], NSTM[k])
        out[USTM[k]] = c.st("syl", [fk[SRC[k]], strengthen(p, SRC[k], GK)], USTM[k])
    r0v = p.st("kr0", [], "%s e. %s" % (R0, D2))
    oe = p.st("ax-mp", [p.st("1on", [], "1o e. On"), p.st("oa0", [], "( 1o e. On -> ( 1o +o (/) ) = 1o )")], "( 1o +o (/) ) = 1o")
    om1 = p.st("1onn", [], "1o e. _om")

    def kform(lev, owner):
        LV = LEVS[lev]

        def ps(c2):
            def pt(c3):
                if owner:
                    jM = c3.get("%s e. %s" % (JV, MMa))
                    t = Os(JV)
                    tN = rsp_at(p, c3, "o", JV, MMa, OSb, c3.get(OSN), jM)
                else:
                    t = TV
                    tN = c3.get("%s e. %s" % (TV, NF))
                c4 = Ctx(p, (c3.t, GK(t)))
                ch = [c.H, c2.H, c3.H, c4.H]
                gl = c4.get(GK(t))
                nN = c4.st("simpld", [gl], "-. %s e. N" % t)
                tN4 = up(p, tN, "%s e. %s" % (t, NF), [c3.H, c4.H])
                sD4 = c4.get("s e. %s" % D1)
                L = LV("s")
                LD = sD4 if lev == 0 else sgn_in(p, c4, "s")
                # knarg's fact at the level valuation and the former
                r1 = rsp_at(p, c4, "s0", "s", D1, lambda z: BQ(lev, owner, z), up(p, fk[SRC[(lev, owner)]], SRC[(lev, owner)], ch), sD4)
                if owner:
                    r2 = rsp_at(p, c4, "j1", JV, MMa, lambda j: BA(L, Os(j)), r1, up(p, jM, "%s e. %s" % (JV, MMa), [c3.H, c4.H]))
                else:
                    r2 = rsp_at(p, c4, "t1", TV, NF, lambda u: BA(L, u), r1, tN4)
                ba = c4.st("mpd", [nN, r2], "%s e. %s" % (ARG(L, t), XU(L, t)))

                def at_n(Q):
                    v, d, body = split_q(Q)
                    g, X = split_bin(body, "->")
                    r = rsp_at(p, c4, v, t, NF, lambda u: "( -. %s e. N -> %s )" % (u, tsub(X, {v: u})), c4.get(Q), tN4)
                    return c4.st("mpd", [nN, r], tsub(X, {v: t}))
                vu, q0, ak, kpa, p1 = at_n(VUL), at_n(QD0), at_n(AKX), at_n(KPSA), at_n(PD1)
                SG = SGt(t, L)
                sgd = c4.st("syl2anc", [LD, vu, p.st("kusucl", [], "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (L, D1, VT(t), UL, SG, D1))], "%s e. %s" % (SG, D1))
                # KPS ( A , P ) from KPSA , QD0 , PD1
                NPQ = "( %s +o %s )" % (Pd(t), Qd(t))
                k1, s1 = rw(p, c4, kpa, KPS(Ad(t), NPQ), p1, Pd(t), "1o")
                k2, s2 = rw(p, c4, k1, s1, q0, Qd(t), "(/)")
                k3, s3 = rw(p, c4, k2, s2, c4.st("a1i", [oe], "( 1o +o (/) ) = 1o"), "( 1o +o (/) )", "1o")
                assert s3 == KPS(Ad(t), "1o")
                k4, s4 = rw(p, c4, k3, s3, c4.st("eqcomd", [p1], "1o = %s" % Pd(t)), "1o", Pd(t))
                assert s4 == KPS(Ad(t), Pd(t))
                pD = c4.st("eqeltrd", [p1, c4.st("a1i", [om1], "1o e. _om")], "%s e. _om" % Pd(t))
                rn = rsp_at(p, c4, "t1", t, NF, lambda u: "( %s -> %s )" % (GK(u), NMSb(Ad(u), Pd(u), DE)), c4.get(NMSAk), tN4)
                nms = c4.st("mpd", [gl, rn], NMSb(Ad(t), Pd(t), DE))
                mx = {"S": SG, "R": R0, "T": "T", "U": "U", "E": Ad(t), "N": Pd(t), "Y": DE}
                facts = {"%s e. %s" % (SG, D1): sgd, "%s e. %s" % (R0, D2): c4.st("a1i", [r0v], "%s e. %s" % (R0, D2)), "%s e. KEx" % Ad(t): ak,
                         "%s e. _om" % Pd(t): pD, KPS(Ad(t), Pd(t)): k4, NMSb(Ad(t), Pd(t), DE): nms}
                assert tinst(NMSb("E", "N", "Y"), mx) == NMSb(Ad(t), Pd(t), DE) and tinst(AGR, mx) == AGD
                XT = XTl(Ad(t), Pd(t), R0, SG, "T")
                kx = kasm.apply(p, c4, "kxtnm", tinst(KXTNM_H, mx), tinst(KXTNM_C, mx), facts)
                assert tinst(KXTNM_C, mx) == "%s = %s" % (XT, XU(L, t))
                rx = rsp_at(p, c4, "z0", SG, D1, lambda z: "A. t1 e. %s ( %s -> %s )" % (NF, GK("t1"), XEQb(z, "t1")), c4.get(XEQk), sgd)
                rx2 = rsp_at(p, c4, "t1", t, NF, lambda u: "( %s -> %s )" % (GK(u), XEQb(SG, u)), rx, tN4)
                xe = c4.st("mpd", [gl, rx2], XEQb(SG, t))
                assert XEQb(SG, t) == "%s = %s" % (XT, XS(L, t))
                eq = c4.st("eqtr3d", [kx, xe], "%s = %s" % (XU(L, t), XS(L, t)))
                res = c4.st("eleqtrd", [ba, eq], "%s e. %s" % (ARG(L, t), XS(L, t)))
                return p.st("ex", [res], "( %s -> %s )" % (c3.H, BAk(L, t)))
            if owner:
                return ral_intro(p, c2, "j1", JV, MMa, lambda j: BAk(LV("s"), Os(j)), pt)
            return ral_intro(p, c2, "t1", TV, NF, lambda u: BAk(LV("s"), u), pt)
        return ral_intro(p, c, "s0", "s", D1, lambda z: BQk(lev, owner, z), ps)
    for k in ORDER:
        out[KSTM[k]] = kform(*k)
    kasm.build(p, c, KNARGW_T, out)
    p.done()


if __name__ == "__main__":
    gen_knargw()
    open("k100g.msrc", "w").write("\n".join(kh.L) + "\n")
