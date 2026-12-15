#!/usr/bin/env python3
"""v2 (k100, sixth part): knrecw, Step 4c's model ` U ` gives the recorded
blocks' formers and constructors their values, as ` knrec ` does, now with
the auxiliary formers in ` K ` (whose occurrence's block is recorded as a
Step 4b block) apart.  For a former outside ` K ` , the record's facts at
the old model ` T ` (canonical values ` KVi ` , ` KVc ` ) give them at
` U ` as in ` knrec ` ( ` kvinm ` , ` kvcnm ` ).  For a former in ` K ` , the
record's facts at ` T ` with the witness ` ( S" ` t ) ` : the former's value
` KVib ` at the witness, which ` U ` keeps (agreement on the old names), and
the constructors' values ` KVcb ` at the witness and ` T ` , which ` U `
gives at the witness and ` U ` ( ` kvcbnm ` , the names the constructors'
binder domains mention being old names).  Writes k100f.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D3, up
from k13c import ral_intro, rsp_at
from k15b import VI, VC
from k19a import PM
from k20a import KVCNM_H, KVCNM
from k24a import VIB, VCB
from k32a import KVCBNM_H, KVCBNM_C
from k33a import split_tree
from k41h import NF, Os
from k44m import grp
from k87h import KVINM_H, KVINM_C, V_LV, C_LV, mD, WB, Iw, CSw, cw, DE, MMa, AGD, OSN, OSb
from k91a import CB4t, CB4A
from kn4c import split_q, split_bin
del kh.L[:]

GN = lambda t: "( -. %s e. N /\\ -. %s e. K )" % (t, t)
GK = lambda t: "( -. %s e. N /\\ %s e. K )" % (t, t)
RGg = lambda G, X: "A. t1 e. %s ( %s -> %s )" % (NF, G("t1"), X)
RGCg = lambda G, X: RGg(G, "A. d1 e. dom %s %s" % (CSw("t1"), X))
SW = lambda t: "( S\" ` %s )" % t
MDb = lambda G, j: "( %s -> ( M ` %s ) e. dom %s )" % (G(Os(j)), j, CSw(Os(j)))
MDOM = lambda G: "A. m e. %s %s" % (MMa, MDb(G, "m"))
DEPO = "%s e. ~P _om" % DE
# outside K : knrec's record facts with the guard GN
REC_Vn = [RGg(GN, tinst(l, mD("t1"))) for l in V_LV]
REC_Cn = [RGCg(GN, tinst(l, dict(mD("t1"), J="d1"))) for l in C_LV]
RECIn = RGg(GN, "%s e. %s" % (Iw("t1"), DE))
RECTn = RGg(GN, "( T ` %s ) = %s" % (Iw("t1"), VI(WB("t1"), "T")))
RECCNn = RGCg(GN, "%s e. %s" % (cw("t1", "d1"), DE))
RECTCn = RGCg(GN, "( T ` %s ) = %s" % (cw("t1", "d1"), VC(WB("t1"), "d1", "T")))
# in K : the Step 4b record's facts at the witness ( k91a's REC4b , with the names DE )
RECIk = RGg(GK, "%s e. %s" % (Iw("t1"), DE))
RECTk = RGg(GK, "( T ` %s ) = %s" % (Iw("t1"), VIB(WB("t1"), SW("t1"))))
RECCNk = RGCg(GK, "%s e. %s" % (cw("t1", "d1"), DE))
RECTCk = RGCg(GK, "( T ` %s ) = %s" % (cw("t1", "d1"), VCB(WB("t1"), "d1", SW("t1"), "T")))
CB4k = RGg(GK, CB4A(WB("t1"), DE))
assert CB4A(WB("t1"), DE) == "A. d1 e. dom %s %s" % (CSw("t1"), tstr(CB4t(WB("t1"), "d1", DE)))
KNRECW_H = grp(["T e. %s" % D3, "U e. %s" % D3, "%s e. %s" % (DE, PM), DEPO, AGD, OSN, MDOM(GN), MDOM(GK)] + REC_Vn + [RECIn, RECTn] + REC_Cn
               + [RECCNn, RECTCn, RECIk, RECTk, RECCNk, RECTCk, CB4k])
B9n = lambda t: "( %s -> ( U ` %s ) = %s )" % (GN(t), Iw(t), VI(WB(t), "U"))
B9k = lambda t: "( %s -> ( U ` %s ) = %s )" % (GK(t), Iw(t), VIB(WB(t), SW(t)))
B7n = lambda j: "( %s -> ( U ` %s ) = %s )" % (GN(Os(j)), cw(Os(j), "( M ` %s )" % j), VC(WB(Os(j)), "( M ` %s )" % j, "U"))
B7k = lambda j: "( %s -> ( U ` %s ) = %s )" % (GK(Os(j)), cw(Os(j), "( M ` %s )" % j), VCB(WB(Os(j)), "( M ` %s )" % j, SW(Os(j)), "U"))
S9n, S9k = ["A. t1 e. %s %s" % (NF, B(("t1"))) for B in (B9n, B9k)]
S14n, S14k = ["A. j1 e. %s %s" % (MMa, B(Os("j1"))) for B in (B9n, B9k)]
S7n, S7k = ["A. j1 e. %s %s" % (MMa, B("j1")) for B in (B7n, B7k)]
KNRECW_C = tstr(grp([S9n, S9k, S14n, S14k, S7n, S7k]))


def gen_knrecw():
    p = P("knrecw", "v2: Step 4c's model gives the recorded blocks' formers and constructors their values, as the old model does: the canonical values for a former without a Step 4b container, the values at the record's witness for a former with one.")
    c = Ctx(p, KNRECW_H)
    used = set(c.H.split()) | set(KNRECW_C.split())
    TV, JV = [v for v in ("k1", "v1", "p1", "q1") if v not in used][:2]

    def at_t(cc, G, gl, tN, Q, t):
        """( cc.H -> X ( t ) ) from Q = RGg ( G , X ( t1 ) ) , the guard gl : G ( t ) and tN : t e. NF in cc"""
        v, d, body = split_q(Q)
        g, X = split_bin(body, "->")
        assert g == G("t1")
        r = rsp_at(p, cc, "t1", t, NF, lambda u: "( %s -> %s )" % (G(u), tsub(X, {"t1": u})), cc.get(Q), tN)
        return cc.st("mpd", [gl, r], tsub(X, {"t1": t})), tsub(X, {"t1": t})

    def at_c(cc, lab, st, j, jl):
        """from ( cc.H -> A. d1 e. A X ( d1 ) ) the instance at j ( jl : j e. A )"""
        v, d, body = split_q(st)
        return rsp_at(p, cc, "d1", j, d, lambda u: tsub(body, {"d1": u}), lab, jl), tsub(body, {"d1": j})

    def ag_at(cc, x, xD):
        """( cc.H -> ( T ` x ) = ( U ` x ) ) from xD : x e. DE"""
        return rsp_at(p, cc, "o", x, DE, lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), cc.get(AGD), xD)

    AG1D = "A. u1 e. %s ( T ` u1 ) = ( U ` u1 )" % DE
    cb = p.st("cbvralvw", [p.st("!cong", [], "( o = u1 -> ( ( T ` o ) = ( U ` o ) <-> ( T ` u1 ) = ( U ` u1 ) ) )")], "( %s <-> %s )" % (AGD, AG1D))
    ag1 = c.st("sylib", [c.get(AGD), cb], AG1D)

    def former(G, B, value):
        def pt(c2):
            tN = c2.get("%s e. %s" % (TV, NF))
            c3 = Ctx(p, (c2.t, G(TV)))
            gl, tN3 = c3.get(G(TV)), up(p, tN, "%s e. %s" % (TV, NF), [c2.H, c3.H])
            e2 = value(c2, c3, gl, tN3)
            return p.st("ex", [e2], "( %s -> %s )" % (c2.H, B(TV)))
        return ral_intro(p, c, "t1", TV, NF, B, pt)

    def value_n(c2, c3, gl, tN3):
        facts = {}
        for l, Q in zip(V_LV, REC_Vn):
            lab, st = at_t(c3, GN, gl, tN3, Q, TV)
            assert st == tinst(l, mD(TV))
            facts[st] = lab
        facts["%s e. _V" % WB(TV)] = c3.st("a1i", [p.st("fvex", [], "%s e. _V" % WB(TV))], "%s e. _V" % WB(TV))
        facts[AG1D] = up(p, ag1, AG1D, [c.H, c2.H, c3.H])
        vin = kasm.apply(p, c3, "kvinm", tinst(KVINM_H, mD(TV)), tinst(KVINM_C, mD(TV)), facts)
        iD, _ = at_t(c3, GN, gl, tN3, RECIn, TV)
        rt, _ = at_t(c3, GN, gl, tN3, RECTn, TV)
        e1 = c3.st("eqtr3d", [ag_at(c3, Iw(TV), iD), rt], "( U ` %s ) = %s" % (Iw(TV), VI(WB(TV), "T")))
        return c3.st("eqtrd", [e1, vin], "( U ` %s ) = %s" % (Iw(TV), VI(WB(TV), "U")))

    def value_k(c2, c3, gl, tN3):
        iD, _ = at_t(c3, GK, gl, tN3, RECIk, TV)
        rt, _ = at_t(c3, GK, gl, tN3, RECTk, TV)
        return c3.st("eqtr3d", [ag_at(c3, Iw(TV), iD), rt], "( U ` %s ) = %s" % (Iw(TV), VIB(WB(TV), SW(TV))))
    s9n = former(GN, B9n, value_n)
    s9k = former(GK, B9k, value_k)

    def owner(s9, S9, B):
        def pj14(c2):
            jM = c2.get("%s e. %s" % (JV, MMa))
            oN = rsp_at(p, c2, "o", JV, MMa, OSb, c2.get(OSN), jM)
            return rsp_at(p, c2, "t1", Os(JV), NF, B, up(p, s9, S9, [c.H, c2.H]), oN)
        return ral_intro(p, c, "j1", JV, MMa, lambda j: B(Os(j)), pj14)
    s14n, s14k = owner(s9n, S9n, B9n), owner(s9k, S9k, B9k)

    def constructors(G, B7, value):
        def pj7(c2):
            jM = c2.get("%s e. %s" % (JV, MMa))
            oN = rsp_at(p, c2, "o", JV, MMa, OSb, c2.get(OSN), jM)
            c3 = Ctx(p, (c2.t, G(Os(JV))))
            gl, oN3 = c3.get(G(Os(JV))), up(p, oN, OSb(JV), [c2.H, c3.H])
            MJ = "( M ` %s )" % JV
            md = c3.st("mpd", [gl, rsp_at(p, c3, "m", JV, MMa, lambda j: MDb(G, j), c3.get(MDOM(G)), up(p, jM, "%s e. %s" % (JV, MMa), [c2.H, c3.H]))],
                       "%s e. dom %s" % (MJ, CSw(Os(JV))))
            e2 = value(c3, gl, oN3, MJ, md)
            return p.st("ex", [e2], "( %s -> %s )" % (c2.H, B7(JV)))
        return ral_intro(p, c, "j1", JV, MMa, B7, pj7)

    def cvalue_n(c3, gl, oN3, MJ, md):
        mJ = dict(mD(Os(JV)), J=MJ)
        facts = {}
        for l, Q in zip(C_LV, REC_Cn):
            lab, st = at_t(c3, GN, gl, oN3, Q, Os(JV))
            lab2, st2 = at_c(c3, lab, st, MJ, md)
            assert st2 == tinst(l, mJ), (st2[:200], tinst(l, mJ)[:200])
            facts[st2] = lab2
        facts["%s e. _V" % WB(Os(JV))] = c3.st("a1i", [p.st("fvex", [], "%s e. _V" % WB(Os(JV)))], "%s e. _V" % WB(Os(JV)))
        vc = kasm.apply(p, c3, "kvcnm", tinst(KVCNM_H, mJ), tinst(KVCNM, mJ), facts)
        lab, st = at_t(c3, GN, gl, oN3, RECCNn, Os(JV))
        cD, _ = at_c(c3, lab, st, MJ, md)
        CK = cw(Os(JV), MJ)
        lab, st = at_t(c3, GN, gl, oN3, RECTCn, Os(JV))
        rt, _ = at_c(c3, lab, st, MJ, md)
        e1 = c3.st("eqtr3d", [ag_at(c3, CK, cD), rt], "( U ` %s ) = %s" % (CK, VC(WB(Os(JV)), MJ, "T")))
        return c3.st("eqtrd", [e1, vc], "( U ` %s ) = %s" % (CK, VC(WB(Os(JV)), MJ, "U")))

    def cvalue_k(c3, gl, oN3, MJ, md):
        W, SO = WB(Os(JV)), SW(Os(JV))
        lab, st = at_t(c3, GK, gl, oN3, CB4k, Os(JV))
        cbl, cbs = at_c(c3, lab, st, MJ, md)
        CBT = CB4t(W, MJ, DE)
        assert cbs == tstr(CBT)
        facts = split_tree(p, c3, cbl, CBT, {})
        for x in (W, MJ, SO):
            facts["%s e. _V" % x] = c3.st("a1i", [p.st("fvex", [], "%s e. _V" % x)], "%s e. _V" % x)
        facts[DEPO] = c3.get(DEPO)
        mb = {"D": W, "J": MJ, "T": SO, "U": "T", "V": "U", "Y": DE}
        vcb = kasm.apply(p, c3, "kvcbnm", tinst(KVCBNM_H, mb), tinst(KVCBNM_C, mb), facts)
        assert tinst(KVCBNM_C, mb) == "%s = %s" % (VCB(W, MJ, SO, "T"), VCB(W, MJ, SO, "U"))
        lab, st = at_t(c3, GK, gl, oN3, RECCNk, Os(JV))
        cD, _ = at_c(c3, lab, st, MJ, md)
        CK = cw(Os(JV), MJ)
        lab, st = at_t(c3, GK, gl, oN3, RECTCk, Os(JV))
        rt, _ = at_c(c3, lab, st, MJ, md)
        e1 = c3.st("eqtr3d", [ag_at(c3, CK, cD), rt], "( U ` %s ) = %s" % (CK, VCB(W, MJ, SO, "T")))
        return c3.st("eqtrd", [e1, vcb], "( U ` %s ) = %s" % (CK, VCB(W, MJ, SO, "U")))
    s7n = constructors(GN, B7n, cvalue_n)
    s7k = constructors(GK, B7k, cvalue_k)
    kasm.build(p, c, grp([S9n, S9k, S14n, S14k, S7n, S7k]), {S9n: s9n, S9k: s9k, S14n: s14n, S14k: s14k, S7n: s7n, S7k: s7k})
    p.done()


if __name__ == "__main__":
    gen_knrecw()
    open("k100f.msrc", "w").write("\n".join(kh.L) + "\n")
