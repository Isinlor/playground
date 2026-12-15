#!/usr/bin/env python3
"""The recursors of Step 4c (mutual blocks) as templates: the type of the
recursor of former ` t ` , the rule right sides with recursive calls, the
rule left sides and types.  Printed as Metamath definitions (df-kmrt,
df-kmrh, df-kmrl, df-kmry) and interpreted here on concrete blocks; run
python3 -I k39tpl.py FILE.ndjson  to compare the recursor types and rule
right sides with Lean's export and to type both sides of every rule.

A block is encoded as  <. TS , <. <. P , LG >. , CS >. >.  with
TS : e |-> <. I_e , <. A_e , Q_e >. >.  (the formers, their types and index
counts), LG the large-elimination flag and
CS : j |-> <. K_j , <. C_j , <. F_j , O_j >. >. >.  (the constructors in block
order, with their field counts and owners).  The recursors' names are a map
r : e |-> R_e.  A field is recursive when its domain mentions a former of the
block ( KNm against the names of the formers); its target former is the one
whose name heads the domain's codomain (the head after the spine's
applications, counted as the least ` n ` with a non-application, found by a
` seqom ` over the formers).  Motive ` e ` sits ` n - 1 - e ` binders before the minor
premises ( KSb )."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import k12tpl as KT
from k12tpl import (Op, Node, V, K, BA, BD, RC, RS, LF, APP, PIn, ADD, SUC, Z, LNode, fst, snd, i, j, k, y, d)
from k23tpl import Op2, NPI, SB, PAIR, consts, dom_of

ONE = K("1o", 1)
t_, o_, e_, w_, r_ = V("t"), V("o"), V("e"), V("w"), V("r")
TS = fst(d)
P_ = fst(fst(snd(d)))
LG = snd(fst(snd(d)))
CS = snd(snd(d))
NF = Op("dom", TS)
M_ = Op("dom", CS)
US = Op("ifz", LG, Op("mpt_om", "i", LNode("p", i)), Op("mpt_om", "i", LNode("p", Op("suc", i))))
VL = Op("ifz", LG, LNode("z"), LNode("p", Z))


def I_(e):
    return fst(Op("fv", TS, e))


def A1(e):
    return Op("KInsL", fst(snd(Op("fv", TS, e))), US)


def Q_(e):
    return snd(snd(Op("fv", TS, e)))


def IC(e):
    return Node("c", I_(e), US)


def ctor(jj):
    CJ = Op("fv", CS, jj)
    return fst(CJ), Op("KInsL", fst(snd(CJ)), US), fst(snd(snd(CJ))), snd(snd(snd(CJ)))


def REC(e):
    return Node("c", Op("fv", r_, e), Op("mpt_om", "i", LNode("p", i)))


def BV(x):
    return Node("b", x)


def MOFF(e):
    """n - 1 - e"""
    return SB(NF, SUC(e))


class Op3(Op2):
    def pr(self):
        kd = self.kind
        if kd == "nap":     # the number of applications along the spine of B
            return "|^| { q e. _om | -. ( 1st ` ( %s KSp q ) ) = 3o }" % self.args[0].pr()
        if kd == "ksp":
            return "( %s KSp %s )" % (self.args[0].pr(), self.args[1].pr())
        if kd == "cname":   # the name of a constant <. 2o , <. c , us >. >.
            return "( 1st ` ( 2nd ` %s ) )" % self.args[0].pr()
        if kd == "ifeq":    # if ( a = b , c , e )
            return "if ( %s = %s , %s , %s )" % tuple(x.pr() for x in self.args)
        if kd == "ktg":     # the last former of block d named n ( KTg )
            return "( KTg ` <. %s , %s >. )" % (self.args[0].pr(), self.args[1].pr())
        if kd == "ifnmb":   # if B mentions no former of the block : a , else b
            B, a, b = [x.pr() for x in self.args]
            return "if ( ( ( KNm ` %s ) ` ( _om \\ ran ( o e. %s |-> %s ) ) ) = 1o , %s , %s )" % (B, NF.pr(), I_(o_).pr(), a, b)
        return Op2.pr(self)

    def ev(self, env):
        kd = self.kind
        if kd == "nap":
            B = self.args[0].ev(env)
            c = 0
            while B[0] == "a":
                B, c = B[1], c + 1
            return c
        if kd == "ksp":
            B, c = self.args[0].ev(env), self.args[1].ev(env)
            for _ in range(c):
                assert B[0] == "a"
                B = B[1]
            return B
        if kd == "cname":
            X = self.args[0].ev(env)
            assert X[0] == "c", X
            return X[1]
        if kd == "ifeq":
            a, b, c, e = self.args
            return c.ev(env) if a.ev(env) == b.ev(env) else e.ev(env)
        if kd == "ktg":
            ts, _ = self.args[0].ev(env)
            nm = self.args[1].ev(env)
            res = 0
            for o, (I, _a) in enumerate(ts):
                if I == nm:
                    res = o
            return res
        if kd == "ifnmb":
            B, a, b = self.args
            names = {I for I, _ in TS.ev(env)}
            return b.ev(env) if names & consts(B.ev(env), set()) else a.ev(env)
        return Op2.ev(self, env)


def TGT_NAME(B):
    """the name heading B (after the spine's applications)"""
    return Op3("cname", Op3("ksp", B, Op3("nap", B)))


def KTG_SEQ(NAME):
    """KTg unfolded: the last former named NAME ( seqom over the formers, (/) if none)"""
    return Op("seqom", "o", "a", Op3("ifeq", I_(o_), NAME, o_, V("a")), Z, NF)


def TGT(B):
    """the former whose name heads B: the last former with that name ( KTg )"""
    return Op3("ktg", d, TGT_NAME(B))


def IFNMB(B, a, b):
    return Op3("ifnmb", B, a, b)


def MT(e):
    """the motive of former e, in the context of the parameters and the motives before it"""
    return RC(LF(BD(A1(e), P_), e, Z), Q_(e), PIn(BA(BA(IC(e), ADD(Q_(e), e), P_), Z, Q_(e)), Node("S", VL)))


SEQM = Op("seqom", "k", "y", RC(y, k, PIn(MT(k), BV(Z))), Node("b", Z), NF)


def MOT(X):
    return RC(SEQM, NF, X)


def MNM(jj):
    """minor premise of constructor jj: fields, induction hypotheses, its owner's motive at the constructor"""
    cj, Cj, fj, oj = ctor(jj)
    Lj = LF(BD(Cj, P_), ADD(NF, jj), Z)
    rr = fst(w_)
    Bk = LF(dom_of(Lj, e_), ADD(SB(fj, e_), rr), Z)
    ny = NPI(Bk)
    tg = TGT(BD(Bk, ny))
    cod = APP(RS(BD(Bk, ny), Q_(tg), BV(ADD(ADD(ADD(ADD(ny, rr), fj), jj), MOFF(tg)))),
              BA(BV(ADD(ADD(ny, rr), SB(fj, SUC(e_)))), Z, ny))
    IH = RC(Bk, ny, cod)
    step = IFNMB(dom_of(Lj, e_), w_, PAIR(SUC(rr), RC(snd(w_), rr, PIn(IH, BV(Z)))))
    S = Op("seqom", "e", "w", step, PAIR(Z, Node("b", Z)), fj)
    NR, CH = fst(S), snd(S)
    res = APP(RS(LF(BD(Lj, fj), NR, Z), Q_(oj), BV(ADD(ADD(ADD(fj, jj), NR), MOFF(oj)))),
              BA(BA(Node("c", cj, US), ADD(ADD(ADD(fj, jj), NF), NR), P_), NR, fj))
    return RC(Lj, fj, RC(CH, NR, res))


SEQR = Op("seqom", "k", "y", RC(y, k, PIn(MNM(k), BV(Z))), Node("b", Z), M_)


def CHAINR(X):
    return RC(SEQR, M_, X)


IDXTEL = RC(LF(BD(A1(t_), P_), ADD(NF, M_), Z), Q_(t_),
            PIn(BA(BA(IC(t_), ADD(ADD(Q_(t_), NF), M_), P_), Z, Q_(t_)),
                APP(BA(BV(ADD(ADD(SUC(Q_(t_)), M_), MOFF(t_))), ONE, Q_(t_)), BV(Z))))
RTM = RC(A1(Z), P_, MOT(CHAINR(IDXTEL)))


def TELM(X):
    """forall params motives minors fields_j, X"""
    cj, Cj, fj, oj = ctor(j)
    LFj = LF(BD(Cj, P_), ADD(NF, M_), Z)
    return RC(A1(Z), P_, MOT(CHAINR(RC(LFj, fj, X))))


def RHSM():
    cj, Cj, fj, oj = ctor(j)
    LFj = LF(BD(Cj, P_), ADD(NF, M_), Z)
    Bk = LF(dom_of(LFj, e_), SB(fj, e_), Z)
    ny = NPI(Bk)
    tg = TGT(BD(Bk, ny))
    head = BA(REC(tg), ADD(ny, fj), ADD(ADD(P_, NF), M_))
    t = APP(RS(BD(Bk, ny), Q_(tg), head), BA(BV(ADD(ny, SB(fj, SUC(e_)))), Z, ny))
    IHT = Op("KPl", RC(Bk, ny, t), ny)
    X0 = BA(BV(ADD(fj, SB(M_, SUC(j)))), Z, fj)
    X = Op("seqom", "e", "w", IFNMB(dom_of(LFj, e_), w_, APP(w_, IHT)), X0, fj)
    return Op("KPl", TELM(X), ADD(ADD(ADD(P_, NF), M_), fj))


def parts():
    cj, Cj, fj, oj = ctor(j)
    LFj = LF(BD(Cj, P_), ADD(NF, M_), Z)
    MAJ = BA(BA(Node("c", cj, US), ADD(ADD(fj, M_), NF), P_), Z, fj)
    COD = BD(LFj, fj)
    LB = APP(RS(COD, Q_(oj), BA(REC(oj), fj, ADD(ADD(P_, NF), M_))), MAJ)
    YB = APP(RS(COD, Q_(oj), BV(ADD(ADD(fj, M_), MOFF(oj)))), MAJ)
    NJ = ADD(ADD(ADD(P_, NF), M_), fj)
    return LB, YB, NJ


RHM = RHSM()
LBM, YBM, NJM = parts()
RLM = Op("KPl", TELM(LBM), NJM)
RYM = TELM(YBM)

DF_KMRT = "KMrt = ( d e. _V , t e. _om |-> %s )" % RTM.pr()
DF_KMRH = "KMrh = ( r e. _V , d e. _V |-> ( j e. _om |-> %s ) )" % RHM.pr()
DF_KMRL = "KMrl = ( r e. _V , d e. _V |-> ( j e. _om |-> %s ) )" % RLM.pr()
DF_KMRY = "KMry = ( d e. _V , j e. _om |-> %s )" % RYM.pr()


# ------------------------------------------------------------------ check against an export
def block(ex, b):
    """the encoding of a non-nested block, the recursor names, the level counts"""
    import recgen as R
    import gen4a as G4
    N = ex.names
    ts = b["types"]
    lps = [N[x] for x in ts[0]["levelParams"]]
    p = ts[0]["numParams"]
    sub = {u: ("p", kk) for kk, u in enumerate(lps)}
    TSv = []
    for t in ts:
        q = t["numIndices"]
        A = G4.strip_ann(KT.zeta(R.e_inst_levels(ex.expr(t["type"]), sub)), p + q)
        TSv.append((N[t["name"]], (A, q)))
    cmap = {N[c["name"]]: c for c in b["ctors"]}
    CSv = []
    for o, t in enumerate(ts):
        for cid in t["ctors"]:
            c = cmap[N[cid]]
            C = KT.zeta(R.e_inst_levels(ex.expr(c["type"]), sub))
            C = G4.repl_cod(C, p, G4.strip_ann(G4.body(C, p), c["numFields"]))
            CSv.append((N[c["name"]], (C, (c["numFields"], o))))
    recs = {N[r["name"]]: r for r in b["recs"]}
    rnames = [I + ".rec" for I, _ in TSv]
    rlps = [N[x] for x in recs[rnames[0]]["levelParams"]]
    large = len(rlps) == len(lps) + 1
    D = (TSv, ((p, 1 if large else 0), CSv))
    nl = {}
    for I, _ in TSv:
        nl[I] = len(lps)
        nl[I + ".rec"] = len(rlps)
    for cn, _ in CSv:
        nl[cn] = len(lps)
    return D, rnames, recs, nl


def main(path):
    import recgen as R
    from k17tpl import Checker, nf
    ex = R.Export(path)
    ok = bad = skipped = 0
    for b in ex.blocks:
        ts = b["types"]
        if any(t.get("numNested", 0) for t in ts):
            skipped += 1
            continue
        D, rnames, recs, nl = block(ex, b)
        Is = [I for I, _ in D[0]]

        def nlev(name):
            return nl[name] if name in nl else len(ex.consts[name]["lps"])
        good = True
        rule_ix = {}
        for jj, (cn, (C, (f, o))) in enumerate(D[1][1]):
            rule_ix.setdefault(o, []).append(jj)
        for o, rn in enumerate(rnames):
            rec = recs[rn]
            rlps = [ex.names[x] for x in rec["levelParams"]]
            if KT.to_ast(RTM.ev({"d": D, "t": o}), nlev) != KT.zeta(R.lp_index(ex.expr(rec["type"]), rlps)):
                print("TYPE DIFF", rn)
                good = False
            js = rule_ix.get(o, [])
            if len(js) != len(rec["rules"]):
                print("RULE COUNT DIFF", rn)
                good = False
                continue
            for jj, er in zip(js, rec["rules"]):
                env = {"d": D, "j": jj, "r": rnames}
                Rh = KT.to_ast(RHM.ev(env), nlev)
                if Rh != KT.zeta(R.lp_index(ex.expr(er["rhs"]), rlps)):
                    print("RHS DIFF", rn, jj)
                    good = False
                L = KT.to_ast(RLM.ev(env), nlev)
                Y = KT.to_ast(RYM.ev(env), nlev)
                try:
                    ck = Checker(ex)
                    tL, tR = ck.check(L), ck.check(Rh)
                    ck.check(Y)
                except (TypeError, AssertionError, ValueError, KeyError, IndexError) as er_:
                    print("ILL-TYPED", rn, jj, er_)
                    good = False
                    continue
                if nf(tL) != nf(Y) or nf(tR) != nf(Y):
                    print("RULE TYPE DIFF", rn, jj)
                    good = False
                tc = R.TC(ex)
                lb, rb = L, Rh
                while lb[0] == "l":
                    assert rb[0] == "l" and lb[1] == rb[1]
                    fv = tc.cx.fresh(lb[1])
                    lb, rb = R.inst1(lb[2], fv), R.inst1(rb[2], fv)
                if nf(tc.whnf(lb)) != nf(rb):
                    print("IOTA DIFF", rn, jj)
                    good = False
        if good:
            ok += 1
        else:
            bad += 1
            print("DIFF", Is)
    print("df-kmrt, df-kmrh, df-kmrl, df-kmry on non-nested blocks (mutual or not): %d agree, %d differ (%d nested skipped)"
          % (ok, bad, skipped))
    return bad


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(1 if main(sys.argv[1]) else 0)
