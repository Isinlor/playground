#!/usr/bin/env python3
"""The recursor of Step 4b (recursive fields) as templates: type, rule right
sides with recursive calls, rule left sides and types.  Printed as the
Metamath definitions df-krtr, df-krhr, df-krlr, df-kryr and interpreted here
on concrete declarations; run  python3 -I k23tpl.py FILE.ndjson  to compare
the recursor type and rule right sides with Lean's export and to type both
sides of every rule (the kernel's iota step must take the left side to the
right side).

A field is recursive when its domain mentions the type former ( KNm ); its
induction hypothesis replaces the domain's codomain (after the domain's
leading binders, counted by the least ` n ` with a non-Pi body) by the motive
at the codomain's indices applied to the field at those binders.  The
induction hypotheses follow the fields, in field order; a ` seqom ` over the
fields carries their number and the binder chain."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import k12tpl as KT
from k12tpl import (Op, Node, V, K, BA, BD, RC, RS, LF, APP, PIn, ADD, SUC, Z, A1, MT, IDXTEL,
                    P_, Q_, M_, I_, US, ctor, fst, snd, i, j, LNode)


def consts(e, out):
    t = e[0]
    if t == "c":
        out.add(e[1])
    elif t in ("a", "l", "P"):
        consts(e[1], out)
        consts(e[2], out)
    return out


class Op2(Op):
    def pr(self):
        k = self.kind
        if k == "npi":
            return "|^| { n e. _om | -. ( 1st ` ( ( KBd ` %s ) ` n ) ) = 5o }" % self.args[0].pr()
        if k == "pidom":    # the domain of a Pi node <. 5o , <. dom , body >. >.
            return "( 1st ` ( 2nd ` %s ) )" % self.args[0].pr()
        if k == "ifnm":     # if the domain mentions only names other than I : a , else b
            B, I, a, b = [x.pr() for x in self.args]
            return "if ( ( ( KNm ` %s ) ` ( _om \\ { %s } ) ) = 1o , %s , %s )" % (B, I, a, b)
        return Op.pr(self)

    def ev(self, env):
        k = self.kind
        if k == "npi":
            e = self.args[0].ev(env)
            c = 0
            while e[0] == "P":
                e, c = e[2], c + 1
            return c
        if k == "pidom":
            e = self.args[0].ev(env)
            assert e[0] == "P"
            return e[1]
        if k == "ifnm":
            B, I, a, b = self.args
            return b.ev(env) if I.ev(env) in consts(B.ev(env), set()) else a.ev(env)
        return Op.ev(self, env)


def NPI(e):
    return Op2("npi", e)


def IFNM(B, a, b):
    return Op2("ifnm", B, I_, a, b)


def SB(a, b):
    return Op("KSb", a, b)


def PAIR(a, b):
    return Op("pair", a, b)


e_, w_ = V("e"), V("w")
r = V("r")
REC = Node("c", r, Op("mpt_om", "i", LNode("p", i)))


def dom_of(L, e):
    """the domain of the binder after e binders of L"""
    return Op2("pidom", BD(L, e))


def MNR(jj):
    """minor premise of constructor jj: fields, induction hypotheses, motive at the constructor"""
    cj, Cj, fj = ctor(jj)
    Lj = LF(BD(Cj, P_), SUC(jj), Z)
    rr = fst(w_)
    Bk = LF(dom_of(Lj, e_), ADD(SB(fj, e_), rr), Z)
    ny = NPI(Bk)
    cod = APP(RS(BD(Bk, ny), Q_, KT.BV(ADD(ADD(ADD(ny, rr), fj), jj))),
              BA(KT.BV(ADD(ADD(ny, rr), SB(fj, SUC(e_)))), Z, ny))
    IH = RC(Bk, ny, cod)
    step = IFNM(dom_of(Lj, e_), w_, PAIR(SUC(rr), RC(snd(w_), rr, PIn(IH, KT.BV(Z)))))
    S = Op("seqom", "e", "w", step, PAIR(Z, Node("b", Z)), fj)
    NR, CH = fst(S), snd(S)
    res = APP(RS(LF(BD(Lj, fj), NR, Z), Q_, KT.BV(ADD(ADD(fj, jj), NR))),
              BA(BA(Node("c", cj, US), SUC(ADD(ADD(fj, jj), NR)), P_), NR, fj))
    return RC(Lj, fj, RC(CH, NR, res))


SEQR = Op("seqom", "k", "y", RC(V("y"), V("k"), PIn(MNR(V("k")), KT.BV(Z))), Node("b", Z), M_)


def CHAINR(X):
    return RC(SEQR, M_, X)


RTR = RC(A1, P_, PIn(MT, CHAINR(IDXTEL)))


def TELR(X):
    """forall params motive minors fields_j, X"""
    cj, Cj, fj = ctor(j)
    LFj = LF(BD(Cj, P_), SUC(M_), Z)
    return RC(A1, P_, PIn(MT, CHAINR(RC(LFj, fj, X))))


def RHSR():
    cj, Cj, fj = ctor(j)
    LFj = LF(BD(Cj, P_), SUC(M_), Z)
    Bk = LF(dom_of(LFj, e_), SB(fj, e_), Z)
    ny = NPI(Bk)
    head = BA(REC, ADD(ny, fj), SUC(ADD(P_, M_)))
    t = APP(RS(BD(Bk, ny), Q_, head), BA(KT.BV(ADD(ny, SB(fj, SUC(e_)))), Z, ny))
    IHT = Op("KPl", RC(Bk, ny, t), ny)
    X0 = BA(KT.BV(ADD(fj, SB(M_, SUC(j)))), Z, fj)
    X = Op("seqom", "e", "w", IFNM(dom_of(LFj, e_), w_, APP(w_, IHT)), X0, fj)
    return Op("KPl", TELR(X), ADD(SUC(ADD(P_, M_)), fj))


def parts():
    cj, Cj, fj = ctor(j)
    LFj = LF(BD(Cj, P_), SUC(M_), Z)
    MAJ = BA(BA(Node("c", cj, US), SUC(ADD(fj, M_)), P_), Z, fj)
    COD = BD(LFj, fj)
    LB = APP(RS(COD, Q_, BA(REC, fj, SUC(ADD(P_, M_)))), MAJ)
    YB = APP(RS(COD, Q_, KT.BV(ADD(fj, M_))), MAJ)
    NJ = ADD(SUC(ADD(P_, M_)), fj)
    return LB, YB, NJ


RHR = RHSR()
LB, YB, NJ = parts()
RLR = Op("KPl", TELR(LB), NJ)
RYR = TELR(YB)

DF_KRTR = "KRtr = ( d e. _V |-> %s )" % RTR.pr()
DF_KRHR = "KRhr = ( r e. _V , d e. _V |-> ( j e. _om |-> %s ) )" % RHR.pr()
DF_KRLR = "KRlr = ( r e. _V , d e. _V |-> ( j e. _om |-> %s ) )" % RLR.pr()
DF_KRYR = "KRyr = ( d e. _V , j e. _om |-> %s )" % RYR.pr()


# ------------------------------------------------------------------ check against an export
def main(path):
    import recgen as R
    import gen4a as G4
    from k17tpl import Checker, nf
    ex = R.Export(path)
    N = ex.names
    ok = bad = skipped = 0
    for b in ex.blocks:
        ts = b["types"]
        t = ts[0]
        if len(ts) > 1 or t.get("numNested", 0):
            skipped += 1
            continue
        I = N[t["name"]]
        lps = [N[x] for x in t["levelParams"]]
        p, q = t["numParams"], t["numIndices"]
        sub = {u: ("p", kk) for kk, u in enumerate(lps)}
        A = G4.strip_ann(KT.zeta(R.e_inst_levels(ex.expr(t["type"]), sub)), p + q)
        cs = []
        for c in b["ctors"]:
            C = KT.zeta(R.e_inst_levels(ex.expr(c["type"]), sub))
            C = G4.repl_cod(C, p, G4.strip_ann(G4.body(C, p), c["numFields"]))
            cs.append((N[c["name"]], (C, c["numFields"])))
        rec = b["recs"][0]
        rname = N[rec["name"]]
        rlps = [N[x] for x in rec["levelParams"]]
        large = len(rlps) == len(lps) + 1
        D = ((I, A), ((p, q), (1 if large else 0, cs)))
        nl = {I: len(lps), rname: len(rlps)}
        for c in b["ctors"]:
            nl[N[c["name"]]] = len(lps)

        def nlev(name):
            return nl.get(name) if name in nl else len(ex.consts[name]["lps"])
        good = KT.to_ast(RTR.ev({"d": D}), nlev) == KT.zeta(R.lp_index(ex.expr(rec["type"]), rlps))
        if not good:
            print("TYPE DIFF", I)
        for jj, er in enumerate(rec["rules"]):
            env = {"d": D, "j": jj, "r": rname}
            Rh = KT.to_ast(RHR.ev(env), nlev)
            if Rh != KT.zeta(R.lp_index(ex.expr(er["rhs"]), rlps)):
                print("RHS DIFF", I, jj)
                good = False
            L = KT.to_ast(RLR.ev(env), nlev)
            Y = KT.to_ast(RYR.ev(env), nlev)
            try:
                ck = Checker(ex)
                tL, tR = ck.check(L), ck.check(Rh)
                ck.check(Y)
            except (TypeError, AssertionError, ValueError, KeyError, IndexError) as er_:
                print("ILL-TYPED", I, jj, er_)
                good = False
                continue
            if nf(tL) != nf(Y) or nf(tR) != nf(Y):
                print("RULE TYPE DIFF", I, jj)
                good = False
            tc = R.TC(ex)
            lb, rb = L, Rh
            while lb[0] == "l":
                assert rb[0] == "l" and lb[1] == rb[1]
                fv = tc.cx.fresh(lb[1])
                lb, rb = R.inst1(lb[2], fv), R.inst1(rb[2], fv)
            if nf(tc.whnf(lb)) != nf(rb):
                print("IOTA DIFF", I, jj)
                good = False
        if good:
            ok += 1
        else:
            bad += 1
    print("df-krtr, df-krhr, df-krlr, df-kryr on single inductives: %d agree, %d differ (%d other blocks skipped)"
          % (ok, bad, skipped))
    return bad


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(1 if main(sys.argv[1]) else 0)
