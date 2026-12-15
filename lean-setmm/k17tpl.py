#!/usr/bin/env python3
"""The iota rules of Step 4a as templates (k17): for constructor ` j ` of the
inductive described by ` d ` and a recursor name ` r `, the left side

  KRl = fun params motive minors fields =>
          r.{us} params motive minors indices_j ( c_j.{us} params fields )

and the common type

  KRy = forall params motive minors fields, motive indices_j ( c_j params fields )

of the rule ` KRl == KRh ` (KRh is the right side of k12tpl.py).  The same
description is printed as df-krl and df-kry (k17spec.py) and interpreted here
on concrete declarations; run  python3 -I k17tpl.py FILE.ndjson  to type both
sides of every rule with recgen's checker and compare with KRy."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import k12tpl as KT
from k12tpl import Op, Node, LNode, V, BA, BD, RC, RS, LF, APP, PIn, ADD, SUC, Z, A1, MT, CHAIN, P_, M_, ctor, i, j

r = V("r")
IDL = Op("mpt_om", "i", LNode("p", i))     # the identity level list of the recursor
REC = Node("c", r, IDL)


def TEL(X):
    """forall params motive minors fields_j, X"""
    cj, Cj, fj = ctor(j)
    LFj = LF(BD(Cj, P_), SUC(M_), Z)
    return RC(A1, P_, PIn(MT, CHAIN(RC(LFj, fj, X))))


def parts():
    cj, Cj, fj = ctor(j)
    LFj = LF(BD(Cj, P_), SUC(M_), Z)
    MAJ = BA(BA(Node("c", cj, KT.US), SUC(ADD(fj, M_)), P_), Z, fj)
    COD = BD(LFj, fj)
    LB = APP(RS(COD, KT.Q_, BA(REC, fj, SUC(ADD(P_, M_)))), MAJ)
    YB = APP(RS(COD, KT.Q_, KT.BV(ADD(fj, M_))), MAJ)
    NJ = ADD(SUC(ADD(P_, M_)), fj)
    return LB, YB, NJ


LB, YB, NJ = parts()
RL = Op("KPl", TEL(LB), NJ)
RY = TEL(YB)

DF_KRL = "KRl = ( r e. _V , d e. _V |-> ( j e. _om |-> %s ) )" % RL.pr()
DF_KRY = "KRy = ( d e. _V , j e. _om |-> %s )" % RY.pr()


# ------------------------------------------------------------------ check against an export
def nf(e):
    """beta normal form with type annotations consumed everywhere (comparison only)"""
    import recgen as R
    t = e[0]
    if t == "a":
        h, args = R.app_spine(e)
        h = nf(h)
        args = [nf(a) for a in args]
        if h[0] == "l":
            body, k = h, 0
            while body[0] == "l" and k < len(args):
                body, k = body[2], k + 1
            return nf(R.mk_app(R.inst(body, list(reversed(args[:k]))), args[k:]))
        return R.cta(R.mk_app(h, args))
    if t in ("l", "P"):
        return (t, nf(R.cta(e[1])), nf(e[2]))
    return e


def lnorm(l):
    """canonical form of a level as a set of (base, offset), bases zero, a
    parameter or an irreducible imax; equal sets mean equivalent levels"""
    t = l[0]
    if t == "z":
        return _lsimp({(("z",), 0)})
    if t == "p":
        return _lsimp({(l, 0)})
    if t == "s":
        return _lsimp({(b, k + 1) for b, k in lnorm(l[1])})
    if t == "m":
        return _lsimp(set(lnorm(l[1])) | set(lnorm(l[2])))
    na, nb = lnorm(l[1]), lnorm(l[2])
    if any(k >= 1 for b, k in nb):
        return _lsimp(set(na) | set(nb))
    if nb == frozenset({(("z",), 0)}):
        return nb
    return _lsimp({(("imax", na, nb), 0)})


def _lsimp(items):
    best = {}
    for b, k in items:
        best[b] = max(k, best.get(b, -1))
    if ("z",) in best and len(best) > 1 and best[("z",)] <= max(k for b, k in best.items() if b != ("z",)):
        del best[("z",)]
    return frozenset(best.items())


class Checker:
    """type inference with argument checking, up to nf"""

    def __init__(self, ex):
        import recgen as R
        self.R = R
        self.tc = R.TC(ex)

    def conv(self, a, b, depth=0):
        """syntactic up to nf, else compare weak head normal forms (delta, beta,
        iota, projections) componentwise"""
        if nf(a) == nf(b):
            return True
        if depth > 64:
            return False
        R, tc = self.R, self.tc
        a2, b2 = tc.whnf(a), tc.whnf(b)
        if a2[0] != b2[0]:
            return False
        if a2[0] in ("P", "l"):
            if not self.conv(a2[1], b2[1], depth + 1):
                return False
            fv = tc.cx.fresh(a2[1])
            return self.conv(R.inst1(a2[2], fv), R.inst1(b2[2], fv), depth + 1)
        if a2[0] == "a":
            ha, xa = R.app_spine(a2)
            hb, xb = R.app_spine(b2)
            return len(xa) == len(xb) and self.conv(ha, hb, depth + 1) and all(
                self.conv(x, y, depth + 1) for x, y in zip(xa, xb))
        if a2[0] == "S":
            return lnorm(a2[1]) == lnorm(b2[1])
        if a2[0] == "c":
            return a2[1] == b2[1] and len(a2[2]) == len(b2[2]) and all(
                lnorm(x) == lnorm(y) for x, y in zip(a2[2], b2[2]))
        return nf(a2) == nf(b2)

    def check(self, e):
        R, tc = self.R, self.tc
        t = e[0]
        if t == "a":
            h, args = R.app_spine(e)
            ft = self.check(h)
            for a in args:
                at = self.check(a)
                ft = tc.whnf(ft)
                assert ft[0] == "P", "function expected"
                if not self.conv(ft[1], at):
                    raise TypeError("argument type mismatch")
                ft = R.inst1(ft[2], a)
            return ft
        if t == "l":
            self.check(e[1])
            fv = tc.cx.fresh(e[1])
            bt = self.check(R.inst1(e[2], fv))
            return R.mk_binding("P", tc.cx, [fv], bt)
        if t == "P":
            self.check(e[1])
            fv = tc.cx.fresh(e[1])
            self.check(R.inst1(e[2], fv))
            return tc.infer(e)
        return tc.infer(e)


def main(path):
    import recgen as R
    import gen4a as G4
    ex = R.Export(path)
    N = ex.names
    ok = bad = 0
    for b in ex.blocks:
        ts = b["types"]
        t = ts[0]
        if len(ts) > 1 or t.get("numNested", 0) or t["isRec"]:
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
        good = True
        for jj in range(len(cs)):
            env = {"d": D, "j": jj, "r": rname}
            L = KT.to_ast(RL.ev(env), nlev)
            Rh = KT.to_ast(KT.RH.ev(env), nlev)
            Y = KT.to_ast(RY.ev(env), nlev)
            try:
                ck = Checker(ex)
                tL = ck.check(L)
                tR = ck.check(Rh)
                ck.check(Y)
            except (TypeError, AssertionError, ValueError, KeyError, IndexError) as er:
                print("ILL-TYPED", I, jj, er)
                good = False
                continue
            if nf(tL) != nf(Y) or nf(tR) != nf(Y):
                print("TYPE DIFF", I, jj, nf(tL) != nf(Y), nf(tR) != nf(Y))
                good = False
            # the kernel's iota step takes the body of the left side to the body of the right side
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
    print("df-krl, df-kry on non-recursive single inductives: %d agree, %d differ" % (ok, bad))
    return bad


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(1 if main(sys.argv[1]) else 0)
