#!/usr/bin/env python3
"""Step 4e (k56tpl): projection constants, their reduction entries and the
eta entry of a structure, as templates.

For the declaration ` d ` of a structure (4a's encoding: one constructor
` mk ` with ` n ` fields, no indices, not recursive, the former's sort not
syntactically zero) and a family ` np ` of fresh names ( ` ( np ` k ) ` the
name of projection ` k ` ), the declaration step adds the constants

  p_k : forall params ( s : S params ) , F_k [ p_j params s / field_j ]   ( k < n )

with the structure's own universe parameters (the type is ` KPy ` : the
domain of the constructor's type after instantiating its parameters by
bound variables and its first ` k ` fields by the earlier projections of
` s ` , with k14's ` KTy ` ), and the entries

  KPr k :  fun params fields => p_k params ( mk params fields )
             == fun params fields => field_k   :  forall params fields , F_k
  KEe   :  fun params s => s
             == fun params s => mk params ( p_0 params s ) ... ( p_(n-1) params s )
             :  forall params , S params -> S params

(Lean's projection reduction and eta for structures; the unit-like rule is
the eta entry with ` n = 0 ` ).  Lean's ` Expr.proj S k e ` is read as
` p_k params e ` .  The same description is printed as the Metamath
definitions of k56 and interpreted here on concrete declarations; run

  python3 -I k56tpl.py FILE.ndjson

to check, for every structure whose sort is not syntactically ` Prop ` ,
with Lean's projections in place of the constants ( ` p_k params e a ... `
read as ` Expr.proj S k e a ... ` ): the type of each constant is the type of Lean's
projection, both sides of each entry have the entry's type (recgen's
checker), and the two sides of each reduction entry are convertible."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import k12tpl as KT
from k12tpl import Op, Node, LNode, V, BD, RC, LF, APP, PIn, BV, SUC, Z, ONE, P_, CS, d, fst, snd
from k54tpl import OpE


class OpF(OpE):
    """if ( a e. b , x , y ) on numerals"""

    def pr(self):
        if self.kind == "ifin":
            a = [x.pr() for x in self.args]
            return "if ( %s e. %s , %s , %s )" % (a[0], a[1], a[2], a[3])
        return OpE.pr(self)

    def ev(self, env):
        if self.kind == "ifin":
            a, b = self.args[0].ev(env), self.args[1].ev(env)
            return self.args[2].ev(env) if a < b else self.args[3].ev(env)
        return OpE.ev(self, env)


npn, kk = V("n"), V("k")                    # the projections' names, the field index
i, y, a = V("i'"), V("y'"), V("a'")         # bound variables of the definitions
I_ = fst(fst(d))
A_ = snd(fst(d))
CJ = Op("fv", CS, Z)
MK = fst(CJ)
C_ = fst(snd(CJ))
NF = snd(snd(CJ))
IDL = Op("mpt_om", "i'", LNode("p", i))
SC = Node("c", I_, IDL)


def BA(h, s, c):
    return KT.BA(h, s, c)


def PL(e, n):
    return Op("KPl", e, n)


def SPS(s):
    """S applied to the parameters, under s further binders"""
    return BA(SC, s, P_)


def PC(j):
    """the constant p_j with the structure's levels"""
    return Node("c", Op("fv", npn, j), IDL)


def PJ(j):
    """p_j params s in the context ( params , s ): the constant applied to the bound variables P ... 0"""
    return BA(PC(j), Z, SUC(P_))


GQ = Op("mpt_om", "a'", OpF("ifin", a, P_, BV(Op("KSb", P_, a)), PJ(Op("KSb", a, P_))))
PY = RC(A_, P_, PIn(SPS(Z), OpE("PiDom", OpE("KTy", C_, GQ, Op("add", P_, kk)))))
NT = Op("add", P_, NF)
MKC = Node("c", MK, IDL)
PRY = RC(C_, NT, LF(OpE("PiDom", BD(C_, Op("add", P_, kk))), Op("KSb", NF, kk), Z))
PRL = PL(RC(C_, NT, APP(BA(PC(kk), NF, P_), BA(MKC, Z, NT))), NT)
PRR = PL(RC(C_, NT, BV(Op("KSb", NF, SUC(kk)))), NT)
MKA = Op("seqom", "j'", "y'", APP(y, PJ(V("j'"))), BA(MKC, ONE, P_), NF)
EY = RC(A_, P_, PIn(SPS(Z), SPS(ONE)))
EL = PL(RC(A_, P_, PIn(SPS(Z), BV(Z))), SUC(P_))
ER = PL(RC(A_, P_, PIn(SPS(Z), MKA)), SUC(P_))


# ------------------------------------------------------------------ check against an export
def read_proj(e, I, nprm, names):
    """p_k params x (a spine with ` nprm + 1 ` arguments) read as Lean's Expr.proj I k x"""
    import recgen as R
    t = e[0]
    if t == "a":
        h, args = R.app_spine(e)
        if h[0] == "c" and h[1] in names:
            assert len(args) > nprm, (h[1], len(args))
            pj = ("j", I, names[h[1]], read_proj(args[nprm], I, nprm, names))
            return R.mk_app(pj, [read_proj(x, I, nprm, names) for x in args[nprm + 1:]])
        return ("a", read_proj(e[1], I, nprm, names), read_proj(e[2], I, nprm, names))
    if t in ("l", "P"):
        return (t, read_proj(e[1], I, nprm, names), read_proj(e[2], I, nprm, names))
    if t == "c":
        assert e[1] not in names, "unapplied projection constant"
    return e


def ev0(l):
    t = l[0]
    if t == "z":
        return 0
    if t == "s":
        return 1 + ev0(l[1])
    if t == "p":
        return 0
    if t == "m":
        return max(ev0(l[1]), ev0(l[2]))
    if t == "i":
        b = ev0(l[2])
        return 0 if b == 0 else max(ev0(l[1]), b)
    raise ValueError(l)


def main(path):
    import recgen as R
    import gen4a as G4
    from k17tpl import nf
    from k54tpl import checker
    ex = R.Export(path)
    N = ex.names
    ok = bad = skipped = 0
    for b in ex.blocks:
        ts = b["types"]
        t = ts[0]
        if len(ts) > 1 or t.get("numNested", 0) or t["isRec"] or len(b["ctors"]) != 1 or t["numIndices"] != 0:
            continue
        I = N[t["name"]]
        lps = [N[x] for x in t["levelParams"]]
        p = t["numParams"]
        sub = {u: ("p", q) for q, u in enumerate(lps)}
        A = G4.strip_ann(KT.zeta(R.e_inst_levels(ex.expr(t["type"]), sub)), p)
        srt = A
        for _ in range(p):
            srt = srt[2]
        if srt[0] != "S" or srt[1][0] == "z":
            skipped += 1          # a structure in Prop: projections are read through the recursor
            continue
        c = b["ctors"][0]
        C = KT.zeta(R.e_inst_levels(ex.expr(c["type"]), sub))
        C = G4.repl_cod(C, p, G4.strip_ann(G4.body(C, p), c["numFields"]))
        nf_ = c["numFields"]
        D = ((I, A), ((p, 0), (1, [(N[c["name"]], (C, nf_))])))
        names = {("PRJ", I, q): q for q in range(nf_)}
        nl = {I: len(lps), N[c["name"]]: len(lps)}
        nl.update({x: len(lps) for x in names})

        def nlev(name):
            return nl[name] if name in nl else len(ex.consts[name]["lps"])
        npf = (lambda q, I=I: ("PRJ", I, q))
        rd = lambda e: read_proj(KT.to_ast(e, nlev), I, p, names)
        good = True
        try:
            ck = checker(ex)
            # the constants' types against Lean's projections
            for q in range(nf_):
                env = {"d": D, "n": npf, "k": q}
                Y = rd(PY.ev(env))
                ck.check(Y)
                tc = ck.tc
                body = Y
                fvs = []
                for _ in range(p + 1):
                    body = tc.whnf(body)
                    fv = tc.cx.fresh(body[1])
                    fvs.append(fv)
                    body = R.inst1(body[2], fv)
                lean = KT.zeta(tc.infer(("j", I, q, fvs[-1])))
                if not ck.conv(body, lean):
                    print("PROJ TYPE DIFF", I, q)
                    good = False
                # the reduction entry
                Ty, Lh, Rh = rd(PRY.ev(env)), rd(PRL.ev(env)), rd(PRR.ev(env))
                ck = checker(ex)
                ck.check(Ty)
                tL, tR = ck.check(Lh), ck.check(Rh)
                if not (ck.conv(tL, Ty) and ck.conv(tR, Ty)):
                    print("RED TYPE DIFF", I, q)
                    good = False
                if not ck.conv(Lh, Rh):
                    print("RED SIDES DIFF", I, q)
                    good = False
            env = {"d": D, "n": npf, "k": 0}
            Ty, Lh, Rh = rd(EY.ev(env)), rd(EL.ev(env)), rd(ER.ev(env))
            ck = checker(ex)
            ck.check(Ty)
            tL, tR = ck.check(Lh), ck.check(Rh)
            if not (ck.conv(tL, Ty) and ck.conv(tR, Ty)):
                print("ETA TYPE DIFF", I)
                good = False
        except (TypeError, AssertionError, ValueError, KeyError, IndexError) as er:
            print("ILL-TYPED", I, er)
            good = False
        if good:
            ok += 1
        else:
            bad += 1
    print("structures not in Prop: %d agree, %d differ (%d in Prop skipped)" % (ok, bad, skipped))
    return bad


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(1 if main(sys.argv[1]) else 0)
