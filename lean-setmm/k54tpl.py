#!/usr/bin/env python3
"""Step 4e (k54tpl): the eta entry of a structure as a template.

For the declaration ` d ` of a structure (one constructor, no indices, not
recursive; 4a's encoding), its recursor's name ` r ` and the levels ` w ` of
its fields' sorts (a map from field index to level), the entry is

  ETA = <. L , <. LHS , <. RHS , TY >. >. >.
  TY  = forall params , S params -> S params
  LHS = fun params s => s
  RHS = fun params s => mk params ( proj_0 s ) ... ( proj_(n-1) s )
  proj_k s = r.{ w k , us } params ( fun x : S params => F_k' [ x / s ] ) ( fun fields => field_k ) s

where ` F_k' ` is the domain of field ` k ` with the earlier fields replaced
by their projections of ` s ` .  The fields' telescope and the application
are built together by a ` seqom ` over the fields whose state is the pair
( remaining telescope , mk params proj_0 ... proj_(k-1) ); a step reads
field ` k ` 's domain off the telescope, builds ` proj_k ` and instantiates
the telescope's body with it ( KInst ).  (A motive written as a beta-redex
over all earlier projections would avoid KInst but grows exponentially
with the number of fields; with KInst a projection appears only where a
later field's domain mentions it.)

The same description is printed as the Metamath definition df-ket and
interpreted here on concrete declarations; run

  python3 -I k54tpl.py FILE.ndjson

to type both sides of the entry of every structure in Type with recgen's
checker (against TY), and to check that each projection has the type of
Lean's own projection and computes the field on a constructor
application."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import k12tpl as KT
from k12tpl import Op, Node, LNode, V, BD, RC, LF, APP, PIn, BV, SUC, Z, ONE, P_, CS, d, fst, snd


class OpE(Op):
    """KInst, KTy (a type with its first binders instantiated), the domain and the body of a Pi, and the
    predecessor ( U. ) of a numeral"""

    def pr(self):
        a = [x.pr() for x in self.args]
        if self.kind == "KInst":
            return "( ( KInst ` %s ) ` <. %s , %s >. )" % (a[0], a[1], a[2])
        if self.kind == "KTy":
            return "( <. %s , %s >. KTy %s )" % (a[0], a[1], a[2])
        if self.kind == "pred":
            return "U. %s" % a[0]
        if self.kind == "PiDom":
            return "( 1st ` ( 2nd ` %s ) )" % a[0]
        if self.kind == "PiBody":
            return "( 2nd ` ( 2nd ` %s ) )" % a[0]
        return Op.pr(self)

    def ev(self, env):
        if self.kind == "KInst":
            e, v, kk = [x.ev(env) for x in self.args]
            return KT.subst0(e, v, kk)
        if self.kind == "KTy":
            e, g, kk = [x.ev(env) for x in self.args]
            for q in range(kk):
                assert e[0] == "P", e[0]
                e = KT.subst0(e[2], g(q), 0)
            return e
        if self.kind == "pred":
            return max(self.args[0].ev(env) - 1, 0)
        if self.kind in ("PiDom", "PiBody"):
            e = self.args[0].ev(env)
            assert e[0] == "P", e[0]
            return e[1] if self.kind == "PiDom" else e[2]
        return Op.ev(self, env)


r, w = V("r"), V("w")
i, k, y = V("i'"), V("k'"), V("y'")         # bound variables of the definition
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


def RLV(kk):
    """the recursor's level list: the motive's level ( w ` kk ) , then the structure's levels"""
    return Op("mpt_om", "i'", Op("ifz", i, Op("fv", w, kk), LNode("p", OpE("pred", i))))


GP = Op("mpt_om", "j'", Node("b", Op("KSb", P_, V("j'"))))   # the parameters as bound variables under s
T0 = OpE("KTy", C_, GP, P_)          # the fields' telescope over the parameters and s


def PROJ(kk, T):
    """proj_kk s in the context ( params , s ) , T the telescope from field kk on"""
    rec = BA(Node("c", r, RLV(kk)), ONE, P_)
    mot = Node("l", SPS(ONE), LF(OpE("PiDom", T), ONE, ONE))
    mnr = PL(RC(T0, NF, BV(Op("KSb", NF, SUC(kk)))), NF)
    return APP(APP(APP(rec, mot), mnr), BV(Z))


STEP = Op("pair", OpE("KInst", OpE("PiBody", fst(y)), PROJ(k, fst(y)), Z), APP(snd(y), PROJ(k, fst(y))))
SEQ = Op("seqom", "k'", "y'", STEP, Op("pair", T0, BA(Node("c", MK, IDL), ONE, P_)), NF)
TY = RC(A_, P_, PIn(SPS(Z), SPS(ONE)))
LHS = PL(RC(A_, P_, PIn(SPS(Z), BV(Z))), SUC(P_))
RHS = PL(RC(A_, P_, PIn(SPS(Z), snd(SEQ))), SUC(P_))
ETA = Op("pair", V("L"), Op("pair", LHS, Op("pair", RHS, TY)))


# ------------------------------------------------------------------ check against an export
def field_levels(ck, C, p, n):
    """the levels of the fields' sorts, with fresh variables for the parameters and earlier fields"""
    import recgen as R
    tc = ck.tc
    e = C
    for _ in range(p):
        e = tc.whnf(e)
        e = R.inst1(e[2], tc.cx.fresh(e[1]))
    out = []
    for _ in range(n):
        e = tc.whnf(e)
        out.append(tc.sort_of(e[1]))
        e = R.inst1(e[2], tc.cx.fresh(e[1]))
    return out


def checker(ex):
    """k17tpl's checker, with projections of stuck terms compared componentwise"""
    import k17tpl

    class CheckerJ(k17tpl.Checker):
        def conv(self, a, b, depth=0):
            if k17tpl.Checker.conv(self, a, b, depth):
                return True
            if depth > 64:
                return False
            a2, b2 = self.tc.whnf(a), self.tc.whnf(b)
            if a2[0] == "j" and b2[0] == "j":
                return a2[1] == b2[1] and a2[2] == b2[2] and self.conv(a2[3], b2[3], depth + 1)
            if a2[0] == "a" and b2[0] == "a":
                ha, xa = self.R.app_spine(a2)
                hb, xb = self.R.app_spine(b2)
                return len(xa) == len(xb) and self.conv(ha, hb, depth + 1) and all(
                    self.conv(x, y, depth + 1) for x, y in zip(xa, xb))
            return False
    return CheckerJ(ex)


def main(path):
    import recgen as R
    import gen4a as G4
    from k17tpl import nf
    Checker = checker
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
        sub = {u: ("p", kk) for kk, u in enumerate(lps)}
        A = G4.strip_ann(KT.zeta(R.e_inst_levels(ex.expr(t["type"]), sub)), p)
        c = b["ctors"][0]
        C = KT.zeta(R.e_inst_levels(ex.expr(c["type"]), sub))
        C = G4.repl_cod(C, p, G4.strip_ann(G4.body(C, p), c["numFields"]))
        nf_ = c["numFields"]
        rec = b["recs"][0]
        rname = N[rec["name"]]
        rlps = [N[x] for x in rec["levelParams"]]
        if len(rlps) != len(lps) + 1:
            skipped += 1          # a structure in Prop: eta follows from proof irrelevance
            continue
        D = ((I, A), ((p, 0), (1, [(N[c["name"]], (C, nf_))])))
        nl = {I: len(lps), rname: len(rlps), N[c["name"]]: len(lps)}

        def nlev(name):
            return nl.get(name) if name in nl else len(ex.consts[name]["lps"])
        ck = Checker(ex)
        ws = field_levels(ck, C, p, nf_)
        env = {"d": D, "r": rname, "w": lambda kk: ws[kk], "L": len(lps)}
        Y = KT.to_ast(TY.ev(env), nlev)
        L = KT.to_ast(LHS.ev(env), nlev)
        Rh = KT.to_ast(RHS.ev(env), nlev)
        good = True
        try:
            ck = Checker(ex)
            ck.check(Y)
            tL, tR = ck.check(L), ck.check(Rh)
            if not (ck.conv(tL, Y) and ck.conv(tR, Y)):
                print("TYPE DIFF", I)
                good = False
        except (TypeError, AssertionError, ValueError, KeyError, IndexError) as er:
            print("ILL-TYPED", I, er)
            good = False
        if good:
            # under the parameters and s: each projection has the type of Lean's projection, and on
            # a constructor application it computes the field
            tc = R.TC(ex)
            ck = Checker(ex)
            ck.tc = tc
            body = Rh
            fvs = []
            for _ in range(p + 1):
                fv = tc.cx.fresh(body[1])
                fvs.append(fv)
                body = R.inst1(body[2], fv)
            h, args = R.app_spine(body)
            projs = args[p:]
            s = fvs[-1]

            def tr(e):
                """Lean's projections of s read as the projections built here"""
                t_ = e[0]
                if t_ == "j" and e[1] == I and e[3] == s:
                    return projs[e[2]]
                if t_ in ("a", "l", "P"):
                    return (t_, tr(e[1]), tr(e[2]))
                if t_ == "j":
                    return ("j", e[1], e[2], tr(e[3]))
                return e
            for kk, pr in enumerate(projs):
                if not ck.conv(ck.check(pr), tr(KT.zeta(tc.infer(("j", I, kk, s))))):
                    print("PROJ TYPE DIFF", I, kk)
                    good = False
            # s := mk params fields , with fresh fields of the constructor's field types
            ctyp = tc.const_type(N[c["name"]], tuple(("p", q) for q in range(len(lps))))
            for a in fvs[:p]:
                ctyp = R.inst1(tc.whnf(ctyp)[2], a)
            fields = []
            for _ in range(nf_):
                ctyp = tc.whnf(ctyp)
                fv = tc.cx.fresh(ctyp[1])
                fields.append(fv)
                ctyp = R.inst1(ctyp[2], fv)
            mkv = R.mk_app(("c", N[c["name"]], tuple(("p", q) for q in range(len(lps)))), fvs[:p] + fields)
            for kk, pr in enumerate(projs):
                pv = R.abstract(pr, [s])
                if nf(tc.whnf(R.inst1(pv, mkv))) != nf(fields[kk]):
                    print("PROJ IOTA DIFF", I, kk)
                    good = False
            if good:
                ok += 1
            else:
                bad += 1
        else:
            bad += 1
    print("structures in Type, eta entry: %d agree, %d differ (%d in Prop skipped)" % (ok, bad, skipped))
    return bad


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(1 if main(sys.argv[1]) else 0)
