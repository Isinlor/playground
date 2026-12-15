#!/usr/bin/env python3
"""Formal (pure de Bruijn) transcription of the kernel's treatment of a
nested inductive block (Step 4d), run on the nested blocks of a lean4export
file and compared with the recursors the file carries.

Lean's kernel ( inductive.cpp : elim_nested_inductive_fn , restore_nested ,
environment::add_inductive ) does three things with a block whose
constructors mention an existing inductive ` J ` applied to parameters ` Ds `
that mention the block's formers (a nested occurrence ` J Ds is ` ):

1. the auxiliary block: for each new occurrence ` J Ds ` (up to structural
   equality, the block's parameters as free variables) one auxiliary former
   for every former ` J' ` of ` J ` 's mutual block, with type ` J' ` 's type
   at the occurrence's levels with its first parameters instantiated by
   ` Ds ` and abstracted over the block's parameters, and constructors
   copied from ` J' ` 's the same way; the occurrence becomes the auxiliary
   former applied to the block's parameters and the indices ` is ` ; the
   auxiliary constructors are processed in turn (a queue), so occurrences
   inside them become auxiliary formers too;
2. the auxiliary block's recursors, as for any mutual block (gen4c's
   construction): the original formers' recursors keep their names, the
   auxiliary formers' recursors are named ` main.rec_1 ` , ` main.rec_2 ` ,
   ... in the order the auxiliary formers were created;
3. restoring: in the recursors' types and rules an auxiliary former applied
   to parameters ` As ` becomes the occurrence ` J Ds ` at ` As ` , and an
   auxiliary constructor becomes ` J' ` 's constructor applied to ` Ds ` at
   ` As ` ; the auxiliary formers and constructors are not added.

Usage: python3 -I gen4d.py FILE.ndjson[.xz]"""
import lzma
import os
import sys
import tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import recgen as R  # noqa: E402
from gen4a import body, repl_cod, lift, strip_ann, to_hash_params, fix_hash  # noqa: E402
import gen4c  # noqa: E402


def occurs_fvar(e):
    t = e[0]
    if t == "f":
        return True
    if t == "a":
        return occurs_fvar(e[1]) or occurs_fvar(e[2])
    if t in ("l", "P"):
        return occurs_fvar(e[1]) or occurs_fvar(e[2])
    if t == "L":
        return occurs_fvar(e[1]) or occurs_fvar(e[2]) or occurs_fvar(e[3])
    if t == "j":
        return occurs_fvar(e[3])
    return False


def inst_pis(e, vals):
    """instantiate the first len(vals) Pi binders of e with the closed vals"""
    for v in vals:
        assert e[0] == "P", e[0]
        e = R.inst1(e[2], v)
    return e


def subst_open(e, vs, d=0):
    """instantiate bvars d.. with vs (vs[0] for bvar d), lifting vs under binders (vs may have loose bvars)"""
    t = e[0]
    if t == "b":
        k = e[1] - d
        if 0 <= k < len(vs):
            return lift(vs[k], d, 0)
        if k >= len(vs):
            return ("b", e[1] - len(vs))
        return e
    if t == "a":
        return ("a", subst_open(e[1], vs, d), subst_open(e[2], vs, d))
    if t in ("l", "P"):
        return (t, subst_open(e[1], vs, d), subst_open(e[2], vs, d + 1))
    if t == "L":
        return ("L", subst_open(e[1], vs, d), subst_open(e[2], vs, d), subst_open(e[3], vs, d + 1))
    if t == "j":
        return ("j", e[1], e[2], subst_open(e[3], vs, d))
    return e


class Nested:
    """elim_nested_inductive_fn on one block of the export"""

    def __init__(self, ex, block, ind_of):
        self.ex, self.N = ex, ex.names
        self.block, self.ind_of = block, ind_of
        ts = block["types"]
        self.lps = [self.N[x] for x in ts[0]["levelParams"]]
        self.p = ts[0]["numParams"]
        self.cx = R.Ctx()
        A0 = ex.expr(ts[0]["type"])
        self.As = []
        e = A0
        for _ in range(self.p):
            assert e[0] == "P"
            fv = self.cx.fresh(e[1])
            self.As.append(fv)
            e = R.inst1(e[2], fv)
        cmap = {self.N[c["name"]]: c for c in block["ctors"]}
        # new types: [name, type (closed, Pi over the params), numIndices, [(ctor name, ctor type, numFields)]]
        self.new = []
        for t in ts:
            cs = [(self.N[cid], ex.expr(cmap[self.N[cid]]["type"]), cmap[self.N[cid]]["numFields"]) for cid in t["ctors"]]
            self.new.append([self.N[t["name"]], ex.expr(t["type"]), t["numIndices"], cs])
        self.nested_aux = []   # [(J Ds with fvars, aux name)]
        self.aux2nested = {}   # aux former name -> J' Ds (fvars)
        self.auxctor = {}      # aux constructor name -> (J' constructor name, levels, Ds (fvars))
        self.next_idx = 1

    def block_names(self):
        return {x[0] for x in self.new}

    def is_nested_app(self, e):
        h, args = R.app_spine(e)
        if h[0] != "c" or h[1] not in self.ind_of:
            return None
        J = self.ind_of[h[1]]
        nparams = J["types"][0]["numParams"]
        if nparams > len(args):
            return None
        names = self.block_names()
        nested = any(R.occurs_const(a, names) for a in args[:nparams])
        if not nested:
            return None
        if any(R.has_loose(a) for a in args[:nparams]):
            raise ValueError("nested inductive datatypes parameters cannot contain local variables")
        return J

    def replace_if_nested(self, e):
        J = self.is_nested_app(e)
        if J is None:
            return None
        h, args = R.app_spine(e)
        I_name, I_lvls = h[1], h[2]
        np_ = J["types"][0]["numParams"]
        IAs = R.mk_app(h, args[:np_])
        for (x, auxn) in self.nested_aux:
            if x == IAs:
                return R.mk_app(R.mk_app(("c", auxn, self.lvl_params()), self.As), args[np_:])
        result = None
        J_lps = [self.N[x] for x in J["types"][0]["levelParams"]]
        sub = dict(zip(J_lps, I_lvls))
        jcmap = {self.N[c["name"]]: c for c in J["ctors"]}
        for jt in J["types"]:
            J_name = self.N[jt["name"]]
            auxn = "_nested.%s_%d" % (J_name, self.next_idx)
            self.next_idx += 1
            JAs = R.mk_app(("c", J_name, I_lvls), args[:np_])
            auxT = inst_pis(R.e_inst_levels(self.ex.expr(jt["type"]), sub), args[:np_])
            auxT = R.mk_binding("P", self.cx, self.As, auxT)
            self.nested_aux.append((JAs, auxn))
            self.aux2nested[auxn] = JAs
            if J_name == I_name:
                result = R.mk_app(R.mk_app(("c", auxn, self.lvl_params()), self.As), args[np_:])
            cs = []
            for cid in jt["ctors"]:
                jc = jcmap[self.N[cid]]
                cn = self.N[jc["name"]]
                acn = auxn + cn[len(J_name):]
                CT = inst_pis(R.e_inst_levels(self.ex.expr(jc["type"]), sub), args[:np_])
                cs.append((acn, R.mk_binding("P", self.cx, self.As, CT), jc["numFields"]))
                self.auxctor[acn] = (cn, I_lvls, args[:np_])
            self.new.append([auxn, auxT, jt["numIndices"], cs])
        assert result is not None
        return result

    def lvl_params(self):
        return tuple(("p", u) for u in self.lps)

    def replace_all(self, e):
        r = self.replace_if_nested(e)
        if r is not None:
            return r
        t = e[0]
        if t == "a":
            return ("a", self.replace_all(e[1]), self.replace_all(e[2]))
        if t in ("l", "P"):
            return (t, self.replace_all(e[1]), self.replace_all(e[2]))
        if t == "L":
            return ("L", self.replace_all(e[1]), self.replace_all(e[2]), self.replace_all(e[3]))
        if t == "j":
            return ("j", e[1], e[2], self.replace_all(e[3]))
        return e

    def run(self):
        i = 0
        while i < len(self.new):
            name, T, q, cs = self.new[i]
            ncs = []
            for cn, C, f in cs:
                X = self.replace_all(inst_pis(C, self.As))
                ncs.append((cn, R.mk_binding("P", self.cx, self.As, X), f))
            self.new[i] = [name, T, q, ncs]
            i += 1
        return self.new

    # ---------------- restoring
    def restore(self, e, lsub):
        """restore_nested on a generated term; lsub maps the levels written with the block's level names to the term's level form"""
        h, args = R.app_spine(e)
        if h[0] == "c" and (h[1] in self.aux2nested or h[1] in self.auxctor):
            assert len(args) >= self.p
            As = [self.restore(a, lsub) for a in args[:self.p]]
            rest = [self.restore(a, lsub) for a in args[self.p:]]
            if h[1] in self.aux2nested:
                X = self.aux2nested[h[1]]
            else:
                cn, lv, Ds = self.auxctor[h[1]]
                X = R.mk_app(("c", cn, lv), Ds)
            X = lsub(R.abstract(X, self.As))
            return R.mk_app(subst_open(X, list(reversed(As))), rest)
        t = e[0]
        if t == "a":
            return ("a", self.restore(e[1], lsub), self.restore(e[2], lsub))
        if t in ("l", "P"):
            return (t, self.restore(e[1], lsub), self.restore(e[2], lsub))
        if t == "L":
            return ("L", self.restore(e[1], lsub), self.restore(e[2], lsub), self.restore(e[3], lsub))
        if t == "j":
            return ("j", e[1], e[2], self.restore(e[3], lsub))
        return e

    def templates(self):
        """df-krst's map (k61a): each auxiliary former and constructor name to its
        occurrence abstracted over the block's parameters, levels by name"""
        out = {}
        for an, X in self.aux2nested.items():
            out[an] = R.abstract(X, self.As)
        for an, (cn, lv, Ds) in self.auxctor.items():
            out[an] = R.abstract(R.mk_app(("c", cn, lv), Ds), self.As)
        return out

    def krst(self, e, tm):
        """df-krst (k61a) on a term, as printed: an application spine headed by a name of
        tm with exactly p arguments (or the bare name when p = 0) becomes the template
        at the head's levels, instantiated at the restored arguments; else structural"""
        t = e[0]
        if t == "c":
            if e[1] in tm and self.p == 0:
                return R.e_inst_levels(tm[e[1]], dict(zip(self.lps, e[2])))
            return e
        if t == "a":
            h, args = R.app_spine(e)
            if self.p > 0 and h[0] == "c" and h[1] in tm and len(args) == self.p:
                X = R.e_inst_levels(tm[h[1]], dict(zip(self.lps, h[2])))
                return subst_open(X, list(reversed([self.krst(a, tm) for a in args])))
            return ("a", self.krst(e[1], tm), self.krst(e[2], tm))
        if t in ("l", "P"):
            return (t, self.krst(e[1], tm), self.krst(e[2], tm))
        if t == "L":
            return ("L", self.krst(e[1], tm), self.krst(e[2], tm), self.krst(e[3], tm))
        if t == "j":
            return ("j", e[1], e[2], self.krst(e[3], tm))
        return e


def load(path):
    if path.endswith(".xz"):
        tmp = tempfile.NamedTemporaryFile("w", suffix=".ndjson", delete=False)
        with lzma.open(path, "rt") as f:
            for line in f:
                tmp.write(line)
        tmp.close()
        try:
            return R.Export(tmp.name)
        finally:
            os.unlink(tmp.name)
    return R.Export(path)


def main(path):
    ex = load(path)
    N = ex.names
    ind_of = {}
    for b in ex.blocks:
        for t in b["types"]:
            ind_of[N[t["name"]]] = b
    ok = bad = 0
    krst_ok = [0]
    for b in ex.blocks:
        ts = b["types"]
        if not any(t.get("numNested", 0) for t in ts):
            continue
        nb = Nested(ex, b, ind_of)
        new = nb.run()
        nI = len(ts)
        assert len(new) - nI == ts[0]["numNested"], (len(new) - nI, ts[0]["numNested"])
        lps, p = nb.lps, nb.p
        nl = len(lps)
        Is = [x[0] for x in new]
        types = [(name, strip_ann(to_hash_params(T, lps), p + q), q) for name, T, q, _ in new]
        ctors = []
        for d, (_, _, _, cs) in enumerate(new):
            for cn, C, f in cs:
                C = to_hash_params(C, lps)
                C = repl_cod(C, p, strip_ann(body(C, p), f))
                ctors.append((cn, C, f, d))
        main_name = Is[0]
        rnames = [I + ".rec" for I in Is[:nI]] + ["%s.rec_%d" % (main_name, k + 1) for k in range(len(Is) - nI)]
        recs = {N[r["name"]]: r for r in b["recs"]}
        rlps = [N[x] for x in recs[rnames[0]]["levelParams"]]
        large = len(rlps) == nl + 1
        if not all(gen4c.restriction_ok(body(C, p), f, Is) for _, C, f, _ in ctors):
            print("RESTRICTION", Is[:nI])
            bad += 1
            continue
        gens = gen4c.recursors(nl, p, types, ctors, large, rnames)
        # the level form of gen4c's output: block level k at position k + 1 (large) or k
        shift = 1 if large else 0

        def lsub(e):
            return R.e_inst_levels(e, {u: ("p", k + shift) for k, u in enumerate(lps)})
        good = True
        tm = nb.templates()
        for d, (ty, rhss) in enumerate(gens):
            rec = recs[rnames[d]]
            rl = [N[x] for x in rec["levelParams"]]
            # k61a's KRst, as printed, gives the kernel's restoration
            for x in [ty] + list(rhss):
                if nb.krst(fix_hash(x), tm) != nb.restore(fix_hash(x), lsub):
                    print("KRST DIFF", rnames[d])
                    good = False
                else:
                    krst_ok[0] += 1
            ty = nb.restore(fix_hash(ty), lsub)
            rhss = [nb.restore(fix_hash(x), lsub) for x in rhss]
            if ty != R.lp_index(ex.expr(rec["type"]), rl):
                print("TYPE DIFF", rnames[d])
                good = False
            if len(rhss) != len(rec["rules"]):
                print("RULE COUNT DIFF", rnames[d], len(rhss), len(rec["rules"]))
                good = False
                continue
            for k, (rh, er) in enumerate(zip(rhss, rec["rules"])):
                if rh != R.lp_index(ex.expr(er["rhs"]), rl):
                    print("RULE DIFF", rnames[d], k)
                    good = False
        if good:
            ok += 1
        else:
            bad += 1
            print("DIFF", Is[:nI])
    print("nested inductive blocks: %d agree, %d differ (KRst gives the restoration on %d terms)" % (ok, bad, krst_ok[0]))
    return bad


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(1 if main(sys.argv[1]) else 0)
