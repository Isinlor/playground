#!/usr/bin/env python3
"""Step 5: how much of an export the admissibility conditions of k21-k24
admit, for the conditions that need no derivability check.

  python3 -I initadm.py EXPORT.ndjson

For every single non-nested inductive block (the scope of Steps 4a and 4b)
it checks, on the declaration as given (levels instantiated by position,
let expanded, binder annotations dropped, no definitions unfolded):

  shape    the former's type is P + Q syntactic Pis ending in a Sort; each
           constructor type is P + f syntactic Pis ending in the former at
           its level parameters, applied to the parameters (as bound
           variables, in order) and Q index arguments
  params   each constructor's P parameter domains equal the former's,
           symbol for symbol (the kernel compares them up to definitional
           equality; a recorded deviation)
  pos      the former occurs in no parameter domain, no index argument of a
           result type and, for a recursive field, only as the head of its
           codomain (after syntactic Pis), applied to the parameters and to
           index arguments that do not mention it (R0, R1)
  indep    no field domain and no index argument of the result type
           depends on an earlier recursive field (4b's R1 independence
           condition, written in k37's ADMR as a lift over each earlier
           recursive position; the kernel has no such condition)
  ub       UBA: the former is a Prop, or every field's sort is at most the
           former's at every level valuation (field sorts from the Python
           type checker; levels compared on all valuations of the level
           parameters below a bound past every offset in the two levels)
  lec      LEC: if the export's recursor eliminates into every universe,
           the former is nonzero at every valuation or it has at most one
           constructor whose fields are Props or index arguments

The typing of fields, of index arguments (TJ) and of the declaration
itself is Lean's; it is not rechecked here."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)

import recgen as R
import k12tpl as KT


def lval(l, env):
    t = l[0]
    if t == "z":
        return 0
    if t == "p":
        return env[l[1]]
    if t == "s":
        return lval(l[1], env) + 1
    a, b = lval(l[1], env), lval(l[2], env)
    if t == "m":
        return max(a, b)
    return 0 if b == 0 else max(a, b)


def lparams(l, out):
    t = l[0]
    if t == "p":
        out.add(l[1])
    elif t == "s":
        lparams(l[1], out)
    elif t in ("m", "i"):
        lparams(l[1], out)
        lparams(l[2], out)
    return out


def loff(l):
    t = l[0]
    if t in ("z", "p"):
        return 0
    if t == "s":
        return loff(l[1]) + 1
    return max(loff(l[1]), loff(l[2]))


def lle(v, u):
    """v <= u at every valuation"""
    ps = sorted(lparams(v, set()) | lparams(u, set()), key=str)
    bound = loff(v) + loff(u) + 2
    for vals in itertools.product(range(bound + 1), repeat=len(ps)):
        env = dict(zip(ps, vals))
        if lval(v, env) > lval(u, env):
            return False
    return True


def never_zero(u):
    ps = sorted(lparams(u, set()), key=str)
    bound = loff(u) + 2
    return all(lval(u, dict(zip(ps, vals))) > 0 for vals in itertools.product(range(bound + 1), repeat=len(ps)))


def mentions(e, name):
    t = e[0]
    if t == "c":
        return e[1] == name
    if t in ("a", "l", "P"):
        return mentions(e[1], name) or mentions(e[2], name)
    return False


def has_var(e, n):
    """the bound variable n (counted at the top of e) occurs in e"""
    t = e[0]
    if t == "b":
        return e[1] == n
    if t == "a":
        return has_var(e[1], n) or has_var(e[2], n)
    if t in ("l", "P"):
        return has_var(e[1], n) or has_var(e[2], n + 1)
    if t == "L":
        return has_var(e[1], n) or has_var(e[2], n) or has_var(e[3], n + 1)
    if t == "j":
        return has_var(e[3], n)
    if t == "M":
        return has_var(e[1], n)
    return False


def pis(e):
    """binder domains and body of the syntactic Pi telescope"""
    doms = []
    while e[0] == "P":
        doms.append(e[1])
        e = e[2]
    return doms, e


def spine(e):
    args = []
    while e[0] == "a":
        args.append(e[2])
        e = e[1]
    return e, list(reversed(args))


def check_block(ex, b):
    N = ex.names
    t = b["types"][0]
    I = N[t["name"]]
    lps = [N[x] for x in t["levelParams"]]
    p, q = t["numParams"], t["numIndices"]
    sub = {u: ("p", k) for k, u in enumerate(lps)}
    lv = tuple(("p", k) for k in range(len(lps)))
    fails = []
    A = KT.zeta(R.e_inst_levels(ex.expr(t["type"]), sub))
    adoms, asort = pis(A)
    if len(adoms) != p + q or asort[0] != "S":
        return ["shape"]
    u = asort[1]
    if any(mentions(d, I) for d in adoms):
        fails.append("pos")
    rec = b["recs"][0]
    large = len(rec["levelParams"]) == len(lps) + 1
    tc = R.TC(ex)
    ctors = []
    for c in b["ctors"]:
        C = KT.zeta(R.e_inst_levels(ex.expr(c["type"]), sub))
        f = c["numFields"]
        cdoms, res = pis(C)
        if len(cdoms) != p + f:
            fails.append("shape")
            continue
        if cdoms[:p] != adoms[:p]:
            fails.append("params")
        h, args = spine(res)
        if h != ("c", I, lv) or len(args) != p + q or any(args[k] != ("b", p + f - 1 - k) for k in range(p)):
            fails.append("shape")
            continue
        if any(mentions(a, I) for a in args[p:]):
            fails.append("pos")
        recs = [k for k, d in enumerate(cdoms[p:]) if mentions(d, I)]
        if any(has_var(cdoms[p + k], k - 1 - i) for k in range(f) for i in recs if i < k) or \
                any(has_var(a, f - 1 - i) for a in args[p:] for i in recs):
            fails.append("indep")
        for k, d in enumerate(cdoms[p:]):
            if not mentions(d, I):
                continue
            bd, cod = pis(d)
            hh, aa = spine(cod)
            nb = len(bd)
            depth = p + k + nb
            if any(mentions(x, I) for x in bd) or hh != ("c", I, lv) or len(aa) != p + q or \
                    any(aa[m] != ("b", depth - 1 - m) for m in range(p)) or any(mentions(x, I) for x in aa[p:]):
                fails.append("pos")
        ctors.append((C, f, res))
    if fails:
        return sorted(set(fails))
    # field sorts with the Python checker, in the context of the constructor's binders
    zero = R.always_zero(u)
    lec_ok = len(ctors) <= 1
    for C, f, res in ctors:
        fvs = []
        ct = C
        idx_args = spine(res)[1][p:]
        for k in range(p + f):
            dom = R.inst_rev(ct[1], fvs)
            if k >= p:
                try:
                    v = tc.sort_of(dom)
                except (AssertionError, KeyError, TypeError, ValueError, IndexError):
                    return ["typing"]
                if not zero and not lle(v, u):
                    fails.append("ub")
                if not R.always_zero(v) and ("b", p + f - 1 - k) not in idx_args:
                    lec_ok = False
            fvs.append(tc.cx.fresh(dom))
            ct = ct[2]
    if large and not never_zero(u) and not lec_ok:
        fails.append("lec")
    return sorted(set(fails))


def main(path):
    ex = R.Export(path)
    N = ex.names
    tally = {}
    total = ok = skipped = 0
    for b in ex.blocks:
        ts = b["types"]
        if len(ts) > 1 or ts[0].get("numNested", 0):
            skipped += 1
            continue
        total += 1
        fails = check_block(ex, b)
        if not fails:
            ok += 1
        for x in fails:
            tally.setdefault(x, []).append(N[ts[0]["name"]])
    print("single non-nested inductive blocks: %d, admitted by the syntactic conditions and bounds: %d "
          "(%d other blocks skipped)" % (total, ok, skipped))
    for x in ("shape", "params", "pos", "indep", "ub", "lec", "typing"):
        if x in tally:
            names = tally[x]
            print("  %-7s %3d: %s%s" % (x, len(names), " ".join(names[:12]), " ..." if len(names) > 12 else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
