#!/usr/bin/env python3
"""Formal (pure de Bruijn) construction of the recursor of a single,
non-nested inductive declaration with recursive fields (Step 4b), run on the
inductive types of a lean4export file and compared with the recursors the
file carries.  Extends gen4a.py: a field is recursive when its domain is a
telescope ending in the type former applied to arguments; each recursive
field adds an induction hypothesis to the minor premise (after the fields,
in field order) and a recursive call to the rule's right side.

Restrictions checked here and assumed by the model of Step 4b: the domain of
a recursive field is literally such a telescope (no reduction needed), and
no field domain or index argument of the result type mentions an earlier
recursive field.  Init (Lean 4.36.0) meets both on all its 58 single,
non-nested recursive blocks.

Usage: python3 -I gen4b.py FILE.ndjson"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import recgen as R  # noqa: E402
from gen4a import (ZERO, body, repl_cod, repl_spine, bvapps, pi2lam, lift,  # noqa: E402
                   instl, strip_ann, to_hash_params, fix_hash)


def npis(e):
    k = 0
    while e[0] == "P":
        e = e[2]
        k += 1
    return k


def is_rec(dom, I):
    """the domain is a telescope ending in an application of the former"""
    h, _ = R.app_spine(body(dom, npis(dom)))
    return h[0] == "c" and h[1] == I


def mentions_var(e, n, d=0):
    t = e[0]
    if t == "b":
        return e[1] == n + d
    if t == "a":
        return mentions_var(e[1], n, d) or mentions_var(e[2], n, d)
    if t in ("l", "P"):
        return mentions_var(e[1], n, d) or mentions_var(e[2], n, d + 1)
    if t == "L":
        return mentions_var(e[1], n, d) or mentions_var(e[2], n, d) or mentions_var(e[3], n, d + 1)
    if t == "j":
        return mentions_var(e[3], n, d)
    return False


def rec_fields(C, f, I):
    """positions of the recursive fields of the field telescope C"""
    return [k for k in range(f) if is_rec(body(C, k)[1], I)]


def restriction_ok(C, f, I):
    """no later field domain and no result type mentions an earlier recursive field"""
    rs = rec_fields(C, f, I)
    for k in rs:
        for i in range(k + 1, f):
            if mentions_var(body(C, i)[1], i - 1 - k):
                return False
        if mentions_var(body(C, f), f - 1 - k):
            return False
    return True


def recursor(n, p, q, A, ctors, large, I, rname):
    """ctors: list of (name, C_j, f_j).  Returns (type, [rhs_j])"""
    m = len(ctors)
    if large:
        sh = {"#%d" % i: ("p", i + 1) for i in range(n)}
        us = tuple(("p", i + 1) for i in range(n))
        v = ("p", 0)
        rus = (v,) + us
    else:
        sh = {}
        us = tuple(("p", i) for i in range(n))
        v = ZERO
        rus = us
    A1 = instl(A, sh)
    Cs = [(cn, instl(C, sh), f) for cn, C, f in ctors]
    Iu = ("c", I, us)
    MT = repl_cod(body(A1, p), q, ("P", bvapps(bvapps(Iu, q, p), 0, q), ("S", v)))

    def mn(j):
        cn, C, f = Cs[j]
        Lj = lift(body(C, p), 1 + j, 0)
        rs = rec_fields(Lj, f, I)
        nr = len(rs)
        ihs = []
        for r, k in enumerate(rs):
            Bk = lift(body(Lj, k)[1], f - k + r, 0)
            ny = npis(Bk)
            cod = ("a", repl_spine(body(Bk, ny), q, ("b", ny + r + f + j)),
                   bvapps(("b", ny + r + f - 1 - k), 0, ny))
            ihs.append(repl_cod(Bk, ny, cod))
        X = ("a", repl_spine(lift(body(Lj, f), nr, 0), q, ("b", f + j + nr)),
             bvapps(bvapps(("c", cn, us), f + j + 1 + nr, p), nr, f))
        for ih in reversed(ihs):
            X = ("P", ih, X)
        return repl_cod(Lj, f, X)

    def chain(inner):
        X = inner
        for j in reversed(range(m)):
            X = ("P", mn(j), X)
        return X
    idxtel = repl_cod(lift(body(A1, p), 1 + m, 0), q,
                      ("P", bvapps(bvapps(Iu, q + 1 + m, p), 0, q), ("a", bvapps(("b", q + m + 1), 1, q), ("b", 0))))
    ty = repl_cod(A1, p, ("P", MT, chain(idxtel)))
    rhss = []
    for j, (cn, C, f) in enumerate(Cs):
        LF = lift(body(C, p), 1 + m, 0)
        X = bvapps(("b", f + m - 1 - j), 0, f)
        for k in rec_fields(LF, f, I):
            Bk = lift(body(LF, k)[1], f - k, 0)
            ny = npis(Bk)
            head = bvapps(("c", rname, rus), ny + f, p + 1 + m)
            t = ("a", repl_spine(body(Bk, ny), q, head), bvapps(("b", ny + f - 1 - k), 0, ny))
            X = ("a", X, pi2lam(repl_cod(Bk, ny, t), ny))
        inner = repl_cod(LF, f, X)
        tel = repl_cod(A1, p, ("P", MT, chain(inner)))
        rhss.append(pi2lam(tel, p + 1 + m + f))
    return ty, rhss


def main(path):
    ex = R.Export(path)
    N = ex.names
    ok = bad = skipped = restr = 0
    for b in ex.blocks:
        ts = b["types"]
        t = ts[0]
        if len(ts) > 1 or t.get("numNested", 0):
            skipped += 1
            continue
        I = N[t["name"]]
        lps = [N[x] for x in t["levelParams"]]
        n, p, q = len(lps), t["numParams"], t["numIndices"]
        A = strip_ann(to_hash_params(ex.expr(t["type"]), lps), p + q)
        ctors = []
        for c in b["ctors"]:
            C = to_hash_params(ex.expr(c["type"]), lps)
            Cs = body(C, p)
            C = repl_cod(C, p, strip_ann(Cs, c["numFields"]))
            ctors.append((N[c["name"]], C, c["numFields"]))
        if not all(restriction_ok(body(C, p), f, I) for _, C, f in ctors):
            restr += 1
            print("RESTRICTION", I)
            continue
        rec = b["recs"][0]
        rlps = [N[x] for x in rec["levelParams"]]
        large = len(rlps) == n + 1
        ty, rhss = recursor(n, p, q, A, ctors, large, I, I + ".rec")
        ty, rhss = fix_hash(ty), [fix_hash(x) for x in rhss]
        ety = R.lp_index(ex.expr(rec["type"]), rlps)
        good = ty == ety and len(rhss) == len(rec["rules"])
        if good:
            for rh, er in zip(rhss, rec["rules"]):
                if rh != R.lp_index(ex.expr(er["rhs"]), rlps):
                    good = False
        if good:
            ok += 1
        else:
            bad += 1
            print("DIFF", I)
    print("single non-nested inductives (recursive or not): %d agree, %d differ, %d outside the restriction (%d other blocks skipped)"
          % (ok, bad, restr, skipped))
    return bad + restr


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(1 if main(sys.argv[1]) else 0)
