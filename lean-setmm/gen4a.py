#!/usr/bin/env python3
"""Formal (pure de Bruijn) construction of the recursor of a non-recursive,
non-mutual inductive declaration: the functions that the Metamath definitions
of Step 4a transcribe, run on the inductive types of a lean4export file and
compared with the recursors the file carries.

Inputs per declaration: n level parameters, p parameters, q indices, the type
former's type A, the constructor types C_j with their field counts f_j, and
whether the recursor eliminates into every universe (large).  Binder
annotations (outParam, optParam, autoParam, semiOutParam) at the head of a
parameter, index or field domain are removed first, as the kernel does.

Usage: python3 -I gen4a.py FILE.ndjson"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import recgen as R  # noqa: E402

ZERO = ("z",)


# ------------------------------------------------------------------ the formal functions
def body(e, k):
    for _ in range(k):
        assert e[0] == "P"
        e = e[2]
    return e


def repl_cod(e, n, X):
    if n == 0:
        return X
    assert e[0] == "P"
    return ("P", e[1], repl_cod(e[2], n - 1, X))


def repl_spine(e, k, h):
    if k == 0:
        return h
    assert e[0] == "a"
    return ("a", repl_spine(e[1], k - 1, h), e[2])


def bvapps(h, s, c):
    if c == 0:
        return h
    return ("a", bvapps(h, s + 1, c - 1), ("b", s))


def pi2lam(e, n):
    if n == 0:
        return e
    assert e[0] == "P"
    return ("l", e[1], pi2lam(e[2], n - 1))


def lift(e, n, k):
    t = e[0]
    if t == "b":
        return ("b", e[1] + n) if e[1] >= k else e
    if t == "a":
        return ("a", lift(e[1], n, k), lift(e[2], n, k))
    if t in ("l", "P"):
        return (t, lift(e[1], n, k), lift(e[2], n, k + 1))
    if t == "L":
        return ("L", lift(e[1], n, k), lift(e[2], n, k), lift(e[3], n, k + 1))
    if t == "j":
        return ("j", e[1], e[2], lift(e[3], n, k))
    return e


def instl(e, sub):
    return R.e_inst_levels(e, sub)


def strip_ann(e, n):
    """remove binder annotations at the head of the first n domains"""
    if n == 0:
        return e
    return ("P", R.cta(e[1]), strip_ann(e[2], n - 1))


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
        cod = ("a", repl_spine(body(Lj, f), q, ("b", f + j)), bvapps(bvapps(("c", cn, us), f + j + 1, p), 0, f))
        return repl_cod(Lj, f, cod)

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
        inner = repl_cod(LF, f, bvapps(("b", f + m - 1 - j), 0, f))
        tel = repl_cod(A1, p, ("P", MT, chain(inner)))
        rhss.append(pi2lam(tel, p + 1 + m + f))
    return ty, rhss


# ------------------------------------------------------------------ comparison with an export
def to_hash_params(e, lps):
    """level params by name -> '#k' placeholders by position (inductive's numbering)"""
    return R.e_inst_levels(e, {u: ("p", "#%d" % k) for k, u in enumerate(lps)})


def fix_hash(e):
    """'#k' placeholders left after instantiation (small elimination) -> positions"""
    def lv(l):
        t = l[0]
        if t == "p" and isinstance(l[1], str) and l[1].startswith("#"):
            return ("p", int(l[1][1:]))
        if t in ("z", "p"):
            return l
        if t == "s":
            return ("s", lv(l[1]))
        return (t, lv(l[1]), lv(l[2]))

    def go(e):
        t = e[0]
        if t == "S":
            return ("S", lv(e[1]))
        if t == "c":
            return ("c", e[1], tuple(lv(u) for u in e[2]))
        if t == "a":
            return ("a", go(e[1]), go(e[2]))
        if t in ("l", "P"):
            return (t, go(e[1]), go(e[2]))
        return e
    return go(e)


def main(path):
    ex = R.Export(path)
    N = ex.names
    ok = bad = skipped = 0
    for b in ex.blocks:
        ts = b["types"]
        t = ts[0]
        if len(ts) > 1 or t.get("numNested", 0) or t["isRec"]:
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
    print("non-recursive single inductives: %d agree, %d differ (%d other blocks skipped)" % (ok, bad, skipped))
    return bad


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(1 if main(sys.argv[1]) else 0)
