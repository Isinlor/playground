#!/usr/bin/env python3
"""Formal (pure de Bruijn) construction of the recursors of a mutual,
non-nested inductive block (Step 4c), run on the inductive blocks of a
lean4export file and compared with the recursors the file carries.
Extends gen4b.py to n types sharing the parameters: each recursor takes the
parameters, one motive per type of the block (over that type's indices and
a major premise), one minor premise per constructor of the block (in block
order: the constructors of the first type, then the second's, ...), then
its own type's indices and the major premise.  A field is recursive when
its domain is a telescope ending in a type former of the block; its
induction hypothesis uses the motive of that former, and the rule's right
side calls that former's recursor with the same motives and minors.  Lean
gives a mutual block in Prop only small elimination.

Restrictions (as in Step 4b, now for every former of the block): the
domain of a recursive field is literally such a telescope, and no later
field domain and no index argument of the result type mentions an earlier
recursive field.

Usage: python3 -I gen4c.py FILE.ndjson"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import recgen as R  # noqa: E402
from gen4a import (ZERO, body, repl_cod, repl_spine, bvapps, pi2lam, lift,  # noqa: E402
                   instl, strip_ann, to_hash_params, fix_hash)
from gen4b import npis, mentions_var  # noqa: E402


def rec_target(dom, Is):
    """the index of the block former that the domain's telescope ends in, or -1"""
    h, _ = R.app_spine(body(dom, npis(dom)))
    if h[0] == "c" and h[1] in Is:
        return Is.index(h[1])
    return -1


def rec_fields(C, f, Is):
    """[(position, target former)] of the recursive fields of the field telescope C"""
    out = []
    for k in range(f):
        e = rec_target(body(C, k)[1], Is)
        if e >= 0:
            out.append((k, e))
    return out


def restriction_ok(C, f, Is):
    """no later field domain and no result type mentions an earlier recursive field"""
    for k, _ in rec_fields(C, f, Is):
        for i in range(k + 1, f):
            if mentions_var(body(C, i)[1], i - 1 - k):
                return False
        if mentions_var(body(C, f), f - 1 - k):
            return False
    return True


def recursors(nl, p, types, ctors, large, rnames):
    """types: [(I_d, A_d, q_d)]; ctors: [(name, C_j, f_j, owner d_j)] in block order.
    Returns [(type_d, [rhs_j for the constructors of d])]"""
    n, m = len(types), len(ctors)
    Is = [I for I, _, _ in types]
    if large:
        sh = {"#%d" % i: ("p", i + 1) for i in range(nl)}
        us = tuple(("p", i + 1) for i in range(nl))
        v = ("p", 0)
        rus = (v,) + us
    else:
        sh = {}
        us = tuple(("p", i) for i in range(nl))
        v = ZERO
        rus = us
    As = [instl(A, sh) for _, A, _ in types]
    qs = [q for _, _, q in types]
    Cs = [(cn, instl(C, sh), f, d) for cn, C, f, d in ctors]
    Iu = [("c", I, us) for I in Is]

    def motives(inner):
        """the n motives, motive e in the context of the parameters and the motives before it"""
        X = inner
        for e in reversed(range(n)):
            MT = repl_cod(lift(body(As[e], p), e, 0), qs[e], ("P", bvapps(bvapps(Iu[e], qs[e] + e, p), 0, qs[e]), ("S", v)))
            X = ("P", MT, X)
        return X

    def mn(j):
        cn, C, f, d = Cs[j]
        Lj = lift(body(C, p), n + j, 0)
        rs = rec_fields(Lj, f, Is)
        nr = len(rs)
        ihs = []
        for r, (k, e) in enumerate(rs):
            Bk = lift(body(Lj, k)[1], f - k + r, 0)
            ny = npis(Bk)
            cod = ("a", repl_spine(body(Bk, ny), qs[e], ("b", ny + r + f + j + n - 1 - e)),
                   bvapps(("b", ny + r + f - 1 - k), 0, ny))
            ihs.append(repl_cod(Bk, ny, cod))
        X = ("a", repl_spine(lift(body(Lj, f), nr, 0), qs[d], ("b", f + j + nr + n - 1 - d)),
             bvapps(bvapps(("c", cn, us), f + j + n + nr, p), nr, f))
        for ih in reversed(ihs):
            X = ("P", ih, X)
        return repl_cod(Lj, f, X)

    def chain(inner):
        X = inner
        for j in reversed(range(m)):
            X = ("P", mn(j), X)
        return X
    out = []
    for d in range(n):
        q = qs[d]
        idxtel = repl_cod(lift(body(As[d], p), n + m, 0), q,
                          ("P", bvapps(bvapps(Iu[d], q + n + m, p), 0, q),
                           ("a", bvapps(("b", q + 1 + m + n - 1 - d), 1, q), ("b", 0))))
        ty = repl_cod(As[0], p, motives(chain(idxtel)))
        rhss = []
        for j, (cn, C, f, dj) in enumerate(Cs):
            if dj != d:
                continue
            LF = lift(body(C, p), n + m, 0)
            X = bvapps(("b", f + m - 1 - j), 0, f)
            for k, e in rec_fields(LF, f, Is):
                Bk = lift(body(LF, k)[1], f - k, 0)
                ny = npis(Bk)
                head = bvapps(("c", rnames[e], rus), ny + f, p + n + m)
                t = ("a", repl_spine(body(Bk, ny), qs[e], head), bvapps(("b", ny + f - 1 - k), 0, ny))
                X = ("a", X, pi2lam(repl_cod(Bk, ny, t), ny))
            inner = repl_cod(LF, f, X)
            tel = repl_cod(As[0], p, motives(chain(inner)))
            rhss.append(pi2lam(tel, p + n + m + f))
        out.append((ty, rhss))
    return out


def main(path):
    ex = R.Export(path)
    N = ex.names
    ok = bad = skipped = restr = 0
    for b in ex.blocks:
        ts = b["types"]
        if any(t.get("numNested", 0) for t in ts):
            skipped += 1
            continue
        lps = [N[x] for x in ts[0]["levelParams"]]
        nl, p = len(lps), ts[0]["numParams"]
        Is = [N[t["name"]] for t in ts]
        types = []
        for t in ts:
            q = t["numIndices"]
            types.append((N[t["name"]], strip_ann(to_hash_params(ex.expr(t["type"]), lps), p + q), q))
        cmap = {N[c["name"]]: c for c in b["ctors"]}
        ctors = []
        for d, t in enumerate(ts):
            for cid in t["ctors"]:
                c = cmap[N[cid]]
                C = to_hash_params(ex.expr(c["type"]), lps)
                C = repl_cod(C, p, strip_ann(body(C, p), c["numFields"]))
                ctors.append((N[c["name"]], C, c["numFields"], d))
        if not all(restriction_ok(body(C, p), f, Is) for _, C, f, _ in ctors):
            restr += 1
            print("RESTRICTION", Is)
            continue
        recs = {N[r["name"]]: r for r in b["recs"]}
        rnames = [I + ".rec" for I in Is]
        rlps = [N[x] for x in recs[rnames[0]]["levelParams"]]
        large = len(rlps) == nl + 1
        good = True
        for d, (ty, rhss) in enumerate(recursors(nl, p, types, ctors, large, rnames)):
            rec = recs[rnames[d]]
            ty, rhss = fix_hash(ty), [fix_hash(x) for x in rhss]
            rl = [N[x] for x in rec["levelParams"]]
            if ty != R.lp_index(ex.expr(rec["type"]), rl) or len(rhss) != len(rec["rules"]):
                good = False
                continue
            for rh, er in zip(rhss, rec["rules"]):
                if rh != R.lp_index(ex.expr(er["rhs"]), rl):
                    good = False
        if good:
            ok += 1
        else:
            bad += 1
            print("DIFF", Is)
    print("non-nested inductive blocks (mutual or not): %d agree, %d differ, %d outside the restriction (%d nested skipped)"
          % (ok, bad, restr, skipped))
    return bad + restr


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(1 if main(sys.argv[1]) else 0)
