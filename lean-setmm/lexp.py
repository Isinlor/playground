#!/usr/bin/env python3
r"""Read a lean4export NDJSON file (format 3.1.0) into the expression syntax of
kpre.py, for comparing the prelude transcription with a real Lean export.

Usage: python3 -I lexp.py FILE.ndjson   (compares the prelude, prints a report)
       python3 -I lexp.py FILE.ndjson --mm lean.mm
           (reads the declared types of the prelude environment, axioms
           included, back from df-kprl in lean.mm and compares them)

The comparison covers the types and universe parameter counts of the 16
prelude constants (k7spec.SPEC) and, for Eq.rec, Iff.rec and Nonempty.rec,
the closed computation rule built from the exported recursor rule (rule rhs
applied to the bound parameters, motive, minors and fields, against the
recursor applied to the constructor) with its type (k8spec.DQS).  Lean's
quotient reduction is built into the kernel and absent from exports; DQS[3]
follows Lean4Lean's quotDefEq.

prelude.ndjson was produced with the Lean 4.36.0 toolchain (the one pinned by
Lean4Lean; lean4export 3.1.0 ships with it as `leanexport`):
  leanexport Init -- Eq Eq.refl Eq.rec Iff Iff.intro Iff.rec Nonempty \
    Nonempty.intro Nonempty.rec Quot Quot.mk Quot.lift Quot.ind propext \
    Quot.sound Classical.choice > raw.ndjson
then rewritten to ASCII (two binder names, alpha and beta, become JSON \u
escapes; every other line is unchanged):
  python3 -c 'import json,sys
  for l in sys.stdin: print(json.dumps(json.loads(l), ensure_ascii=True, separators=(",", ":")))' \
    < raw.ndjson > prelude.ndjson"""
import json
import os
import sys

PRELUDE_NAMES = ["Eq", "Eq.refl", "Eq.rec", "Iff", "Iff.intro", "Iff.rec", "Nonempty", "Nonempty.intro",
                 "Nonempty.rec", "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "propext", "Quot.sound", "Classical.choice"]


class Export:
    def __init__(self, path):
        self.names = {0: None}
        self.levels = {0: ("z",)}
        self.exprs = {}
        self.decls = {}
        self.rules = {}
        self.recinfo = {}
        self.ctorinfo = {}
        with open(path) as f:
            for line in f:
                r = json.loads(line)
                if "in" in r:
                    if "str" in r:
                        pre = self.names[r["str"]["pre"]]
                        s = r["str"]["str"]
                    else:
                        pre = self.names[r["num"]["pre"]]
                        s = str(r["num"]["i"])
                    self.names[r["in"]] = s if pre is None else pre + "." + s
                elif "il" in r:
                    if "succ" in r:
                        self.levels[r["il"]] = ("s", r["succ"])
                    elif "max" in r:
                        self.levels[r["il"]] = ("m",) + tuple(r["max"])
                    elif "imax" in r:
                        self.levels[r["il"]] = ("i",) + tuple(r["imax"])
                    elif "param" in r:
                        self.levels[r["il"]] = ("p", self.names[r["param"]])
                    else:
                        raise ValueError(r)
                elif "ie" in r:
                    self.exprs[r["ie"]] = r
                elif "meta" in r:
                    self.meta = r["meta"]
                else:
                    self.decl(r)

    def decl(self, r):
        (kind, d), = r.items()
        if kind == "inductive":
            for t in d["types"]:
                self.decls[self.names[t["name"]]] = (t["type"], [self.names[x] for x in t["levelParams"]])
            for c in d["ctors"]:
                n = self.names[c["name"]]
                self.decls[n] = (c["type"], [self.names[x] for x in c["levelParams"]])
                self.ctorinfo[n] = c
            for rc in d["recs"]:
                n = self.names[rc["name"]]
                self.decls[n] = (rc["type"], [self.names[x] for x in rc["levelParams"]])
                self.recinfo[n] = rc
        elif kind in ("quot", "axiom", "definition", "theorem", "opaque"):
            self.decls[self.names[d["name"]]] = (d["type"], [self.names[x] for x in d["levelParams"]])
        else:
            raise ValueError(kind)

    def level(self, i, lps):
        l = self.levels[i]
        t = l[0]
        if t == "z":
            return ("z",)
        if t == "s":
            return ("s", self.level(l[1], lps))
        if t == "p":
            return ("p", lps.index(l[1]))
        return (t, self.level(l[1], lps), self.level(l[2], lps))

    def expr(self, i, lps, nmap):
        r = self.exprs[i]
        if "bvar" in r:
            return ("b", r["bvar"])
        if "sort" in r:
            return ("S", self.level(r["sort"], lps))
        if "const" in r:
            c = r["const"]
            return ("c", nmap(self.names[c["name"]]), tuple(self.level(u, lps) for u in c["us"]))
        if "app" in r:
            return ("a", self.expr(r["app"]["fn"], lps, nmap), self.expr(r["app"]["arg"], lps, nmap))
        if "lam" in r:
            return ("l", self.expr(r["lam"]["type"], lps, nmap), self.expr(r["lam"]["body"], lps, nmap))
        if "forallE" in r:
            return ("P", self.expr(r["forallE"]["type"], lps, nmap), self.expr(r["forallE"]["body"], lps, nmap))
        if "mdata" in r:
            return self.expr(r["mdata"]["expr"], lps, nmap)
        raise ValueError("unsupported expression node %s" % r)

    def type_of(self, name, nmap):
        t, lps = self.decls[name]
        return self.expr(t, lps, nmap)


def pp(e):
    t = e[0]
    if t == "b":
        return "#%d" % e[1]
    if t == "S":
        return "Sort(%s)" % ppl(e[1])
    if t == "c":
        return "%s.{%s}" % (e[1], ",".join(ppl(l) for l in e[2]))
    if t == "a":
        return "(%s %s)" % (pp(e[1]), pp(e[2]))
    return "(%s %s, %s)" % ("fun" if t == "l" else "Pi", pp(e[1]), pp(e[2]))


def ppl(l):
    t = l[0]
    if t == "z":
        return "0"
    if t == "s":
        return ppl(l[1]) + "+1"
    if t == "p":
        return "u%d" % l[1]
    return "%s(%s,%s)" % (t, ppl(l[1]), ppl(l[2]))


def telescope(e, n):
    """split the first n binders of a Pi/lam chain"""
    doms = []
    for _ in range(n):
        assert e[0] in ("P", "l"), pp(e)
        doms.append(e[1])
        e = e[2]
    return doms, e


def app_spine(e):
    args = []
    while e[0] == "a":
        args.append(e[2])
        e = e[1]
    return e, list(reversed(args))


def shift(e, d, c=0):
    t = e[0]
    if t == "b":
        return ("b", e[1] + d) if e[1] >= c else e
    if t in ("S", "c"):
        return e
    if t == "a":
        return ("a", shift(e[1], d, c), shift(e[2], d, c))
    return (t, shift(e[1], d, c), shift(e[2], d, c + 1))


def instantiate(e, v, k=0):
    """substitute v for bvar k in e (v closed relative to the binders being removed)"""
    t = e[0]
    if t == "b":
        if e[1] == k:
            return shift(v, k)
        return ("b", e[1] - 1) if e[1] > k else e
    if t in ("S", "c"):
        return e
    if t == "a":
        return ("a", instantiate(e[1], v, k), instantiate(e[2], v, k))
    return (t, instantiate(e[1], v, k), instantiate(e[2], v, k + 1))


def iota_rule(ex, recname, nmap):
    """Lean4Lean-style closed equation for the (single) rule of a recursor:
    returns (uvars, doms, lhs body, rhs body, type body) as in k8spec.DQS"""
    rc = ex.recinfo[recname]
    assert len(rc["rules"]) == 1
    rule = rc["rules"][0]
    rlps = [ex.names[x] for x in rc["levelParams"]]
    rtype = ex.expr(rc["type"], rlps, nmap)
    np_, nmot, nmin, nidx = rc["numParams"], rc["numMotives"], rc["numMinors"], rc["numIndices"]
    nhead = np_ + nmot + nmin
    hdoms, rest = telescope(rtype, nhead)
    ctor = ex.names[rule["ctor"]]
    ci = ex.ctorinfo[ctor]
    clps = [ex.names[x] for x in ci["levelParams"]]
    ctype = ex.expr(ci["type"], clps, nmap)
    nf = rule["nfields"]
    # the constructor's type, with its parameters instantiated by the recursor's parameters
    # (bound at depth: params are bvars nhead-1 .. nhead-np)
    ct = ctype
    # level params of the ctor are the inductive's, which are the recursor's params after the first
    # (when the recursor has an extra universe), so map ctor param j -> recursor param (len(rlps)-len(clps)+j)
    off = len(rlps) - len(clps)

    def relevel(e):
        t = e[0]
        if t == "S":
            return ("S", rel(e[1]))
        if t == "c":
            return ("c", e[1], tuple(rel(l) for l in e[2]))
        if t == "b":
            return e
        if t == "a":
            return ("a", relevel(e[1]), relevel(e[2]))
        return (t, relevel(e[1]), relevel(e[2]))

    def rel(l):
        t = l[0]
        if t == "z":
            return l
        if t == "p":
            return ("p", l[1] + off)
        if t == "s":
            return ("s", rel(l[1]))
        return (t, rel(l[1]), rel(l[2]))
    ct = relevel(ct)
    for j in range(np_):
        assert ct[0] == "P"
        # parameter j is bvar (nhead - 1 - j) in the head context
        ct = instantiate(ct[2], ("b", nhead - 1 - j))
    # ct is now Pi fields, result  in context head (depth nhead)
    fdoms, res = telescope(ct, nf)
    head, rargs = app_spine(res)
    idx = rargs[np_:]
    doms = hdoms + fdoms
    depth = nhead + nf
    # ctor application: ctor.{params of inductive} params fields
    ind_levels = tuple(("p", j + off) for j in range(len(clps)))
    capp = ("c", nmap(ctor), ind_levels)
    for j in range(np_):
        capp = ("a", capp, ("b", depth - 1 - j))
    for j in range(nf):
        capp = ("a", capp, ("b", nf - 1 - j))
    rec = ("c", nmap(recname), tuple(("p", j) for j in range(len(rlps))))
    lhs = rec
    for j in range(nhead):
        lhs = ("a", lhs, ("b", depth - 1 - j))
    for e in idx:
        lhs = ("a", lhs, e)
    lhs = ("a", lhs, capp)
    rhs = ex.expr(rule["rhs"], rlps, nmap)
    # rhs is fun params motives minors fields => ...; apply it to the bound variables and beta-reduce
    for j in range(depth):
        assert rhs[0] == "l"
        rhs = instantiate(rhs[2], ("b", depth - 1 - j))
    # type: the recursor's codomain after the indices and major premise: motive idx (ctor app)
    rest2 = rest
    # rest2 = Pi indices, Pi major, motive-app ; instantiate with idx then capp (shifted by nf)
    rest2 = shift(rest2, nf, 0)
    for e in idx:
        assert rest2[0] == "P"
        rest2 = instantiate(rest2[2], e)
    assert rest2[0] == "P"
    ty = instantiate(rest2[2], capp)
    return len(rlps), doms, lhs, rhs, ty


def main(path):
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import k7spec as K7
    import k8spec as K8
    ex = Export(path)
    nm = {n: i for i, n in enumerate(PRELUDE_NAMES)}

    def nmap(n):
        if n not in nm:
            raise KeyError("constant outside the prelude: %s" % n)
        return nm[n]

    bad = 0
    print("export: %s %s, Lean %s" % (ex.meta["exporter"]["name"], ex.meta["exporter"]["version"], ex.meta["lean"]["version"]))
    for i, n in enumerate(PRELUDE_NAMES):
        t = ex.type_of(n, nmap)
        ours = K7.SPEC[i]["ty"]
        nl = len(ex.decls[n][1])
        ok = (t == ours) and nl == K7.SPEC[i]["nlev"]
        print("%-18s type %s  levels %d/%d" % (n, "OK" if t == ours else "DIFFERS", nl, K7.SPEC[i]["nlev"]))
        if not ok:
            bad += 1
            print("   Lean:", pp(t))
            print("   ours:", pp(ours))
    for j, rn in enumerate(["Eq.rec", "Iff.rec", "Nonempty.rec"]):
        uv, doms, lhs, rhs, ty = iota_rule(ex, rn, nmap)
        d = K8.DQS[j]
        ok = [doms == d["doms"], lhs == d["l"], rhs == d["r"], ty == d["y"], uv == d["nlev"]]
        print("%-18s rule: binders %s lhs %s rhs %s type %s levels %s" % (rn, *["OK" if x else "DIFFERS" for x in ok]))
        if not all(ok):
            bad += 1
            for nme, a, b in (("binders", doms, d["doms"]), ("lhs", lhs, d["l"]), ("rhs", rhs, d["r"]), ("type", ty, d["y"])):
                if a != b:
                    print("   %s Lean:" % nme, [pp(x) for x in a] if isinstance(a, list) else pp(a))
                    print("   %s ours:" % nme, [pp(x) for x in b] if isinstance(b, list) else pp(b))
        print("   k (K-like reduction):", ex.recinfo[rn]["k"])
    print("differences:", bad)
    return bad


def mm_stmt(path, label):
    """the statement (after |-) of an $a or $p statement in a Metamath file"""
    tk = open(path).read().split()
    for i in range(len(tk) - 2):
        if tk[i] == label and tk[i + 1] in ("$a", "$p") and tk[i + 2] == "|-":
            j = i + 3
            k = j
            while tk[k] not in ("$.", "$="):
                k += 1
            return " ".join(tk[j:k])
    raise KeyError(label)


def check_mm(path, mmpath):
    """read the prelude environment's declared types back from df-kprl in a
    built lean.mm and compare them with the export (the axioms included)"""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import k7spec as K7
    import ksmoke as S
    from kpre import NUM
    ex = Export(path)
    nm = {n: i for i, n in enumerate(PRELUDE_NAMES)}
    st = mm_stmt(mmpath, "df-kprl")
    assert st.startswith("KPrl = "), st[:40]
    U = S.pair(st[len("KPrl = "):])[0]
    items = []
    while U != "(/)":
        tk = U.split()
        assert tk[0] == "(" and tk[-1] == ")", U[:60]
        a, b = S.split0(tk[1:-1], "u.")
        assert b[0] == "{" and b[-1] == "}", U[:60]
        items.append(" ".join(b[1:-1]))
        U = " ".join(a)
    items.reverse()
    seen = {}
    for it in items:
        k, rest = S.pair(it)
        nl, ty = S.pair(rest)
        seen[S.numv(k)] = (S.numv(nl), ty)
    bad = 0
    for i, n in enumerate(PRELUDE_NAMES):
        if i not in seen:
            print("%-18s missing from df-kprl" % n)
            bad += 1
            continue
        nl, ty = seen[i]
        got = S.read_expr(ty, list(range(len(PRELUDE_NAMES))), lambda q: K7.SPEC[q]["nlev"])
        want = ex.type_of(n, lambda x: nm[x])
        ok = got == want and nl == len(ex.decls[n][1])
        if not ok:
            bad += 1
            print("%-18s df-kprl DIFFERS from the export" % n)
    if len(seen) != len(PRELUDE_NAMES):
        bad += 1
        print("df-kprl declares %d constants, the prelude has %d" % (len(seen), len(PRELUDE_NAMES)))
    print("df-kprl in %s: %d declared types (Quot constants and axioms included), %d differ from the export" % (
        mmpath, len(seen), bad))
    return bad


if __name__ == "__main__":
    if len(sys.argv) > 3 and sys.argv[2] == "--mm":
        sys.exit(1 if check_mm(sys.argv[1], sys.argv[3]) else 0)
    sys.exit(1 if main(sys.argv[1]) else 0)
