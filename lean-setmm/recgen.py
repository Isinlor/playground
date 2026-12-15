#!/usr/bin/env python3
"""Reference implementation of the Lean 4 kernel's recursor construction for
inductive declarations, transcribed from Lean4Lean's Inductive/Add.lean
(AddInductive.run: checkInductiveTypes, checkConstructors, isLargeEliminator,
getElimLevel, mkRecInfos, mkRecRules), run on a lean4export file and compared
with the recursors the file carries (types and rules, up to binder names and
binder info).  Mutual blocks are handled; nested blocks (numNested > 0) are
reported and skipped.

Usage: python3 -I recgen.py FILE.ndjson [NAME ...]

classical_em.ndjson was produced with Lean 4.36.0's lean4export
(`leanexport Init -- Classical.em`, the closure of Classical.em) and
rewritten to ASCII as prelude.ndjson was (see lexp.py).  The whole of Init's
inductive types: `leanexport Init -- <the 605 type names>` (26 MB)."""
import json
import sys

# ------------------------------------------------------------------ export reader


class Export:
    def __init__(self, path):
        self.names = {0: None}
        self.levels = {0: ("z",)}
        self.exprs = {}
        self.consts = {}     # name -> dict(kind, lps, type, value?, ...)
        self.blocks = []     # inductive records
        with open(path) as f:
            for line in f:
                r = json.loads(line)
                if "in" in r:
                    if "str" in r:
                        pre, s = self.names[r["str"]["pre"]], r["str"]["str"]
                    else:
                        pre, s = self.names[r["num"]["pre"]], str(r["num"]["i"])
                    self.names[r["in"]] = s if pre is None else pre + "." + s
                elif "il" in r:
                    n = self.names
                    if "succ" in r:
                        self.levels[r["il"]] = ("s", r["succ"])
                    elif "max" in r:
                        self.levels[r["il"]] = ("m", r["max"][0], r["max"][1])
                    elif "imax" in r:
                        self.levels[r["il"]] = ("i", r["imax"][0], r["imax"][1])
                    else:
                        self.levels[r["il"]] = ("p", n[r["param"]])
                elif "ie" in r:
                    self.exprs[r["ie"]] = self.raw(r)
                elif "meta" in r:
                    pass
                else:
                    self.decl(r)
        self.lcache = {}
        self.ecache = {}

    @staticmethod
    def raw(r):
        if "bvar" in r:
            return ("b", r["bvar"])
        if "sort" in r:
            return ("S", r["sort"])
        if "const" in r:
            return ("c", r["const"]["name"], tuple(r["const"]["us"]))
        if "app" in r:
            return ("a", r["app"]["fn"], r["app"]["arg"])
        if "lam" in r:
            return ("l", r["lam"]["type"], r["lam"]["body"])
        if "forallE" in r:
            return ("P", r["forallE"]["type"], r["forallE"]["body"])
        if "letE" in r:
            return ("L", r["letE"]["type"], r["letE"]["value"], r["letE"]["body"])
        if "proj" in r:
            return ("j", r["proj"]["typeName"], r["proj"]["idx"], r["proj"]["struct"])
        if "natVal" in r:
            return ("n", int(r["natVal"]))
        if "strVal" in r:
            return ("t", r["strVal"])
        if "mdata" in r:
            return ("M", r["mdata"]["expr"])
        raise ValueError(r)

    def decl(self, r):
        (kind, d), = r.items()
        N = self.names
        if kind == "inductive":
            self.blocks.append(d)
            for t in d["types"]:
                self.consts[N[t["name"]]] = dict(kind="induct", lps=[N[x] for x in t["levelParams"]], type=t["type"], rec=t)
            for c in d["ctors"]:
                self.consts[N[c["name"]]] = dict(kind="ctor", lps=[N[x] for x in c["levelParams"]], type=c["type"], rec=c)
            for c in d["recs"]:
                self.consts[N[c["name"]]] = dict(kind="rec", lps=[N[x] for x in c["levelParams"]], type=c["type"], rec=c)
        else:
            e = dict(kind=kind, lps=[N[x] for x in d["levelParams"]], type=d["type"], rec=d)
            if kind == "def":
                e["value"] = d["value"]
            self.consts[N[d["name"]]] = e

    def level(self, i):
        if i in self.lcache:
            return self.lcache[i]
        l = self.levels[i]
        if l[0] == "z":
            r = ZERO
        elif l[0] == "s":
            r = ("s", self.level(l[1]))
        elif l[0] == "p":
            r = l
        else:
            r = (l[0], self.level(l[1]), self.level(l[2]))
        self.lcache[i] = r
        return r

    def expr(self, i):
        if i in self.ecache:
            return self.ecache[i]
        stack = [i]
        while stack:
            j = stack[-1]
            if j in self.ecache:
                stack.pop()
                continue
            r = self.exprs[j]
            kids = {"a": r[1:3], "l": r[1:3], "P": r[1:3], "L": r[1:4], "j": r[3:4], "M": r[1:2]}.get(r[0], ())
            todo = [k for k in kids if k not in self.ecache]
            if todo:
                stack.extend(todo)
                continue
            t = r[0]
            E = self.ecache
            if t == "b":
                v = ("b", r[1])
            elif t == "S":
                v = ("S", self.level(r[1]))
            elif t == "c":
                v = ("c", self.names[r[1]], tuple(self.level(u) for u in r[2]))
            elif t in ("a", "l", "P"):
                v = (t, E[r[1]], E[r[2]])
            elif t == "L":
                v = ("L", E[r[1]], E[r[2]], E[r[3]])
            elif t == "j":
                v = ("j", self.names[r[1]], r[2], E[r[3]])
            elif t == "M":
                v = E[r[1]]
            else:
                v = r
            E[j] = v
            stack.pop()
        return self.ecache[i]


ZERO = ("z",)

# ------------------------------------------------------------------ levels


def l_inst(l, sub):
    t = l[0]
    if t == "z":
        return l
    if t == "p":
        return sub.get(l[1], l)
    if t == "s":
        return ("s", l_inst(l[1], sub))
    return (t, l_inst(l[1], sub), l_inst(l[2], sub))


def never_zero(l):
    t = l[0]
    if t == "s":
        return True
    if t == "m":
        return never_zero(l[1]) or never_zero(l[2])
    if t == "i":
        return never_zero(l[2])
    return False


def always_zero(l):
    t = l[0]
    if t == "z":
        return True
    if t in ("p", "s"):
        return False
    if t == "m":
        return always_zero(l[1]) and always_zero(l[2])
    return always_zero(l[2])


# ------------------------------------------------------------------ expressions (locally nameless)


class Ctx:
    def __init__(self):
        self.n = 0
        self.types = {}

    def fresh(self, ty):
        self.n += 1
        self.types[self.n] = ty
        return ("f", self.n)


def has_loose(e, d=0):
    t = e[0]
    if t == "b":
        return e[1] >= d
    if t in ("a",):
        return has_loose(e[1], d) or has_loose(e[2], d)
    if t in ("l", "P"):
        return has_loose(e[1], d) or has_loose(e[2], d + 1)
    if t == "L":
        return has_loose(e[1], d) or has_loose(e[2], d) or has_loose(e[3], d + 1)
    if t == "j":
        return has_loose(e[3], d)
    return False


def inst(e, vs, d=0):
    """instantiate bvars d.. with vs (vs[0] for the innermost, i.e. bvar d); vs closed"""
    t = e[0]
    if t == "b":
        k = e[1] - d
        if 0 <= k < len(vs):
            return vs[k]
        if k >= len(vs):
            return ("b", e[1] - len(vs))
        return e
    if t == "a":
        return ("a", inst(e[1], vs, d), inst(e[2], vs, d))
    if t in ("l", "P"):
        return (t, inst(e[1], vs, d), inst(e[2], vs, d + 1))
    if t == "L":
        return ("L", inst(e[1], vs, d), inst(e[2], vs, d), inst(e[3], vs, d + 1))
    if t == "j":
        return ("j", e[1], e[2], inst(e[3], vs, d))
    return e


def inst1(e, v):
    return inst(e, [v])


def inst_rev(e, vs):
    """instantiateRev: vs[-1] is bvar 0"""
    return inst(e, list(reversed(vs)))


def abstract(e, fvs, d=0):
    """replace fvar fvs[k] by bvar d + len - 1 - k"""
    idx = {fv[1]: k for k, fv in enumerate(fvs)}
    n = len(fvs)

    def go(e, d):
        t = e[0]
        if t == "f":
            k = idx.get(e[1])
            return ("b", d + n - 1 - k) if k is not None else e
        if t == "a":
            return ("a", go(e[1], d), go(e[2], d))
        if t in ("l", "P"):
            return (t, go(e[1], d), go(e[2], d + 1))
        if t == "L":
            return ("L", go(e[1], d), go(e[2], d), go(e[3], d + 1))
        if t == "j":
            return ("j", e[1], e[2], go(e[3], d))
        return e
    return go(e, d)


def mk_binding(kind, cx, fvs, body):
    e = abstract(body, fvs)
    for i in reversed(range(len(fvs))):
        dom = abstract(cx.types[fvs[i][1]], fvs[:i])
        e = (kind, dom, e)
    return e


def mk_app(f, args):
    for a in args:
        f = ("a", f, a)
    return f


def app_spine(e):
    args = []
    while e[0] == "a":
        args.append(e[2])
        e = e[1]
    return e, list(reversed(args))


def e_inst_levels(e, sub):
    if not sub:
        return e
    t = e[0]
    if t == "S":
        return ("S", l_inst(e[1], sub))
    if t == "c":
        return ("c", e[1], tuple(l_inst(u, sub) for u in e[2]))
    if t == "a":
        return ("a", e_inst_levels(e[1], sub), e_inst_levels(e[2], sub))
    if t in ("l", "P"):
        return (t, e_inst_levels(e[1], sub), e_inst_levels(e[2], sub))
    if t == "L":
        return ("L", e_inst_levels(e[1], sub), e_inst_levels(e[2], sub), e_inst_levels(e[3], sub))
    if t == "j":
        return ("j", e[1], e[2], e_inst_levels(e[3], sub))
    return e


def occurs_const(e, names):
    t = e[0]
    if t == "c":
        return e[1] in names
    if t == "a":
        return occurs_const(e[1], names) or occurs_const(e[2], names)
    if t in ("l", "P"):
        return occurs_const(e[1], names) or occurs_const(e[2], names)
    if t == "L":
        return occurs_const(e[1], names) or occurs_const(e[2], names) or occurs_const(e[3], names)
    if t == "j":
        return occurs_const(e[3], names)
    return False


def cta(e):
    """Expr.consumeTypeAnnotations: strip optParam, autoParam, outParam, semiOutParam at the head"""
    while True:
        h, args = app_spine(e)
        if h[0] == "c" and ((h[1] in ("optParam", "autoParam") and len(args) == 2) or
                            (h[1] in ("outParam", "semiOutParam") and len(args) == 1)):
            e = args[0]
            continue
        return e


def consume_field_annotations(e):
    if e[0] == "P":
        return ("P", cta(e[1]), consume_field_annotations(e[2]))
    return e


# ------------------------------------------------------------------ whnf and inference (no checking)


class TC:
    def __init__(self, ex):
        self.ex = ex
        self.cx = Ctx()

    def const_type(self, name, us):
        c = self.ex.consts[name]
        return e_inst_levels(self.ex.expr(c["type"]), dict(zip(c["lps"], us)))

    def whnf(self, e):
        while True:
            t = e[0]
            if t == "L":
                e = inst1(e[3], e[2])
                continue
            h, args = app_spine(e)
            if h[0] == "l" and args:
                # beta
                body = h
                k = 0
                while body[0] == "l" and k < len(args):
                    body = body[2]
                    k += 1
                e = mk_app(inst(body, list(reversed(args[:k]))), args[k:])
                continue
            if h[0] == "L":
                e = mk_app(inst1(h[3], h[2]), args)
                continue
            if h[0] == "c":
                c = self.ex.consts.get(h[1])
                if c and c["kind"] == "def":
                    v = e_inst_levels(self.ex.expr(c["value"]), dict(zip(c["lps"], h[2])))
                    e = mk_app(v, args)
                    continue
                if c and c["kind"] == "rec":
                    r = self.iota(h, args, c)
                    if r is not None:
                        e = r
                        continue
            if h[0] == "j":
                s = self.whnf(h[3])
                sh, sargs = app_spine(s)
                if sh[0] == "c" and self.ex.consts.get(sh[1], {}).get("kind") == "ctor":
                    np_ = self.ex.consts[sh[1]]["rec"]["numParams"]
                    e = mk_app(sargs[np_ + h[2]], args)
                    continue
            return e

    def iota(self, h, args, c):
        r = c["rec"]
        nmaj = r["numParams"] + r["numMotives"] + r["numMinors"] + r["numIndices"]
        if len(args) <= nmaj:
            return None
        major = self.whnf(args[nmaj])
        mh, margs = app_spine(major)
        if mh[0] != "c":
            return None
        for rule in r["rules"]:
            if self.ex.names[rule["ctor"]] == mh[1]:
                rhs = e_inst_levels(self.ex.expr(rule["rhs"]), dict(zip(c["lps"], h[2])))
                nhead = r["numParams"] + r["numMotives"] + r["numMinors"]
                fields = margs[len(margs) - rule["nfields"]:]
                return mk_app(mk_app(rhs, args[:nhead] + fields), args[nmaj + 1:])
        return None

    def infer(self, e):
        t = e[0]
        if t == "f":
            return self.cx.types[e[1]]
        if t == "S":
            return ("S", ("s", e[1]))
        if t == "c":
            return self.const_type(e[1], e[2])
        if t == "a":
            h, args = app_spine(e)
            ft = self.infer(h)
            for a in args:
                ft = self.whnf(ft)
                assert ft[0] == "P", "function expected"
                ft = inst1(ft[2], a)
            return ft
        if t == "l":
            fv = self.cx.fresh(e[1])
            bt = self.infer(inst1(e[2], fv))
            return mk_binding("P", self.cx, [fv], bt)
        if t == "P":
            l1 = self.sort_of(e[1])
            fv = self.cx.fresh(e[1])
            l2 = self.sort_of(inst1(e[2], fv))
            return ("S", ("i", l1, l2))
        if t == "L":
            return self.infer(inst1(e[3], e[2]))
        if t == "n":
            return ("c", "Nat", ())
        if t == "t":
            return ("c", "String", ())
        if t == "j":
            st = self.whnf(self.infer(e[3]))
            I, iargs = app_spine(st)
            ind = self.ex.consts[I[1]]["rec"]
            ctor = self.ex.names[ind["ctors"][0]]
            ct = self.const_type(ctor, I[2])
            for a in iargs[:ind["numParams"]]:
                ct = inst1(self.whnf(ct)[2], a)
            for k in range(e[2]):
                ct = self.whnf(ct)
                ct = inst1(ct[2], ("j", e[1], k, e[3]))
            return self.whnf(ct)[1]
        raise ValueError(t)

    def sort_of(self, ty):
        s = self.whnf(self.infer(ty))
        assert s[0] == "S", ("sort expected", s[0])
        return s[1]


# ------------------------------------------------------------------ the construction (Add.lean)


class NestedSkip(Exception):
    pass


def generate(ex, block):
    """returns list of (recname, levelparams, type, rules[(ctorname, nfields, rhs)])"""
    N = ex.names
    types = block["types"]
    if any(t.get("numNested", 0) for t in types):
        raise NestedSkip()
    tc = TC(ex)
    cx = tc.cx
    lps = [N[x] for x in types[0]["levelParams"]]
    levels = tuple(("p", u) for u in lps)
    nparams = types[0]["numParams"]
    names = [N[t["name"]] for t in types]
    nameset = set(names)
    indConsts = [("c", n, levels) for n in names]
    ctors_of = {N[t["name"]]: [N[c] for c in t["ctors"]] for t in types}
    # checkInductiveTypes
    params = []
    nindices = []
    resultLevel = None
    for d, t in enumerate(types):
        ty = tc.whnf(ex.expr(t["type"]))
        i = 0
        ni = 0
        while ty[0] == "P":
            if i < nparams:
                if d == 0:
                    p = cx.fresh(cta(ty[1]))
                    params.append(p)
                else:
                    p = params[i]
                ty = tc.whnf(inst1(ty[2], p))
                i += 1
            else:
                a = cx.fresh(cta(ty[1]))
                ty = tc.whnf(inst1(ty[2], a))
                ni += 1
        assert i == nparams
        assert ty[0] == "S"
        if d == 0:
            resultLevel = ty[1]
        nindices.append(ni)
    isNotZero = never_zero(resultLevel)

    def valid_ind_app(e):
        h, args = app_spine(e)
        for k, I in enumerate(indConsts):
            if h == I and len(args) == nparams + nindices[k]:
                if all(args[j] == params[j] for j in range(nparams)) and \
                        not any(occurs_const(a, nameset) for a in args[nparams:]):
                    return k
        return None

    def deep_whnf_field(t):
        fvs = []
        while True:
            t = tc.whnf(t)
            if t[0] != "P":
                return mk_binding("P", cx, fvs, t)
            fv = cx.fresh(cta(t[1]))
            fvs.append(fv)
            t = inst1(t[2], fv)

    def rec_arg_idx(e):
        while e[0] == "P":
            e = e[2]
        return valid_ind_app(e)

    # checkConstructors: CtorData
    cdata = {}
    for d, t in enumerate(types):
        for cname in ctors_of[names[d]]:
            ct = ex.expr(ex.consts[cname]["type"])
            ct = e_inst_levels(ct, {})
            for j in range(nparams):
                assert ct[0] == "P"
                ct = ct[2]
            ct = consume_field_annotations(inst_rev(ct, params))
            # fields (normal forms abstracted over previous fields)
            bvs, fields = [], []
            tt = ct
            while tt[0] == "P":
                dom = inst_rev(tt[1], bvs)
                ndom = deep_whnf_field(dom)
                fields.append(abstract(ndom, bvs))
                arg = cx.fresh(dom)
                bvs.append(arg)
                tt = tt[2]
            cdata[cname] = (ct, fields)
    # isLargeEliminator
    def large():
        if isNotZero:
            return True
        if len(types) != 1:
            return False
        cs = ctors_of[names[0]]
        if not cs:
            return True
        if len(cs) > 1:
            return False
        ct, _ = cdata[cs[0]]
        fvs, toCheck = [], []
        while ct[0] == "P":
            dom = inst_rev(ct[1], fvs)
            arg = cx.fresh(dom)
            if not always_zero(tc.sort_of(dom)):
                toCheck.append(arg)
            fvs.append(arg)
            ct = ct[2]
        res = inst_rev(ct, fvs)
        _, rargs = app_spine(res)
        return all(a in rargs for a in toCheck)
    if large():
        u = "u"
        k = 1
        while u in lps:
            u = "u_%d" % k
            k += 1
        elim = ("p", u)
        rec_lps = [u] + lps
        rec_levels = (elim,) + levels
    else:
        elim = ZERO
        rec_lps = lps
        rec_levels = levels
    # mkRecInfos
    infos = []
    for d, t in enumerate(types):
        ty = tc.whnf(ex.expr(t["type"]))
        i = 0
        indices = []
        while ty[0] == "P":
            if i < nparams:
                ty = tc.whnf(inst1(ty[2], params[i]))
                i += 1
            else:
                a = cx.fresh(cta(ty[1]))
                indices.append(a)
                ty = tc.whnf(inst1(ty[2], a))
        major = cx.fresh(cta(mk_app(mk_app(indConsts[d], params), indices)))
        motive_ty = mk_binding("P", cx, indices, mk_binding("P", cx, [major], ("S", elim)))
        motive = cx.fresh(motive_ty)
        infos.append(dict(motive=motive, minors=[], indices=indices, major=major))

    def get_indices(e):
        k = valid_ind_app(e)
        _, args = app_spine(e)
        return k, args[nparams:]

    def map_ih(ui, kind, mk_head, e, k=0):
        if e[0] == "P":
            return (kind, e[1], map_ih(ui, kind, mk_head, e[2], k + 1))
        itIdx, itInd = get_indices(e)
        return ("a", mk_head(itIdx, itInd), mk_app(ui, [("b", k - 1 - i) for i in range(k)]))

    def ctor_args(cname):
        ct, fields = cdata[cname]
        bu, us = [], []
        t = ct
        while t[0] == "P":
            arg = cx.fresh(inst_rev(t[1], bu))
            ndom = inst_rev(fields[len(bu)], bu)
            if rec_arg_idx(ndom) is not None:
                us.append((arg, ndom))
            bu.append(arg)
            t = t[2]
        return inst_rev(t, bu), bu, us

    for d, t in enumerate(types):
        for cname in ctors_of[names[d]]:
            res, bu, us = ctor_args(cname)
            itIdx, itInd = get_indices(res)
            intro = mk_app(mk_app(("c", cname, levels), params), bu)
            motive_app = ("a", mk_app(infos[itIdx]["motive"], itInd), intro)
            v = []
            for ui, uiTy in us:
                viTy = map_ih(ui, "P", lambda k, idx: mk_app(infos[k]["motive"], idx), uiTy)
                v.append(cx.fresh(viTy))
            minor_ty = mk_binding("P", cx, bu, mk_binding("P", cx, v, motive_app))
            infos[d]["minors"].append(cx.fresh(minor_ty))
    motives = [x["motive"] for x in infos]
    minors = [m for x in infos for m in x["minors"]]
    out = []
    for d, t in enumerate(types):
        info = infos[d]
        body = ("a", mk_app(info["motive"], info["indices"]), info["major"])
        ty = mk_binding("P", cx, params + motives + minors + info["indices"] + [info["major"]], body)
        recApps = [mk_app(mk_app(mk_app(("c", n + ".rec", rec_levels), params), motives), minors) for n in names]
        rules = []
        mi = sum(len(ctors_of[names[e]]) for e in range(d))
        for cname in ctors_of[names[d]]:
            res, bu, us = ctor_args(cname)
            v = [map_ih(ui, "l", lambda k, idx: mk_app(recApps[k], idx), uiTy) for ui, uiTy in us]
            rhs = mk_binding("l", cx, params + motives + minors + bu, mk_app(mk_app(minors[mi], bu), v))
            rules.append((cname, len(bu), rhs))
            mi += 1
        out.append((names[d] + ".rec", rec_lps, ty, rules))
    return out


def lp_index(e, lps):
    """replace level param names by positions"""
    sub = {u: ("p", k) for k, u in enumerate(lps)}
    return e_inst_levels(e, sub)


def compare(ex, gen):
    bad = []
    for rname, rlps, ty, rules in gen:
        c = ex.consts.get(rname)
        if c is None:
            bad.append((rname, "missing in export"))
            continue
        if len(c["lps"]) != len(rlps):
            bad.append((rname, "level params %s vs %s" % (c["lps"], rlps)))
            continue
        ety = lp_index(ex.expr(c["type"]), c["lps"])
        if lp_index(ty, rlps) != ety:
            bad.append((rname, "type differs"))
            continue
        erules = c["rec"]["rules"]
        if len(erules) != len(rules):
            bad.append((rname, "rule count"))
            continue
        for (cn, nf, rhs), er in zip(rules, erules):
            if ex.names[er["ctor"]] != cn or er["nfields"] != nf:
                bad.append((rname, "rule header %s" % cn))
            elif lp_index(rhs, rlps) != lp_index(ex.expr(er["rhs"]), c["lps"]):
                bad.append((rname, "rule rhs %s" % cn))
    return bad


def main(path, only=()):
    ex = Export(path)
    n_ok = n_bad = n_nested = n_err = 0
    for block in ex.blocks:
        nm = ex.names[block["types"][0]["name"]]
        if only and nm not in only:
            continue
        try:
            gen = generate(ex, block)
        except NestedSkip:
            n_nested += 1
            continue
        except Exception as err:   # noqa: BLE001
            n_err += 1
            print("ERROR", nm, repr(err)[:200])
            continue
        bad = compare(ex, gen)
        if bad:
            n_bad += 1
            print("DIFF", nm, bad[:3])
        else:
            n_ok += 1
    print("blocks: %d agree, %d differ, %d errors, %d nested (skipped)" % (n_ok, n_bad, n_err, n_nested))
    return n_bad + n_err


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(1 if main(sys.argv[1], set(sys.argv[2:])) else 0)
