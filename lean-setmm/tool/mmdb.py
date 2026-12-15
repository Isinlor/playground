"""Minimal Metamath database loader, grammar parser and proof builder.

Loads set.mm (cached as a pickle), builds the expression grammar from the
syntax axioms, parses math strings into syntax trees, matches assertions
against concrete steps, and emits compressed proofs.
"""
import hashlib
import os, pickle, sys, re
from collections import defaultdict

sys.setrecursionlimit(100000)


class Assertion:
    __slots__ = ("label", "kind", "tc", "expr", "fhyps", "ehyps", "dv", "hypexprs")

    def __init__(self, label, kind, tc, expr, fhyps, ehyps, dv, hypexprs):
        self.label = label      # str
        self.kind = kind        # 'a' or 'p'
        self.tc = tc            # typecode, e.g. '|-' or 'wff'
        self.expr = expr        # tuple of tokens (without typecode)
        self.fhyps = fhyps      # list of (label, typecode, var) mandatory floating hyps, in order
        self.ehyps = ehyps      # list of (label, typecode, exprtuple) essential hyps, in order
        self.dv = dv            # frozenset of frozenset({v1,v2}) mandatory dv pairs
        self.hypexprs = hypexprs  # order of all mandatory hyps: list of ('f'|'e', index)


def tokenize(text):
    toks = text.split()
    out = []
    i = 0
    n = len(toks)
    while i < n:
        t = toks[i]
        if t == "$(":
            while toks[i] != "$)":
                i += 1
            i += 1
            continue
        out.append(t)
        i += 1
    return out


class DB:
    def __init__(self):
        self.consts = set()
        self.vars = set()
        self.assertions = {}   # label -> Assertion
        self.order = []        # labels in order
        self.floats = {}       # var -> (label, typecode)  (outer scope)
        self.vartc = {}        # var -> typecode (outer scope)
        self.flabels = {}      # float label -> var
        # outer-scope frame state (for appending new statements)
        self.outer_hyps = []   # list of ('f', label, tc, var)
        self.outer_dv = []

    # ------------------------------------------------------------------
    def load_text(self, text, outer_only_hyps=True):
        toks = tokenize(text)
        # frame stack: each frame: dict(hyps=[...], dv=[...], vars=[...], floats={})
        stack = [dict(hyps=list(self.outer_hyps), dv=list(self.outer_dv))]
        i = 0
        n = len(toks)
        while i < n:
            t = toks[i]
            if t == "${":
                top = stack[-1]
                stack.append(dict(hyps=list(top["hyps"]), dv=list(top["dv"])))
                i += 1
                continue
            if t == "$}":
                stack.pop()
                i += 1
                continue
            if t == "$c":
                j = toks.index("$.", i)
                self.consts.update(toks[i + 1:j])
                i = j + 1
                continue
            if t == "$v":
                j = toks.index("$.", i)
                self.vars.update(toks[i + 1:j])
                i = j + 1
                continue
            if t == "$d":
                j = toks.index("$.", i)
                vs = toks[i + 1:j]
                for a in range(len(vs)):
                    for b in range(a + 1, len(vs)):
                        stack[-1]["dv"].append(frozenset((vs[a], vs[b])))
                i = j + 1
                continue
            if t == "$[":
                j = toks.index("$]", i)
                i = j + 1
                continue
            # labeled statement
            label = t
            kw = toks[i + 1]
            if kw == "$f":
                tc, var = toks[i + 2], toks[i + 3]
                assert toks[i + 4] == "$.", (label, toks[i:i + 6])
                stack[-1]["hyps"].append(("f", label, tc, var))
                if len(stack) == 1:
                    self.floats[var] = (label, tc)
                    self.vartc[var] = tc
                self.flabels[label] = var
                i += 5
                continue
            if kw == "$e":
                j = toks.index("$.", i)
                tc = toks[i + 2]
                expr = tuple(toks[i + 3:j])
                stack[-1]["hyps"].append(("e", label, tc, expr))
                i = j + 1
                continue
            if kw in ("$a", "$p"):
                if kw == "$a":
                    j = toks.index("$.", i)
                    body = toks[i + 2:j]
                else:
                    j = toks.index("$=", i)
                    body = toks[i + 2:j]
                    j = toks.index("$.", j)
                tc = body[0]
                expr = tuple(body[1:])
                frame = stack[-1]
                self._add_assertion(label, kw[1], tc, expr, frame["hyps"], frame["dv"])
                i = j + 1
                continue
            raise ValueError("unexpected token %r at %d" % (t, i))
        self.outer_hyps = stack[0]["hyps"]
        self.outer_dv = stack[0]["dv"]

    def _add_assertion(self, label, kind, tc, expr, hyps, dvs):
        mvars = set(x for x in expr if x in self.vars)
        for h in hyps:
            if h[0] == "e":
                mvars.update(x for x in h[3] if x in self.vars)
        fh, eh, order = [], [], []
        for h in hyps:
            if h[0] == "f":
                if h[3] in mvars:
                    order.append(("f", len(fh)))
                    fh.append((h[1], h[2], h[3]))
            else:
                order.append(("e", len(eh)))
                eh.append((h[1], h[2], h[3]))
        dv = frozenset(p for p in dvs if p <= mvars)
        a = Assertion(label, kind, tc, expr, fh, eh, dv, order)
        if label in self.assertions:
            raise ValueError("duplicate label " + label)
        self.assertions[label] = a
        self.order.append(label)

    # ------------------------------------------------------------------
    def build_grammar(self):
        """Productions per typecode from syntax axioms (non-|- $a); incremental: only
        assertions added since the last call (self.order is append-only), in order."""
        if not hasattr(self, "_gram_done"):
            self.prods_by_first = defaultdict(lambda: defaultdict(list))  # tc -> const -> [prod]
            self.prods_nt_first = defaultdict(list)                        # tc -> [prod]
            self._gram_done = 0
        for lab in self.order[self._gram_done:]:
            a = self.assertions[lab]
            if a.kind != "a" or a.tc == "|-":
                continue
            self._add_prod(a)
        self._gram_done = len(self.order)

    def _add_prod(self, a):
        varpos = {}
        for k, (fl, ftc, fv) in enumerate(a.fhyps):
            varpos[fv] = (k, ftc)
        syms = []
        for x in a.expr:
            if x in varpos:
                syms.append(("v", varpos[x][1], varpos[x][0]))
            else:
                syms.append(("c", x))
        prod = (a.label, tuple(syms), len(a.fhyps))
        if syms and syms[0][0] == "c":
            self.prods_by_first[a.tc][syms[0][1]].append(prod)
        else:
            self.prods_nt_first[a.tc].append(prod)

    OPENERS = {"(": ")", "<.": ">.", "{": "}"}

    def parse(self, tc, toks):
        """Return the unique syntax tree for toks as typecode tc.

        Class subterms that start with a bracket are cached across calls by
        their text: the only class production that does not start with a
        constant is cv (a setvar), so such a subterm's parse does not depend
        on what follows it.  A cached parse is used only if, when computed,
        it was the unique parse ending at the matching bracket."""
        toks = tuple(toks)
        if not hasattr(self, "_ccache"):
            self._ccache, self._wcache = {}, {}
        memo = {}
        n = len(toks)
        # matching brackets
        close = {}
        stack = []
        for k, t in enumerate(toks):
            if t in self.OPENERS:
                stack.append(k)
            elif t in (")", ">.", "}") and stack:
                close[stack.pop()] = k + 1
        ccache, wcache = self._ccache, self._wcache

        def skey(i, j):
            # a digest of the span's text, so that the caches do not hold the text itself
            return hashlib.blake2b(" ".join(toks[i:j]).encode(), digest_size=16).digest()

        def p(t, i):
            key = (t, i)
            if key in memo:
                return memo[key]
            if t == "class" and i in close:
                j = close[i]
                ck = skey(i, j)
                tree = ccache.get(ck)
                if tree is not None:
                    memo[key] = [(tree, j)]
                    return memo[key]
                res = p0(t, i)
                if len(res) == 1 and res[0][1] == j:
                    ccache[ck] = res[0][0]
                return res
            if t == "wff" and i in close:
                # parses by productions that start with the bracket depend only on the
                # bracketed span when they all end at its closing bracket; the others
                # start with a class (cached above) and are recomputed
                j = close[i]
                ck = skey(i, j)
                trees = wcache.get(ck)
                if trees is None:
                    memo[key] = []
                    rc = p_const(t, i)
                    rn = p_nt(t, i)
                    res = rc + rn
                    memo[key] = res
                    if all(e == j for _, e in rc):
                        wcache[ck] = tuple(tr for tr, _ in rc)
                    return res
                memo[key] = []
                res = [(tr, j) for tr in trees] + p_nt(t, i)
                memo[key] = res
                return res
            return p0(t, i)

        def p_const(t, i):
            res = []
            if i < n:
                tok = toks[i]
                if tok in self.vars and self.vartc.get(tok) == t:
                    res.append((("$V", tok), i + 1))
                for prod in self.prods_by_first[t].get(tok, ()):
                    res.extend(match_prod(prod, i))
            return res

        def p_nt(t, i):
            res = []
            for prod in self.prods_nt_first[t]:
                res.extend(match_prod(prod, i))
            return res

        def p0(t, i):
            key = (t, i)
            memo[key] = []  # guard against left recursion
            res = p_const(t, i) + p_nt(t, i)
            memo[key] = res
            return res

        def match_prod(prod, i):
            label, syms, nargs = prod
            # partial results: list of (args dict, pos)
            partial = [((), i)]
            for s in syms:
                newp = []
                if s[0] == "c":
                    for args, pos in partial:
                        if pos < n and toks[pos] == s[1]:
                            newp.append((args, pos + 1))
                else:
                    for args, pos in partial:
                        for tree, pos2 in p(s[1], pos):
                            newp.append((args + ((s[2], tree),), pos2))
                partial = newp
                if not partial:
                    return []
            out = []
            for args, pos in partial:
                ch = [None] * nargs
                for k, tr in args:
                    ch[k] = tr
                out.append(((label, tuple(ch)), pos))
            return out

        full = [tr for tr, j in p(tc, 0) if j == n]
        if not full:
            raise ParseError("cannot parse as %s: %s" % (tc, " ".join(toks)))
        if len(full) > 1:
            # identical trees may appear twice via different routes; dedupe
            uniq = list(dict.fromkeys(full))
            if len(uniq) > 1:
                raise ParseError("ambiguous parse (%d) for %s" % (len(uniq), " ".join(toks)))
            full = uniq
        return full[0]

    def tree_vars(self, tree, acc=None):
        if acc is None:
            acc = set()
        if tree[0] == "$V":
            acc.add(tree[1])
        else:
            for c in tree[1]:
                self.tree_vars(c, acc)
        return acc

    def tree_str(self, tree):
        if tree[0] == "$V":
            return [tree[1]]
        a = self.assertions[tree[0]]
        out = []
        varpos = {fv: k for k, (fl, ftc, fv) in enumerate(a.fhyps)}
        for x in a.expr:
            if x in varpos:
                out.extend(self.tree_str(tree[1][varpos[x]]))
            else:
                out.append(x)
        return out


class ParseError(Exception):
    pass


def load_setmm(path, cache):
    if os.path.exists(cache) and os.path.getmtime(cache) > os.path.getmtime(path):
        with open(cache, "rb") as f:
            return pickle.load(f)
    db = DB()
    with open(path) as f:
        db.load_text(f.read())
    with open(cache, "wb") as f:
        pickle.dump(db, f, protocol=pickle.HIGHEST_PROTOCOL)
    return db
