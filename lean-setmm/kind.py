"""Helpers for proofs by induction on expressions (kexi) and small tactics
used by k11*.py."""
from kh import P, L, LV, OMM

OP = {"app": "3o", "lam": "4o", "pi": "5o"}
BINDING = {"app": False, "lam": True, "pi": True}


def CL(x, j):
    return "( ( KCl ` %s ) ` %s ) = 1o" % (x, j)


def NMk(x, m):
    return "( ( KNm ` %s ) ` %s ) = 1o" % (x, m)


def LIFT(x, n, k):
    return "( ( KLift ` %s ) ` <. %s , %s >. )" % (x, n, k)


def INST(x, e, k):
    return "( ( KInst ` %s ) ` <. %s , %s >. )" % (x, e, k)


def INSL(x, u):
    return "( ( KInsL ` %s ) ` %s )" % (x, u)


def node(op, a, b):
    return "<. %s , <. %s , %s >. >." % (OP[op], a, b)


def rename(s, ren):
    return " ".join(ren.get(t, t) for t in s.split())


class T:
    """tactic helpers bound to a proof p"""

    def __init__(self, p):
        self.p = p

    def st(self, rule, refs, stmt):
        return self.p.st(rule, refs, stmt)

    def imp(self, H, stmt):
        return "( %s -> %s )" % (H, stmt)

    def a1(self, H, closed_lab, stmt):
        return self.st("a1i", [closed_lab], self.imp(H, stmt))

    def cond(self, H, eq, val, X, phi):
        """eq: ( H -> X = if ( phi , 1o , (/) ) ), val: ( H -> X = 1o ) => ( H -> phi )"""
        a = self.st("eqtr3d", [eq, val], self.imp(H, "if ( %s , 1o , (/) ) = 1o" % phi))
        b = self.st("kuif1o2", [], "( if ( %s , 1o , (/) ) = 1o <-> %s )" % (phi, phi))
        return self.st("sylib", [a, b], self.imp(H, phi))

    def val(self, H, eq, ph_lab, X, phi):
        """eq: ( H -> X = if ( phi , 1o , (/) ) ), ph_lab: ( H -> phi ) => ( H -> X = 1o )"""
        b = self.st("kuif1o2", [], "( if ( %s , 1o , (/) ) = 1o <-> %s )" % (phi, phi))
        a = self.st("sylibr", [ph_lab, b], self.imp(H, "if ( %s , 1o , (/) ) = 1o" % phi))
        return self.st("eqtrd", [eq, a], self.imp(H, "%s = 1o" % X))

    def mp_closed(self, H, closed_stmt, lab_rule, ante_labs, concl):
        """closed_stmt: ( ( a1 /\\ a2 [/\\ a3] ) -> concl ) or ( a -> concl ) proved by lab_rule"""
        c = self.st(lab_rule, [], closed_stmt)
        if len(ante_labs) == 1:
            return self.st("syl", [ante_labs[0], c], self.imp(H, concl))
        rule = {2: "syl2anc", 3: "syl3anc"}[len(ante_labs)]
        return self.st(rule, ante_labs + [c], self.imp(H, concl))


def split_conj(H):
    """'( X /\\ Y )' -> (X, Y) at top level, or None"""
    t = H.split()
    if not (t[0] == "(" and t[-1] == ")"):
        return None
    depth = 0
    for i, x in enumerate(t[1:-1], 1):
        if x in ("(", "<.", "{"):
            depth += 1
        elif x in (")", ">.", "}"):
            depth -= 1
        elif x == "/\\" and depth == 0:
            return " ".join(t[1:i]), " ".join(t[i + 1:-1])
    return None


def lift_to(p, D, H, lab, x):
    """lab: ( D -> x ); H = ( ( D /\\ .. ) /\\ .. ); returns ( H -> x )"""
    if H == D:
        return lab
    sp = split_conj(H)
    assert sp, (H[:80], D[:80])
    inner = lift_to(p, D, sp[0], lab, x)
    return p.st("adantr", [inner], "( %s -> %s )" % (H, x))


def kexi_ind(p, ka, PH, cases, A="A", tail_name=None):
    """Induction on expressions.  PH(w) gives the formula for expression w.
    cases: dict with keys 'bv', 'so', 'co', 'bin' giving labels of
      ( ( ka /\\ i e. _om ) -> PH(<. (/) , i >.) ),
      ( ( ka /\\ l e. LV ) -> PH(<. 1o , l >.) ),
      ( ( ka /\\ ( c e. _om /\\ u e. OMM ) ) -> PH(<. 2o , <. c , u >. >.) ),
      ( ( ka /\\ ( ( a e. KEx /\\ PH(a) ) /\\ ( b e. KEx /\\ PH(b) ) ) ) -> ( PH(app) /\\ PH(lam) /\\ PH(pi) ) ).
    Returns label of ( ( ka /\\ A e. KEx ) -> PH(A) )."""
    W = PH("w")
    terms = ["<. (/) , i >.", "<. 1o , l >.", "<. 2o , <. c , u >. >.", "a", "b",
             node("app", "a", "b"), node("lam", "a", "b"), node("pi", "a", "b"), A]
    hs = [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (t, W, PH(t))) for t in terms]
    return p.st("kexi", hs + [cases["bv"], cases["so"], cases["co"], cases["bin"]],
                "( ( %s /\\ %s e. KEx ) -> %s )" % (ka, A, PH(A)))


def ral_close(p, H0, binders, body_fn, lab):
    """lab proves ( ( H0 /\\ BIND ) -> body ) with BIND the membership of binders;
    returns ( H0 -> A. x1 e. X1 [A. x2 e. X2] body )"""
    if not binders:
        return lab
    body = body_fn
    if len(binders) == 1:
        (x, X), = binders
        return p.st("ralrimiva", [lab], "( %s -> A. %s e. %s %s )" % (H0, x, X, body))
    (x, X), (y, Y) = binders
    return p.st("ralrimivva", [lab], "( %s -> A. %s e. %s A. %s e. %s %s )" % (H0, x, X, y, Y, body))


def bind_ctx(binders):
    if not binders:
        return None
    if len(binders) == 1:
        return "%s e. %s" % binders[0]
    return "( %s e. %s /\\ %s e. %s )" % (binders[0][0], binders[0][1], binders[1][0], binders[1][1])


def quant(binders, body):
    for x, X in reversed(binders):
        body = "A. %s e. %s %s" % (x, X, body)
    return body


class Ind:
    """Induction with PH(w) = A. binders BODY(w, binder values).

    body(w, vals) gives the body with binders instantiated (vals: dict name->term).
    For the binary case, the IH uses renamed binders (ren)."""

    def __init__(self, p, ka, binders, body, ren=None):
        self.p, self.ka, self.binders, self.body = p, ka, binders, body
        self.ren = ren or {}
        self.bnames = [b[0] for b in binders]

    def PH(self, w, rn=False):
        names = [self.ren.get(x, x) if rn else x for x in self.bnames]
        vals = dict(zip(self.bnames, names))
        b = self.body(w, vals)
        return quant([(n, X) for n, (_, X) in zip(names, self.binders)], b)

    def B(self, w):
        return self.body(w, {x: x for x in self.bnames})

    def leaf_ctx(self, base):
        bc = bind_ctx(self.binders)
        return "( %s /\\ %s )" % (base, bc) if bc else base

    def close_leaf(self, base, lab, w):
        """lab: ( leaf_ctx(base) -> B(w) ) => ( base -> PH(w) )"""
        if not self.binders:
            return lab
        return ral_close(self.p, base, self.binders, self.B(w), lab)

    def bin_ctx(self):
        return "( %s /\\ ( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) ) )" % (self.ka, self.PH("a", True), self.PH("b", True))

    def bin_ctx0(self):
        return "( %s /\\ ( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) ) )" % (self.ka, self.PH("a"), self.PH("b"))

    def ih(self, H, which, vals, memlabs):
        """( H -> body(which, vals) ) where H extends bin_ctx; memlabs: labels ( H -> val e. X )"""
        p = self.p
        D = self.bin_ctx()
        full = self.PH(which, True)
        get = p.st("simprlr" if which == "a" else "simprrr", [], "( %s -> %s )" % (D, full))
        get = lift_to(p, D, H, get, full)
        if not self.binders:
            return get
        names = [self.ren.get(x, x) for x in self.bnames]
        target = self.body(which, vals)
        if len(self.binders) == 1:
            x = names[0]
            v = vals[self.bnames[0]]
            mid = self.body(which, {self.bnames[0]: x})
            cg = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, v, mid, target))
            r = p.st("rspcv", [cg], "( %s e. %s -> ( %s -> %s ) )" % (v, self.binders[0][1], full, target))
            return p.st("sylc", [memlabs[0], get, r], "( %s -> %s )" % (H, target))
        x, y = names
        v1, v2 = vals[self.bnames[0]], vals[self.bnames[1]]
        mid0 = self.body(which, {self.bnames[0]: x, self.bnames[1]: y})
        mid1 = self.body(which, {self.bnames[0]: v1, self.bnames[1]: y})
        c1 = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, v1, mid0, mid1))
        c2 = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (y, v2, mid1, target))
        r = p.st("rspc2v", [c1, c2], "( ( %s e. %s /\\ %s e. %s ) -> ( %s -> %s ) )" % (
            v1, self.binders[0][1], v2, self.binders[1][1], full, target))
        m = p.st("jca", memlabs, "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (H, v1, self.binders[0][1], v2, self.binders[1][1]))
        return p.st("sylc", [m, get, r], "( %s -> %s )" % (H, target))

    def finish_bin(self, labs):
        """labs: dict op -> label of ( leaf_ctx(bin_ctx()) -> B(node(op)) ).
        Returns label for kexi.13 (with the original binder names in the IH)."""
        p = self.p
        D = self.bin_ctx()
        outs = []
        for op in ("app", "lam", "pi"):
            w = node(op, "a", "b")
            outs.append(self.close_leaf(D, labs[op], w))
        three = "( %s /\\ %s /\\ %s )" % tuple(self.PH(node(op, "a", "b")) for op in ("app", "lam", "pi"))
        j = p.st("3jca", outs, "( %s -> %s )" % (D, three))
        if not self.binders or all(self.ren.get(x, x) == x for x in self.bnames):
            return j
        # convert the renamed IH back
        eqs = []
        for w in ("a", "b"):
            names = [self.ren.get(x, x) for x in self.bnames]
            if len(self.binders) == 1:
                x0, x1 = self.bnames[0], names[0]
                c = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x0, x1, self.body(w, {x0: x0}), self.body(w, {x0: x1})))
                eqs.append(p.st("cbvralvw", [c], "( %s <-> %s )" % (self.PH(w), self.PH(w, True))))
            else:
                (x0, y0), (x1, y1) = self.bnames, names
                c1 = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x0, x1, self.body(w, {x0: x0, y0: y0}), self.body(w, {x0: x1, y0: y0})))
                c2 = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (y0, y1, self.body(w, {x0: x1, y0: y0}), self.body(w, {x0: x1, y0: y1})))
                eqs.append(p.st("cbvral2vw", [c1, c2], "( %s <-> %s )" % (self.PH(w), self.PH(w, True))))
        fa = p.st("anbi2i", [eqs[0]], "( ( a e. KEx /\\ %s ) <-> ( a e. KEx /\\ %s ) )" % (self.PH("a"), self.PH("a", True)))
        fb = p.st("anbi2i", [eqs[1]], "( ( b e. KEx /\\ %s ) <-> ( b e. KEx /\\ %s ) )" % (self.PH("b"), self.PH("b", True)))
        fab = p.st("anbi12i", [fa, fb], "( ( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) ) <-> ( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) ) )" % (
            self.PH("a"), self.PH("b"), self.PH("a", True), self.PH("b", True)))
        f = p.st("anbi2i", [fab], "( %s <-> %s )" % (self.bin_ctx0(), D))
        return p.st("sylbi", [f, j], "( %s -> %s )" % (self.bin_ctx0(), three))

    def run(self, bv, so, co, binlab, A="A"):
        """bv/so/co: labels of ( ( ka /\\ x ) -> PH(...) ) (already closed); binlab from finish_bin"""
        return kexi_ind(self.p, self.ka, lambda w: self.PH(w), dict(bv=bv, so=so, co=co, bin=binlab), A)


def tstr(t):
    if isinstance(t, str):
        return t
    if len(t) == 2:
        return "( %s /\\ %s )" % (tstr(t[0]), tstr(t[1]))
    return "( %s /\\ %s /\\ %s )" % tuple(tstr(x) for x in t)


class Ctx:
    """a hypothesis context given as a nested tuple of conjuncts; get(x) proves ( H -> x )"""

    def __init__(self, p, tup):
        self.p, self.t = p, tup
        self.H = tstr(tup)
        self.paths = {}
        self._walk(tup, [])
        self.memo = {}

    def _walk(self, t, path):
        self.paths.setdefault(tstr(t), list(path))
        if not isinstance(t, str):
            for i, x in enumerate(t):
                self._walk(x, path + [i])

    def node_at(self, path):
        t = self.t
        for i in path:
            t = t[i]
        return t

    def get(self, x):
        if x in self.memo:
            return self.memo[x]
        path = self.paths[x]
        if not path:
            lab = self.p.st("id", [], "( %s -> %s )" % (self.H, self.H))
        else:
            parent = self.node_at(path[:-1])
            plab = self.get(tstr(parent))
            n = len(parent)
            rule = ("simpld", "simprd")[path[-1]] if n == 2 else ("simp1d", "simp2d", "simp3d")[path[-1]]
            lab = self.p.st(rule, [plab], "( %s -> %s )" % (self.H, x))
        self.memo[x] = lab
        return lab

    def imp(self, x):
        return "( %s -> %s )" % (self.H, x)

    def st(self, rule, refs, x):
        return self.p.st(rule, refs, self.imp(x))


def wrap(p, R, ind, A, F_t, ka_build, vals, mem_keys, imp_hyp=None):
    """R: ( ( ka /\\ A e. KEx ) -> PH(A) ).  F_t: final hypothesis tuple.
    ka_build(c) -> label of ( F -> ka ) ; vals: binder -> term; mem_keys: binder -> context
    leaf proving membership; imp_hyp: if the body is ( hyp -> concl ), the context leaf for hyp.
    Returns the final label ( F -> body instance [concl] )."""
    c = Ctx(p, F_t)
    k = ka_build(c)
    a = c.get("%s e. KEx" % A)
    j = c.st("jca", [k, a], "( %s /\\ %s e. KEx )" % (ind.ka, A))
    full = ind.PH(A)
    f = c.st("syl", [j, R], full)
    if ind.binders:
        bnames = ind.bnames
        target = ind.body(A, vals)
        if len(bnames) == 1:
            x = bnames[0]
            cg = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, vals[x], ind.body(A, {x: x}), target))
            r = p.st("rspcv", [cg], "( %s e. %s -> ( %s -> %s ) )" % (vals[x], ind.binders[0][1], full, target))
            f = c.st("sylc", [c.get(mem_keys[x]), f, r], target)
        else:
            x, y = bnames
            mid0 = ind.body(A, {x: x, y: y})
            mid1 = ind.body(A, {x: vals[x], y: y})
            c1 = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, vals[x], mid0, mid1))
            c2 = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (y, vals[y], mid1, target))
            r = p.st("rspc2v", [c1, c2], "( ( %s e. %s /\\ %s e. %s ) -> ( %s -> %s ) )" % (
                vals[x], ind.binders[0][1], vals[y], ind.binders[1][1], full, target))
            m = c.st("jca", [c.get(mem_keys[x]), c.get(mem_keys[y])], "( %s e. %s /\\ %s e. %s )" % (vals[x], ind.binders[0][1], vals[y], ind.binders[1][1]))
            f = c.st("sylc", [m, f, r], target)
        body = target
    else:
        body = full
    if imp_hyp is not None:
        assert body.startswith("( " + imp_hyp + " -> ")
        concl = body[len("( " + imp_hyp + " -> "):-2]
        f = c.st("mpd", [c.get(imp_hyp), f], concl)
    return f
