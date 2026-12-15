#!/usr/bin/env python3
"""Generate the derivation system: rule classes, per-rule soundness glue,
the rule set, derivability, soundness, and per-rule derivation lemmas.

Writes:
  l7defs.msrc  @set CS_<rule> lines giving the statement each hand-written
               semantic core lsem<rule> (in l7.msrc) must prove
  l8.msrc      generated worksheet (expand with expand2.py)
"""
import re

# Premise/conclusion: (kind, [args]); kind in CTX SB TY EQ.
# A premise is (kind, args, used) where used says whether the semantic core
# consumes it.

def J(kind, *args):
    return (kind, list(args))

SO = lambda n: "[[SORT %s]]" % n

RULES = [
    dict(name="cnil", params=[], side=None, prem=[], concl=J("CTX", "[[EPS]]")),
    dict(name="ccons", params=["g", "a", "n"], side=None,
         prem=[(J("CTX", "g"), False), (J("TY", "g", "a", SO("n")), False)],
         concl=J("CTX", "[[CONS g a]]")),
    dict(name="sid", params=["g"], side=None,
         prem=[(J("CTX", "g"), False)], concl=J("SB", "g", "[[ID]]", "g")),
    dict(name="swk", params=["g", "a", "n"], side=None,
         prem=[(J("TY", "g", "a", SO("n")), False)],
         concl=J("SB", "[[CONS g a]]", "[[P]]", "g")),
    dict(name="scomp", params=["g", "d", "e", "s", "t"], side=None,
         prem=[(J("SB", "g", "s", "d"), True), (J("SB", "d", "t", "e"), True)],
         concl=J("SB", "g", "[[SUB t s]]", "e")),
    dict(name="sext", params=["g", "d", "s", "a", "t", "n"], side="n e. _om",
         prem=[(J("SB", "g", "s", "d"), True), (J("TY", "d", "a", SO("n")), True),
               (J("TY", "g", "t", "[[SUB a s]]"), True)],
         concl=J("SB", "g", "[[EXT s t]]", "[[CONS d a]]")),
    dict(name="tvar", params=["g", "a", "n"], side=None,
         prem=[(J("TY", "g", "a", SO("n")), False)],
         concl=J("TY", "[[CONS g a]]", "[[Q]]", "[[SUB a [[P]]]]")),
    dict(name="tsub", params=["g", "d", "s", "t", "a"], side=None,
         prem=[(J("TY", "d", "t", "a"), True), (J("SB", "g", "s", "d"), True)],
         concl=J("TY", "g", "[[SUB t s]]", "[[SUB a s]]")),
    dict(name="tsort", params=["g", "n"], side="n e. _om",
         prem=[(J("CTX", "g"), False)],
         concl=J("TY", "g", SO("n"), SO("suc n"))),
    dict(name="tpi", params=["g", "a", "b", "m", "n"],
         side="( m e. _om /\\ n e. _om )",
         prem=[(J("TY", "g", "a", SO("m")), True),
               (J("TY", "[[CONS g a]]", "b", SO("n")), True)],
         concl=J("TY", "g", "[[PI a b]]", SO("[[IMAX m n]]"))),
    dict(name="tlam", params=["g", "a", "t", "b", "m"], side="m e. _om",
         prem=[(J("TY", "g", "a", SO("m")), True),
               (J("TY", "[[CONS g a]]", "t", "b"), True)],
         concl=J("TY", "g", "[[LAM a t]]", "[[PI a b]]")),
    dict(name="tapp", params=["g", "f", "a", "b", "t"], side=None,
         prem=[(J("TY", "g", "f", "[[PI a b]]"), True), (J("TY", "g", "t", "a"), True)],
         concl=J("TY", "g", "[[APP f t]]", "[[SUB b [[EXT [[ID]] t]]]]")),
    dict(name="tconv", params=["g", "t", "a", "b", "n"], side=None,
         prem=[(J("TY", "g", "t", "a"), True), (J("EQ", "g", "a", "b", SO("n")), True)],
         concl=J("TY", "g", "t", "b")),
    dict(name="erefl", params=["g", "t", "a"], side=None,
         prem=[(J("TY", "g", "t", "a"), True)], concl=J("EQ", "g", "t", "t", "a")),
    dict(name="esym", params=["g", "t", "u", "a"], side=None,
         prem=[(J("EQ", "g", "t", "u", "a"), True)], concl=J("EQ", "g", "u", "t", "a")),
    dict(name="etrans", params=["g", "t", "u", "v", "a"], side=None,
         prem=[(J("EQ", "g", "t", "u", "a"), True), (J("EQ", "g", "u", "v", "a"), True)],
         concl=J("EQ", "g", "t", "v", "a")),
    dict(name="econv", params=["g", "t", "u", "a", "b", "n"], side=None,
         prem=[(J("EQ", "g", "t", "u", "a"), True), (J("EQ", "g", "a", "b", SO("n")), True)],
         concl=J("EQ", "g", "t", "u", "b")),
    dict(name="ebeta", params=["g", "a", "t", "b", "s", "m"], side="m e. _om",
         prem=[(J("TY", "g", "a", SO("m")), True), (J("TY", "[[CONS g a]]", "t", "b"), True),
               (J("TY", "g", "s", "a"), True)],
         concl=J("EQ", "g", "[[APP [[LAM a t]] s]]", "[[SUB t [[EXT [[ID]] s]]]]",
                 "[[SUB b [[EXT [[ID]] s]]]]")),
    dict(name="eeta", params=["g", "a", "f", "b", "m"], side="m e. _om",
         prem=[(J("TY", "g", "a", SO("m")), True), (J("TY", "g", "f", "[[PI a b]]"), True)],
         concl=J("EQ", "g", "[[LAM a [[APP [[SUB f [[P]]]] [[Q]]]]]]", "f", "[[PI a b]]")),
    dict(name="epirr", params=["g", "p", "s", "t"], side=None,
         prem=[(J("TY", "g", "p", SO("(/)")), True), (J("TY", "g", "s", "p"), True),
               (J("TY", "g", "t", "p"), True)],
         concl=J("EQ", "g", "s", "t", "p")),
    dict(name="esort", params=["g", "s", "d", "n"], side="n e. _om",
         prem=[(J("SB", "g", "s", "d"), True)],
         concl=J("EQ", "g", "[[SUB [[SORT n]] s]]", SO("n"), SO("suc n"))),
]

from rules_extra import EXTRA
RULES += EXTRA
from rules_ext2 import EXTRA2
RULES += EXTRA2
from rules_ext3 import EXTRA3
RULES += EXTRA3
from rules_ext4 import EXTRA4
RULES += EXTRA4
from rules_ext5 import EXTRA5
RULES += EXTRA5
from rules_ext6 import EXTRA6
RULES += EXTRA6
from rules_ext7 import EXTRA7
RULES += EXTRA7
from rules_ext8 import EXTRA8
RULES += EXTRA8
from rules_ext9 import EXTRA9
RULES += EXTRA9

CLASSVAR = {"g": "G", "d": "D", "e": "E", "a": "A", "b": "B", "s": "S", "t": "T",
            "u": "U", "v": "V", "f": "F", "p": "P", "m": "M", "n": "N", "c": "C",
            "h": "H", "k": "K", "q": "Q", "x": "X", "w": "W", "j": "J", "l": "L"}


def jm(j):
    kind, args = j
    return "[[J%s %s]]" % (kind, " ,, ".join(args))


def sem(j, bv):
    kind, args = j
    return "[[V%s %s ,, %s]]" % (kind, " ,, ".join(args), bv)


def lvlemma(kind):
    return {"SB": "lvsb", "TY": "lvty", "EQ": "lveq", "CTX": "lvctx"}[kind]


def groups(r):
    js = [jm(p[0]) for p in r["prem"]]
    return [js[i:i + 3] for i in range(0, len(js), 3)]


def gset(g):
    return "{ " + " , ".join(g) + " }"


def pset(r):
    gs = groups(r)
    if not gs:
        return "(/)"
    if len(gs) == 1:
        return gset(gs[0])
    return "( %s u. %s )" % (gset(gs[0]), gset(gs[1]))


def psetex(w, r, P=None, sub=lambda s: s):
    """emit steps proving P e. _V; return label"""
    gs = groups(r)
    if P is None:
        P = pset(r)
    if not gs:
        return w.st("0ex", [], "(/) e. _V")
    lab = {1: "snex", 2: "prex", 3: "tpex"}
    if len(gs) == 1:
        return w.st(lab[len(gs[0])], [], "%s e. _V" % P)
    a = w.st(lab[len(gs[0])], [], "%s e. _V" % sub(gset(gs[0])))
    b = w.st(lab[len(gs[1])], [], "%s e. _V" % sub(gset(gs[1])))
    return w.st("unex", [a, b], "%s e. _V" % P)


def conj(xs):
    if len(xs) == 1:
        return xs[0]
    if len(xs) <= 3:
        return "( " + " /\\ ".join(xs) + " )"
    return "( %s /\\ %s )" % (conj(xs[:3]), conj(xs[3:]))


def cs_stmt(r):
    used = [p[0] for p in r["prem"] if p[1]]
    vs = [sem(j, "z") for j in used]
    vc = sem(r["concl"], "r")
    ps = conj(vs) if vs else None
    if r["side"] and ps:
        ante = "( %s /\\ %s )" % (r["side"], ps)
    elif r["side"]:
        ante = r["side"]
    else:
        ante = ps
    if ante is None:
        return vc
    return "( %s -> %s )" % (ante, vc)


class W:
    """Worksheet writer."""
    def __init__(self):
        self.lines = []
        self.k = 0

    def thm(self, name, desc, hyps=()):
        self.lines.append("@thm " + name)
        self.lines.append("@desc " + desc)
        for h in hyps:
            self.lines.append("@hyp " + h)
        self.k = 0

    def st(self, lab, refs, stmt):
        self.k += 1
        n = "s%d" % self.k
        self.lines.append("%s %s %s :: |- %s" % (n, lab, " ".join(refs), stmt))
        return n

    def end(self):
        self.lines.append("@end")
        self.lines.append("")

    def raw(self, s):
        self.lines.append(s)


def sethood(w, a):
    a = a.strip()
    if a == "(/)":
        return w.st("0ex", [], "(/) e. _V")
    if len(a.split()) == 1 and not a.startswith("[["):
        return w.st("vex", [], "%s e. _V" % a)
    return w.st("opex", [], "%s e. _V" % a)


def lvbi(w, j, bv):
    kind, args = j
    hs = [sethood(w, a) for a in args]
    if kind == "CTX":
        raise ValueError
    return w.st(lvlemma(kind), hs, "( %s e. LV <-> %s )" % (jm(j), sem(j, bv)))


def gen_lval(w, r):
    name = r["name"]
    P = pset(r)
    C = jm(r["concl"])
    side = r["side"]
    core = "( %s C_ LV -> %s e. LV )" % (P, C)
    stmt = "( %s -> %s )" % (side, core) if side else core
    w.thm("lval" + name, "Rule %s preserves validity." % name)
    if r["concl"][0] == "CTX":
        h = sethood(w, r["concl"][1][0])
        a = w.st("lvctx", [h], "%s e. LV" % C)
        b = w.st("a1i", [a], core)
        if side:
            w.st("a1i", [b], stmt)
        w.end()
        return
    H = "( %s /\\ %s C_ LV )" % (side, P) if side else "%s C_ LV" % P
    js = [p[0] for p in r["prem"]]
    k = len(js)
    sj = [w.st("opex", [], "%s e. _V" % jm(j)) for j in js]
    mem = ["%s e. LV" % jm(j) for j in js]
    gs = [list(range(i, min(i + 3, k))) for i in range(0, k, 3)]
    def ssg(g, Pg):
        c = conj([mem[i] for i in g])
        lab = {1: "snss", 2: "prss", 3: "tpss"}[len(g)]
        return w.st(lab, [sj[i] for i in g], "( %s <-> %s C_ LV )" % (c, Pg)), c
    used_idx = [i for i, p in enumerate(r["prem"]) if p[1]]
    vparts = []
    if used_idx:
        hs = w.st("simpr" if side else "id", [], "( %s -> %s C_ LV )" % (H, P))
        if len(gs) == 1:
            ss, c = ssg(gs[0], P)
            cjs = [w.st("sylibr", [hs, ss], "( %s -> %s )" % (H, c))]
        else:
            G1 = gset([jm(js[i]) for i in gs[0]])
            G2 = gset([jm(js[i]) for i in gs[1]])
            un = w.st("unss", [], "( ( %s C_ LV /\\ %s C_ LV ) <-> %s C_ LV )" % (G1, G2, P))
            hu = w.st("sylibr", [hs, un], "( %s -> ( %s C_ LV /\\ %s C_ LV ) )" % (H, G1, G2))
            h1 = w.st("simpld", [hu], "( %s -> %s C_ LV )" % (H, G1))
            h2 = w.st("simprd", [hu], "( %s -> %s C_ LV )" % (H, G2))
            ss1, c1 = ssg(gs[0], G1)
            ss2, c2 = ssg(gs[1], G2)
            cjs = [w.st("sylibr", [h1, ss1], "( %s -> %s )" % (H, c1)),
                   w.st("sylibr", [h2, ss2], "( %s -> %s )" % (H, c2))]
        for i in used_idx:
            gi, pos = i // 3, i % 3
            g = gs[gi]
            cj = cjs[gi]
            if len(g) == 1:
                mi = cj
            elif len(g) == 2:
                mi = w.st(["simpld", "simprd"][pos], [cj], "( %s -> %s )" % (H, mem[i]))
            else:
                mi = w.st(["simp1d", "simp2d", "simp3d"][pos], [cj], "( %s -> %s )" % (H, mem[i]))
            bi = lvbi(w, js[i], "z")
            vparts.append((w.st("sylib", [mi, bi], "( %s -> %s )" % (H, sem(js[i], "z"))),
                           sem(js[i], "z")))
    def build(parts):
        if len(parts) == 1:
            return parts[0]
        if len(parts) <= 3:
            x = conj([p[1] for p in parts])
            return (w.st("jca" if len(parts) == 2 else "3jca", [p[0] for p in parts], "( %s -> %s )" % (H, x)), x)
        a = build(parts[:3])
        b = build(parts[3:])
        x = "( %s /\\ %s )" % (a[1], b[1])
        return (w.st("jca", [a[0], b[0]], "( %s -> %s )" % (H, x)), x)
    if vparts:
        ps, psx = build(vparts)
    else:
        ps = None
    vc = sem(r["concl"], "r")
    if side:
        ph = w.st("simpl", [], "( %s -> %s )" % (H, side))
        if ps:
            ante = w.st("jca", [ph, ps], "( %s -> ( %s /\\ %s ) )" % (H, side, psx))
        else:
            ante = ph
        cs = w.st("lsem" + name, [], "$CS_%s$" % name)
        v = w.st("syl", [ante, cs], "( %s -> %s )" % (H, vc))
    else:
        cs = w.st("lsem" + name, [], "$CS_%s$" % name)
        if ps:
            v = w.st("syl", [ps, cs], "( %s -> %s )" % (H, vc))
        else:
            v = w.st("a1i", [cs], "( %s -> %s )" % (H, vc))
    bc = lvbi(w, r["concl"], "r")
    cl = w.st("sylibr", [v, bc], "( %s -> %s e. LV )" % (H, C))
    if side:
        w.st("ex", [cl], stmt)
    w.end()


def ri_body(r, xv="x"):
    P = pset(r)
    C = jm(r["concl"])
    eq = "%s = <. %s , %s >." % (xv, P, C)
    return "( %s /\\ %s )" % (r["side"], eq) if r["side"] else eq


def exq(params, body):
    s = body
    for p in reversed(params):
        s = "E. %s %s" % (p, s)
    return s


def ri_def(r):
    return "{ x | %s }" % exq(r["params"], ri_body(r))


def gen_lrs(w, r):
    name = r["name"]
    P = pset(r)
    C = jm(r["concl"])
    side = r["side"]
    goal = "( ( 1st ` x ) C_ LV -> ( 2nd ` x ) e. LV )"
    X = "<. %s , %s >." % (P, C)
    w.thm("lrs" + name, "Instances of rule %s preserve validity." % name)
    core = "( %s C_ LV -> %s e. LV )" % (P, C)
    g1 = w.st("lval" + name, [], "( %s -> %s )" % (side, core) if side else core)
    sp = psetex(w, r)
    sc = w.st("opex", [], "%s e. _V" % C)
    a = w.st("fveq2", [], "( x = %s -> ( 1st ` x ) = ( 1st ` %s ) )" % (X, X))
    b = w.st("op1st", [sp, sc], "( 1st ` %s ) = %s" % (X, P))
    c = w.st("eqtrdi", [a, b], "( x = %s -> ( 1st ` x ) = %s )" % (X, P))
    d = w.st("fveq2", [], "( x = %s -> ( 2nd ` x ) = ( 2nd ` %s ) )" % (X, X))
    e = w.st("op2nd", [sp, sc], "( 2nd ` %s ) = %s" % (X, C))
    f = w.st("eqtrdi", [d, e], "( x = %s -> ( 2nd ` x ) = %s )" % (X, C))
    g = w.st("sseq1d", [c], "( x = %s -> ( ( 1st ` x ) C_ LV <-> %s C_ LV ) )" % (X, P))
    h = w.st("eleq1d", [f], "( x = %s -> ( ( 2nd ` x ) e. LV <-> %s e. LV ) )" % (X, C))
    i = w.st("imbi12d", [g, h], "( x = %s -> ( %s <-> %s ) )" % (X, goal, core))
    body = ri_body(r)
    if side:
        j1 = w.st("adantr", [g1], "( %s -> %s )" % (body, core))
        j2 = w.st("adantl", [i], "( %s -> ( %s <-> %s ) )" % (body, goal, core))
        cur = w.st("mpbird", [j1, j2], "( %s -> %s )" % (body, goal))
    else:
        cur = w.st("mpbiri", [g1, i], "( %s -> %s )" % (body, goal))
    ps = r["params"]
    for idx in range(len(ps) - 1, -1, -1):
        cur = w.st("exlimiv", [cur], "( %s -> %s )" % (exq(ps[idx:], body), goal))
    ex = exq(ps, body)
    ab = w.st("abid", [], "( x e. { x | %s } <-> %s )" % (ex, ex))
    df = w.st("df-lr" + name, [], "LR%s = { x | %s }" % (name, ex))
    el = w.st("eleq2i", [df], "( x e. LR%s <-> x e. { x | %s } )" % (name, ex))
    bt = w.st("bitri", [el, ab], "( x e. LR%s <-> %s )" % (name, ex))
    w.st("sylbi", [bt, cur], "( x e. LR%s -> %s )" % (name, goal))
    w.end()


def union_from(names, i):
    if i == len(names) - 1:
        return "LR" + names[i]
    return "( LR%s u. %s )" % (names[i], union_from(names, i + 1))


def csubst(s, params):
    toks = s.split()
    return " ".join(CLASSVAR[t] if t in params else t for t in toks)


def gen_lder(w, r, names, expand):
    """Derivation lemma in class form: instances of rule r extend LDer."""
    name = r["name"]
    ps = r["params"]
    side = r["side"]
    P = expand(pset(r))
    C = expand(jm(r["concl"]))
    body = expand(ri_body(r))
    Pq, Cq = csubst(P, ps), csubst(C, ps)
    sideq = csubst(side, ps) if side else None
    X = "<. %s , %s >." % (Pq, Cq)
    hyps = ["lder%s.%d |- %s e. _V" % (name, k + 1, CLASSVAR[p]) for k, p in enumerate(ps)]
    w.thm("lder" + name, "Deriving with rule %s." % name, hyps)
    # theta_j: body with x := X and p_1..p_{j-1} := classes
    def theta(j):
        b = body.replace("x = <.", X + " = <.", 1)
        toks = b.split()
        sub = set(ps[:j])
        return " ".join(CLASSVAR[t] if t in sub else t for t in toks)
    k = len(ps)
    full = theta(k)
    e = w.st("eqid", [], "%s = %s" % (X, X))
    if side:
        cur = w.st("jctr", [e], "( %s -> %s )" % (sideq, full))
    else:
        cur = e
    for j in range(k - 1, -1, -1):
        p = ps[j]
        lhs = exq(ps[j + 1:], theta(j))
        rhs = exq(ps[j + 1:], theta(j + 1))
        cg = w.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (p, CLASSVAR[p], lhs, rhs))
        sp = w.st("spcegv", [cg], "( %s e. _V -> ( %s -> E. %s %s ) )" % (CLASSVAR[p], rhs, p, lhs))
        f = w.st("ax-mp", ["lder%s.%d" % (name, j + 1), sp], "( %s -> E. %s %s )" % (rhs, p, lhs))
        if side:
            cur = w.st("syl", [cur, f], "( %s -> E. %s %s )" % (sideq, p, lhs))
        else:
            cur = w.st("ax-mp", [cur, f], "E. %s %s" % (p, lhs))
    th1 = exq(ps, theta(0))
    ex = exq(ps, body)
    sx = w.st("opex", [], "%s e. _V" % X)
    c0 = w.st("!cong", [], "( x = %s -> ( %s <-> %s ) )" % (X, ex, th1))
    el = w.st("elab", [sx, c0], "( %s e. { x | %s } <-> %s )" % (X, ex, th1))
    df = w.st("df-lr" + name, [], "LR%s = { x | %s }" % (name, ex))
    e2 = w.st("eleq2i", [df], "( %s e. LR%s <-> %s e. { x | %s } )" % (X, name, X, ex))
    bt = w.st("bitri", [e2, el], "( %s e. LR%s <-> %s )" % (X, name, th1))
    i = names.index(name)
    n = len(names)
    if side:
        m = w.st("sylibr", [cur, bt], "( %s -> %s e. LR%s )" % (sideq, X, name))
        pre = sideq
    else:
        m = w.st("mpbir", [cur, bt], "%s e. LR%s" % (X, name))
        pre = None
    def mem(cls):
        return ("( %s -> %s e. %s )" % (pre, X, cls)) if pre else "%s e. %s" % (X, cls)
    curm = m
    if i < n - 1:
        U = union_from(names, i)
        a = w.st("elun1", [], "( %s e. LR%s -> %s e. %s )" % (X, name, X, U))
        curm = w.st("syl" if pre else "ax-mp", [curm, a], mem(U))
    for jj in range(i - 1, -1, -1):
        Uin = union_from(names, jj + 1)
        U = union_from(names, jj)
        a = w.st("elun2", [], "( %s e. %s -> %s e. %s )" % (X, Uin, X, U))
        curm = w.st("syl" if pre else "ax-mp", [curm, a], mem(U))
    dfr = w.st("df-lrules", [], "LRules = %s" % union_from(names, 0))
    if pre:
        curm = w.st("eleqtrrdi", [curm, dfr], mem("LRules"))
    else:
        curm = w.st("eleqtrri", [curm, dfr], mem("LRules"))
    sp = psetex(w, r, Pq, lambda t: csubst(expand(t), ps))
    sc = w.st("opex", [], "%s e. _V" % Cq)
    ld = w.st("lderi", [sp, sc], "( ( %s e. LRules /\\ %s C_ LDer /\\ %s e. LW ) -> %s e. LDer )"
              % (X, Pq, Cq, Cq))
    if pre:
        w.st("syl3an1", [curm, ld], "( ( %s /\\ %s C_ LDer /\\ %s e. LW ) -> %s e. LDer )"
             % (sideq, Pq, Cq, Cq))
    else:
        w.st("mp3an1", [curm, ld], "( ( %s C_ LDer /\\ %s e. LW ) -> %s e. LDer )"
             % (Pq, Cq, Cq))
    w.end()


def main():
    import subprocess, sys
    import os
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "tool"))
    import expand2
    expand = expand2.expand
    names = [r["name"] for r in RULES]
    with open("l7defs.msrc", "w") as f:
        for r in RULES:
            if r["concl"][0] != "CTX":
                f.write("@set CS_%s %s\n" % (r["name"], cs_stmt(r)))
    w = W()
    w.raw("$( Derivation rules.  Each rule class LR<name> collects the instances")
    w.raw("   <. premises , conclusion >. of one inference rule. $)")
    for r in RULES:
        n = r["name"]
        w.raw("$c LR%s $." % n)
        w.raw("clr%s $a class LR%s $." % (n, n))
    for r in RULES:
        n = r["name"]
        w.raw("${")
        # the bound variables of the definition must be distinct from each other
        # (otherwise an instance identifying two of them is a different statement)
        dvs = sorted({m.group(1) for m in (re.fullmatch(r"([a-z])\]*", t) for t in ri_def(r).split()) if m})
        if len(dvs) > 1:
            w.raw("  $d %s $." % " ".join(dvs))
        w.raw("  $( Instances of rule %s. $)" % n)
        w.raw("  df-lr%s $a |- LR%s = %s $." % (n, n, ri_def(r)))
        w.raw("$}")
    w.raw("")
    for r in RULES:
        gen_lval(w, r)
    for r in RULES:
        gen_lrs(w, r)
    w.raw("$c LRules LDer $.")
    w.raw("clrules $a class LRules $.")
    w.raw("clder $a class LDer $.")
    w.raw("$( The rules of the system. $)")
    w.raw("df-lrules $a |- LRules = %s $." % union_from(names, 0))
    w.raw("$( Derivable judgments: the least set of judgments in the ambient universe")
    w.raw("   closed under the rules. $)")
    w.raw("${")
    w.raw("  $d s x $.")
    w.raw("  df-lder $a |- LDer = |^| { s | ( s C_ LW /\\ A. x e. LRules ( ( ( 1st ` x ) C_ s /\\ ( 2nd ` x ) e. LW ) -> ( 2nd ` x ) e. s ) ) } $.")
    w.raw("$}")
    w.raw("")
    # lrisound
    goal = "( ( 1st ` x ) C_ LV -> ( 2nd ` x ) e. LV )"
    w.thm("lrisound", "Every rule instance preserves validity.")
    k = len(names)
    cur = w.st("lrs" + names[-1], [], "( x e. LR%s -> %s )" % (names[-1], goal))
    for i in range(k - 2, -1, -1):
        U = union_from(names, i)
        Uin = union_from(names, i + 1)
        a = w.st("lrs" + names[i], [], "( x e. LR%s -> %s )" % (names[i], goal))
        b = w.st("elun", [], "( x e. %s <-> ( x e. LR%s \\/ x e. %s ) )" % (U, names[i], Uin))
        c = w.st("jaoi", [a, cur], "( ( x e. LR%s \\/ x e. %s ) -> %s )" % (names[i], Uin, goal))
        cur = w.st("sylbi", [b, c], "( x e. %s -> %s )" % (U, goal))
    df = w.st("df-lrules", [], "LRules = %s" % union_from(names, 0))
    e = w.st("eleq2i", [df], "( x e. LRules <-> x e. %s )" % union_from(names, 0))
    w.st("sylbi", [e, cur], "( x e. LRules -> %s )" % goal)
    w.end()
    with open("l8tail.msrc") as f:
        w.raw(f.read())
    for r in RULES:
        gen_lder(w, r, names, expand)
    with open("l8.msrc", "w") as f:
        f.write("\n".join(w.lines) + "\n")


if __name__ == "__main__":
    main()
