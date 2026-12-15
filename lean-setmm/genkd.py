#!/usr/bin/env python3
"""Generate the Lean4Lean judgment of the k-layer (stage D): the derivability
class KDer, its induction principle, the validity relation KVd, the model
relation KMod, and one soundness closure lemma per rule built on a
hand-written semantic core ksem<rule> (in k5h.msrc).

Writes k5defs.msrc (@set CS_<rule> statements of the cores) and k5gen.msrc.
"""
from genk import ex_proof

D1, D2, D3 = "( _om ^m _om )", "( LW ^m _om )", "( ( LW ^m ( _om ^m _om ) ) ^m _om )"
LV = "( KLv ` _om )"
OMM = "( ( KLv ` _om ) ^m _om )"
NIL = "<. (/) , (/) >."


def LK(g, i, a):
    return "<. (/) , <. %s , <. %s , %s >. >. >." % (g, i, a)


def DQ(g, x, y, a):
    return "<. 1o , <. %s , <. %s , <. %s , %s >. >. >. >." % (g, x, y, a)


def bvar(i): return "<. (/) , %s >." % i
def sort(l): return "<. 1o , %s >." % l
def const(c, u): return "<. 2o , <. %s , %s >. >." % (c, u)
def app(f, a): return "<. 3o , <. %s , %s >. >." % (f, a)
def lam(a, b): return "<. 4o , <. %s , %s >. >." % (a, b)
def pi(a, b): return "<. 5o , <. %s , %s >. >." % (a, b)
def lift(e): return "( ( KLift ` %s ) ` <. 1o , (/) >. )" % e
def inst(e, a): return "( ( KInst ` %s ) ` <. %s , (/) >. )" % (e, a)
def instl(u, e): return "( ( KInsL ` %s ) ` %s )" % (e, u)
def cons(a, g): return "<. 1o , <. %s , %s >. >." % (a, g)


ZERO = "<. (/) , (/) >."
def succ(l): return "<. 1o , %s >." % l
def imax(a, b): return "<. 3o , <. %s , %s >. >." % (a, b)


C, X, L, M, N = "KCtx", "KEx", LV, OMM, "_om"

RULES = [
    dict(name="lk0", vars=[("g", C), ("a", X)], side=None, prem=[],
         concl=LK(cons("a", "g"), "(/)", lift("a"))),
    dict(name="lks", vars=[("g", C), ("a", X), ("b", X), ("i", N)], side=None,
         prem=[LK("g", "i", "b")], concl=LK(cons("a", "g"), "suc i", lift("b"))),
    dict(name="bvar", vars=[("g", C), ("i", N), ("a", X)], side=None,
         prem=[LK("g", "i", "a")], concl=DQ("g", bvar("i"), bvar("i"), "a")),
    dict(name="symm", vars=[("g", C), ("x", X), ("w", X), ("a", X)], side=None,
         prem=[DQ("g", "x", "w", "a")], concl=DQ("g", "w", "x", "a")),
    dict(name="trans", vars=[("g", C), ("x", X), ("w", X), ("z", X), ("a", X)], side=None,
         prem=[DQ("g", "x", "w", "a"), DQ("g", "w", "z", "a")], concl=DQ("g", "x", "z", "a")),
    dict(name="sortdf", vars=[("g", C), ("l", L), ("m", L)],
         side="A. q e. %s ( ( KEv ` l ) ` q ) = ( ( KEv ` m ) ` q )" % D1, prem=[],
         concl=DQ("g", sort("l"), sort("m"), sort(succ("l")))),
    dict(name="constdf", vars=[("g", C), ("c", N), ("u", M), ("w", M), ("k", N), ("t", X)],
         side="( <. c , <. k , t >. >. e. ( 1st ` E ) /\\ A. o e. _om A. q e. %s ( ( KEv ` ( u ` o ) ) ` q ) = ( ( KEv ` ( w ` o ) ) ` q ) )" % D1,
         prem=[], concl=DQ("g", const("c", "u"), const("c", "w"), instl("u", "t"))),
    dict(name="appdf", vars=[("g", C), ("o", X), ("h", X), ("a", X), ("b", X), ("x", X), ("w", X)], side=None,
         prem=[DQ("g", "o", "h", pi("a", "b")), DQ("g", "x", "w", "a")],
         concl=DQ("g", app("o", "x"), app("h", "w"), inst("b", "x"))),
    dict(name="lamdf", vars=[("g", C), ("a", X), ("b", X), ("u", L), ("x", X), ("w", X), ("t", X)], side=None,
         prem=[DQ("g", "a", "b", sort("u")), DQ(cons("a", "g"), "x", "w", "t")],
         concl=DQ("g", lam("a", "x"), lam("b", "w"), pi("a", "t"))),
    dict(name="pidf", vars=[("g", C), ("a", X), ("b", X), ("u", L), ("x", X), ("w", X), ("l", L)], side=None,
         prem=[DQ("g", "a", "b", sort("u")), DQ(cons("a", "g"), "x", "w", sort("l"))],
         concl=DQ("g", pi("a", "x"), pi("b", "w"), sort(imax("u", "l")))),
    dict(name="defeqdf", vars=[("g", C), ("a", X), ("b", X), ("u", L), ("x", X), ("w", X)], side=None,
         prem=[DQ("g", "a", "b", sort("u")), DQ("g", "x", "w", "a")], concl=DQ("g", "x", "w", "b")),
    dict(name="beta", vars=[("g", C), ("a", X), ("x", X), ("b", X), ("w", X)], side=None,
         prem=[DQ(cons("a", "g"), "x", "x", "b"), DQ("g", "w", "w", "a")],
         concl=DQ("g", app(lam("a", "x"), "w"), inst("x", "w"), inst("b", "w"))),
    dict(name="eta", vars=[("g", C), ("x", X), ("a", X), ("b", X)], side=None,
         prem=[DQ("g", "x", "x", pi("a", "b"))],
         concl=DQ("g", lam("a", app(lift("x"), bvar("(/)"))), "x", pi("a", "b"))),
    dict(name="pirr", vars=[("g", C), ("p", X), ("h", X), ("q", X)], side=None,
         prem=[DQ("g", "p", "p", sort(ZERO)), DQ("g", "h", "h", "p"), DQ("g", "q", "q", "p")],
         concl=DQ("g", "h", "q", "p")),
    dict(name="extra", vars=[("g", C), ("k", N), ("l", X), ("r", X), ("t", X), ("u", M)],
         side="<. k , <. l , <. r , t >. >. >. e. ( 2nd ` E )", prem=[],
         concl=DQ("g", instl("u", "l"), instl("u", "r"), instl("u", "t"))),
]


def conj(xs):
    if len(xs) == 1:
        return xs[0]
    if len(xs) <= 3:
        return "( " + " /\\ ".join(xs) + " )"
    return "( %s /\\ %s )" % (conj(xs[:3]), conj(xs[3:]))


def leaves(xs, lab, H, emit):
    """given label lab proving ( H -> conj(xs) ), emit steps; return labels of leaves"""
    if len(xs) == 1:
        return [lab]
    if len(xs) <= 3:
        names = ["simpld", "simprd"] if len(xs) == 2 else ["simp1d", "simp2d", "simp3d"]
        return [emit(names[k], [lab], "( %s -> %s )" % (H, xs[k])) for k in range(len(xs))]
    a = emit("simpld", [lab], "( %s -> %s )" % (H, conj(xs[:3])))
    b = emit("simprd", [lab], "( %s -> %s )" % (H, conj(xs[3:])))
    return leaves(xs[:3], a, H, emit) + leaves(xs[3:], b, H, emit)


def build(parts, H, emit):
    """parts: list of (label, stmt) each proving ( H -> stmt ); returns label of ( H -> conj )"""
    if len(parts) == 1:
        return parts[0][0]
    if len(parts) <= 3:
        return emit("jca" if len(parts) == 2 else "3jca", [p[0] for p in parts],
                    "( %s -> %s )" % (H, conj([p[1] for p in parts])))
    a = build(parts[:3], H, emit)
    b = build(parts[3:], H, emit)
    return emit("jca", [a, b], "( %s -> %s )" % (H, conj([p[1] for p in parts])))


VAL = "<. s , <. f , T >. >."
SAT = lambda g: "( ( KSat ` %s ) ` %s ) = 1o" % (g, VAL)
IV = lambda e: "( ( KI ` %s ) ` %s )" % (e, VAL)


def VLK(g, i, a):
    return "A. s e. %s A. f e. %s ( %s -> ( f ` %s ) e. %s )" % (D1, D2, SAT(g), i, IV(a))


def VDQ(g, x, y, a):
    return "A. s e. %s A. f e. %s ( %s -> ( %s = %s /\\ %s e. %s ) )" % (D1, D2, SAT(g), IV(x), IV(y), IV(x), IV(a))


def split_j(j):
    t = j.split()
    assert t[0] == "<." and t[-1] == ">."
    from genk import top_split
    parts = top_split(t[1:-1], ",")
    tag = " ".join(parts[0])
    rest = " ".join(parts[1])
    comps = []
    while True:
        tt = rest.split()
        if tt[0] == "<." and tt[-1] == ">." and len(top_split(tt[1:-1], ",")) == 2:
            p = top_split(tt[1:-1], ",")
            comps.append(" ".join(p[0]))
            rest = " ".join(p[1])
            if len(comps) == (2 if tag == "(/)" else 3):
                comps.append(rest)
                break
        else:
            raise ValueError(j)
    return tag, comps


def vj(j):
    tag, c = split_j(j)
    return VLK(*c) if tag == "(/)" else VDQ(*c)


def comp_ex(term, lab, emit_raw):
    t = term.split()
    if len(t) == 1 and t[0] not in ("(/)",):
        emit_raw("%s vex :: |- %s e. _V" % (lab, term))
        return lab
    if t[0] == "suc" and len(t) == 2:
        emit_raw("%sa vex :: |- %s e. _V" % (lab, t[1]))
        emit_raw("%s sucex %sa :: |- %s e. _V" % (lab, lab, term))
        return lab
    for ln in ex_proof(term, lab):
        emit_raw(ln)
    return lab


PJ = dict(G="( 1st ` ( 2nd ` j ) )", I="( 1st ` ( 2nd ` ( 2nd ` j ) ) )", A3="( 2nd ` ( 2nd ` ( 2nd ` j ) ) )",
          Y="( 1st ` ( 2nd ` ( 2nd ` ( 2nd ` j ) ) ) )", A4="( 2nd ` ( 2nd ` ( 2nd ` ( 2nd ` j ) ) ) )")
VALJ = "( ( ( 1st ` j ) = (/) -> %s ) /\\ ( ( 1st ` j ) = 1o -> %s ) )" % (
    VLK(PJ["G"], PJ["I"], PJ["A3"]), VDQ(PJ["G"], PJ["I"], PJ["Y"], PJ["A4"]))
SD = "{ j e. LW | %s }" % VALJ


def closure_conj(r, d):
    prems = ([r["side"]] if r["side"] else []) + ["%s e. %s" % (p, d) for p in r["prem"]]
    ante = conj(prems + ["%s e. LW" % r["concl"]])
    body = "( %s -> %s e. %s )" % (ante, r["concl"], d)
    for v, srt in reversed(r["vars"]):
        body = "A. %s e. %s %s" % (v, srt, body)
    return body


def sorts_of(r):
    return ["%s e. %s" % (v, srt) for v, srt in r["vars"]] + ([r["side"]] if r["side"] else [])


def cs_stmt(r):
    pv = [vj(p) for p in r["prem"]]
    core = "( %s -> %s )" % (conj(pv), vj(r["concl"])) if pv else vj(r["concl"])
    return "( ( T KMod E /\\ %s ) -> %s )" % (conj(sorts_of(r)), core)


class W:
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

    def raw(self, s):
        self.lines.append(s)

    def end(self):
        self.lines += ["@end", ""]


def gen_snd(w, r):
    name = r["name"]
    n = len(r["vars"])
    ctx = ["T KMod E"]
    for v, srt in r["vars"]:
        ctx.append("( %s /\\ %s e. %s )" % (ctx[-1], v, srt))
    Cn = ctx[-1]
    prems = ([r["side"]] if r["side"] else []) + ["%s e. %s" % (p, SD) for p in r["prem"]]
    ante = conj(prems + ["%s e. LW" % r["concl"]])
    H = "( %s /\\ %s )" % (Cn, ante)
    cl = closure_conj(r, SD)
    w.thm("ksnd" + name, "Rule %s preserves validity." % name)
    # sort facts
    facts = []
    for k, (v, srt) in enumerate(r["vars"]):
        lab = w.st("simpr", [], "( %s -> %s e. %s )" % (ctx[k + 1], v, srt))
        for kk in range(k + 2, n + 1):
            lab = w.st("adantr", [lab], "( %s -> %s e. %s )" % (ctx[kk], v, srt))
        lab = w.st("adantr", [lab], "( %s -> %s e. %s )" % (H, v, srt))
        facts.append((lab, "%s e. %s" % (v, srt)))
    km = w.st("simpl", [], "( %s -> %s )" % (H, Cn))
    for kk in range(n):
        km = w.st("simpld", [km], "( %s -> %s )" % (H, ctx[n - kk - 1]))
    ha = w.st("simpr", [], "( %s -> %s )" % (H, ante))
    items = prems + ["%s e. LW" % r["concl"]]
    lv = leaves(items, ha, H, lambda lab, refs, stmt: w.st(lab, refs, stmt))
    pos = 0
    if r["side"]:
        facts.append((lv[0], r["side"]))
        pos = 1
    pvs = []
    for p in r["prem"]:
        tag, comps = split_j(p)
        hs = []
        for ci, ct in enumerate(comps):
            hs.append(comp_ex(ct, "x%dc%d" % (pos, ci), w.raw))
        lem = "kslk" if tag == "(/)" else "ksdq"
        bi = w.st(lem, hs, "( %s e. %s <-> ( %s e. LW /\\ %s ) )" % (p, SD, p, vj(p)))
        m = w.st("simprbi", [bi], "( %s e. %s -> %s )" % (p, SD, vj(p)))
        pvs.append((w.st("syl", [lv[pos], m], "( %s -> %s )" % (H, vj(p))), vj(p)))
        pos += 1
    clw = lv[pos]
    sl = build(facts, H, lambda lab, refs, stmt: w.st(lab, refs, stmt))
    ante2 = w.st("jca", [km, sl], "( %s -> ( T KMod E /\\ %s ) )" % (H, conj(sorts_of(r))))
    core = w.st("ksem" + name, [], "$CS_%s$" % name)
    if pvs:
        pv = build(pvs, H, lambda lab, refs, stmt: w.st(lab, refs, stmt))
        c1 = w.st("syl", [ante2, core], "( %s -> ( %s -> %s ) )" % (H, conj([x[1] for x in pvs]), vj(r["concl"])))
        cv = w.st("mpd", [pv, c1], "( %s -> %s )" % (H, vj(r["concl"])))
    else:
        cv = w.st("syl", [ante2, core], "( %s -> %s )" % (H, vj(r["concl"])))
    tag, comps = split_j(r["concl"])
    hs = [comp_ex(ct, "y%d" % ci, w.raw) for ci, ct in enumerate(comps)]
    lem = "kslk" if tag == "(/)" else "ksdq"
    bc = w.st(lem, hs, "( %s e. %s <-> ( %s e. LW /\\ %s ) )" % (r["concl"], SD, r["concl"], vj(r["concl"])))
    j = w.st("jca", [clw, cv], "( %s -> ( %s e. LW /\\ %s ) )" % (H, r["concl"], vj(r["concl"])))
    c = w.st("sylibr", [j, bc], "( %s -> %s e. %s )" % (H, r["concl"], SD))
    body = "( %s -> %s e. %s )" % (ante, r["concl"], SD)
    e = w.st("ex", [c], "( %s -> %s )" % (Cn, body))
    for k in range(n, 0, -1):
        v, srt = r["vars"][k - 1]
        body = "A. %s e. %s %s" % (v, srt, body)
        e = w.st("ralrimiva", [e], "( %s -> %s )" % (ctx[k - 1], body))
    w.end()


def gen_basics(w):
    CL = lambda d: conj([closure_conj(r, d) for r in RULES])
    RAB = "{ d e. ~P LW | %s }" % CL("d")
    # kderlw: LW is closed
    w.thm("kderlw", "` LW ` is closed under the rules.")
    parts = []
    for r in RULES:
        prems = ([r["side"]] if r["side"] else []) + ["%s e. LW" % p for p in r["prem"]]
        items = prems + ["%s e. LW" % r["concl"]]
        ante = conj(items)
        lab = w.st("id", [], "( %s -> %s )" % (ante, ante))
        lv = leaves(items, lab, ante, lambda l, refs, stmt: w.st(l, refs, stmt))
        body = "( %s -> %s e. LW )" % (ante, r["concl"])
        cur = lv[-1]
        for v, srt in reversed(r["vars"]):
            body = "A. %s e. %s %s" % (v, srt, body)
            cur = w.st("rgenw", [cur], body)
        parts.append((cur, body))
    def bld(ps):
        if len(ps) == 1:
            return ps[0]
        if len(ps) <= 3:
            st = conj([p[1] for p in ps])
            return (w.st("3pm3.2i" if len(ps) == 3 else "pm3.2i", [p[0] for p in ps], st), st)
        a = bld(ps[:3]); b = bld(ps[3:])
        st = "( %s /\\ %s )" % (a[1], b[1])
        return (w.st("pm3.2i", [a[0], b[0]], st), st)
    bld(parts)
    w.end()
    # kderval
    w.thm("kderval", "Value of derivability.")
    a = w.st("!cong", [], "( e = E -> |^| { d e. ~P LW | %s } = |^| %s )" % (CL("d").replace(" E )", " e )"), RAB))
    b = w.st("df-kder", [], "KDer = ( e e. _V |-> |^| { d e. ~P LW | %s } )" % CL("d").replace(" E )", " e )"))
    c = w.st("fvmptg", [a, b], "( ( E e. _V /\\ |^| %s e. _V ) -> ( KDer ` E ) = |^| %s )" % (RAB, RAB))
    l1 = w.st("lwex", [], "LW e. _V")
    l2 = w.st("pwid", [l1], "LW e. ~P LW")
    l3 = w.st("kderlw", [], CL("LW"))
    l4 = w.st("!cong", [], "( d = LW -> ( %s <-> %s ) )" % (CL("d"), CL("LW")))
    l5 = w.st("rspcev", [l4], "( ( LW e. ~P LW /\\ %s ) -> E. d e. ~P LW %s )" % (CL("LW"), CL("d")))
    l6 = w.st("mp2an", [l2, l3, l5], "E. d e. ~P LW %s" % CL("d"))
    l7 = w.st("intexrab", [], "( E. d e. ~P LW %s <-> |^| %s e. _V )" % (CL("d"), RAB))
    l8 = w.st("mpbi", [l6, l7], "|^| %s e. _V" % RAB)
    l9 = w.st("mpan2", [l8, c], "( E e. _V -> ( KDer ` E ) = |^| %s )" % RAB)
    l10 = w.st("elex", [], "( E e. V -> E e. _V )")
    w.st("syl", [l10, l9], "( E e. V -> ( KDer ` E ) = |^| %s )" % RAB)
    w.end()
    # kderss
    w.thm("kderss", "Derivable judgments lie in ` LW ` .")
    a = w.st("kderval", [], "( E e. V -> ( KDer ` E ) = |^| %s )" % RAB)
    b = w.st("!cong", [], "( d = LW -> ( %s <-> %s ) )" % (CL("d"), CL("LW")))
    c = w.st("intminss", [b], "( ( LW e. ~P LW /\\ %s ) -> |^| %s C_ LW )" % (CL("LW"), RAB))
    l1 = w.st("lwex", [], "LW e. _V")
    l2 = w.st("pwid", [l1], "LW e. ~P LW")
    l3 = w.st("kderlw", [], CL("LW"))
    l4 = w.st("mp2an", [l2, l3, c], "|^| %s C_ LW" % RAB)
    w.st("eqsstrdi", [a, l4], "( E e. V -> ( KDer ` E ) C_ LW )")
    w.end()
    # kderind
    H = "( E e. V /\\ S C_ LW /\\ %s )" % CL("S")
    w.thm("kderind", "Induction on derivations.")
    a = w.st("kderval", [], "( E e. V -> ( KDer ` E ) = |^| %s )" % RAB)
    a2 = w.st("3ad2ant1", [a], "( %s -> ( KDer ` E ) = |^| %s )" % (H, RAB))
    b = w.st("!cong", [], "( d = S -> ( %s <-> %s ) )" % (CL("d"), CL("S")))
    c = w.st("intminss", [b], "( ( S e. ~P LW /\\ %s ) -> |^| %s C_ S )" % (CL("S"), RAB))
    l1 = w.st("lwex", [], "LW e. _V")
    l2 = w.st("elpw2", [l1], "( S e. ~P LW <-> S C_ LW )")
    l3 = w.st("simp2", [], "( %s -> S C_ LW )" % H)
    l4 = w.st("sylibr", [l3, l2], "( %s -> S e. ~P LW )" % H)
    l5 = w.st("simp3", [], "( %s -> %s )" % (H, CL("S")))
    l6 = w.st("syl2anc", [l4, l5, c], "( %s -> |^| %s C_ S )" % (H, RAB))
    w.st("eqsstrd", [a2, l6], "( %s -> ( KDer ` E ) C_ S )" % H)
    w.end()


def gen_tail(w):
    CLS = conj([closure_conj(r, SD) for r in RULES])
    w.thm("ksound", "Soundness: every derivable judgment is valid in every model of the environment.")
    a = w.st("kmodrel", [], "Rel KMod")
    b = w.st("brrelex2", [], "( ( Rel KMod /\\ T KMod E ) -> E e. _V )")
    c = w.st("mpan", [a, b], "( T KMod E -> E e. _V )")
    d = w.st("ssrab2", [], "%s C_ LW" % SD)
    d2 = w.st("a1i", [d], "( T KMod E -> %s C_ LW )" % SD)
    parts = []
    for r in RULES:
        parts.append((w.st("ksnd" + r["name"], [], "( T KMod E -> %s )" % closure_conj(r, SD)), closure_conj(r, SD)))
    cl = build(parts, "T KMod E", lambda lab, refs, stmt: w.st(lab, refs, stmt))
    e = w.st("kderind", [], "( ( E e. _V /\\ %s C_ LW /\\ %s ) -> ( KDer ` E ) C_ %s )" % (SD, CLS, SD))
    w.st("syl3anc", [c, d2, cl, e], "( T KMod E -> ( KDer ` E ) C_ %s )" % SD)
    w.end()


def gen_sel(w):
    for kind in ("lk", "dq"):
        if kind == "lk":
            J = LK("G", "I", "A")
            hy = ["G", "I", "A"]
            target = VLK("G", "I", "A")
        else:
            J = DQ("G", "X", "Y", "A")
            hy = ["G", "X", "Y", "A"]
            target = VDQ("G", "X", "Y", "A")
        name = "ks" + kind
        hyps = ["%s.%d |- %s e. _V" % (name, k + 1, v) for k, v in enumerate(hy)]
        w.thm(name, "Membership of a %s judgment in the set of valid judgments." % ("lookup" if kind == "lk" else "definitional equality"), hyps)
        H = ["%s.%d" % (name, k + 1) for k in range(len(hy))]
        VJ = VALJ.replace("( 1st ` j )", "( 1st ` %s )" % J).replace("( 2nd ` j )", "( 2nd ` %s )" % J)
        a = w.st("!cong", [], "( j = %s -> ( %s <-> %s ) )" % (J, VALJ, VJ))
        b = w.st("elrab", [a], "( %s e. %s <-> ( %s e. LW /\\ %s ) )" % (J, SD, J, VJ))
        # successive projections
        t, c = split_j(J)
        inner = J.split(None, 3)[3]  # after '<. tag ,'
        inner = inner[:-3].strip()
        cur = VJ
        steps = []
        # chain of nested pairs
        pairs = []
        x = inner
        while True:
            tt = x.split()
            if tt[0] == "<." and tt[-1] == ">.":
                from genk import top_split
                pp = top_split(tt[1:-1], ",")
                if len(pp) == 2:
                    pairs.append((x, " ".join(pp[0]), " ".join(pp[1])))
                    x = " ".join(pp[1])
                    if len(pairs) == len(hy) - 1:
                        break
                    continue
            break
        tag = "(/)" if kind == "lk" else "1o"
        tagex = w.st("0ex" if kind == "lk" else "1oex", [], "%s e. _V" % tag)
        ex_inner = w.st("opex", [], "%s e. _V" % inner)
        e1 = w.st("op1st", [tagex, ex_inner], "( 1st ` %s ) = %s" % (J, tag))
        e2 = w.st("op2nd", [tagex, ex_inner], "( 2nd ` %s ) = %s" % (J, inner))
        eqs = [(e2, "( 2nd ` %s )" % J, inner)]
        # pair components sethood
        for k, (pr, l, rr) in enumerate(pairs):
            lex = H[k]
            if k == len(pairs) - 1:
                rex = H[k + 1]
            else:
                rex = w.st("opex", [], "%s e. _V" % rr)
            p1 = w.st("op1st", [lex, rex], "( 1st ` %s ) = %s" % (pr, l))
            p2 = w.st("op2nd", [lex, rex], "( 2nd ` %s ) = %s" % (pr, rr))
            eqs.append((p2, "( 2nd ` %s )" % pr, rr))
            eqs.append((p1, "( 1st ` %s )" % pr, l))
        eqs.append((e1, "( 1st ` %s )" % J, tag))
        last = None
        for lab, lhs, rhs in eqs:
            nxt = cur.replace(lhs, rhs)
            if nxt == cur:
                continue
            cg = w.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (lhs, rhs, cur, nxt))
            bi = w.st("ax-mp", [lab, cg], "( %s <-> %s )" % (cur, nxt))
            last = bi if last is None else w.st("bitri", [last, bi], "( %s <-> %s )" % (VJ, nxt))
            cur = nxt
        # cur = ( ( tag = (/) -> P ) /\ ( tag = 1o -> Q ) )
        import re
        m = re.match(r"^\( \( %s = \(/\) -> (.*) \) /\\ \( %s = 1o -> (.*) \) \)$" % (re.escape(tag), re.escape(tag)), cur)
        P, Q = m.group(1), m.group(2)
        if kind == "lk":
            t1 = w.st("eqid", [], "(/) = (/)")
            t2 = w.st("pm5.5", [], "( (/) = (/) -> ( ( (/) = (/) -> %s ) <-> %s ) )" % (P, P))
            t3 = w.st("ax-mp", [t1, t2], "( ( (/) = (/) -> %s ) <-> %s )" % (P, P))
            f1 = w.st("1n0", [], "1o =/= (/)")
            f2 = w.st("necomi", [f1], "(/) =/= 1o")
            f3 = w.st("neii", [f2], "-. (/) = 1o")
            f4 = w.st("pm2.21i", [f3], "( (/) = 1o -> %s )" % Q)
            f5 = w.st("biantru", [f4], "( ( (/) = (/) -> %s ) <-> ( ( (/) = (/) -> %s ) /\\ ( (/) = 1o -> %s ) ) )" % (P, P, Q))
        else:
            f1 = w.st("1n0", [], "1o =/= (/)")
            f3 = w.st("neii", [f1], "-. 1o = (/)")
            f4 = w.st("pm2.21i", [f3], "( 1o = (/) -> %s )" % P)
            t1 = w.st("eqid", [], "1o = 1o")
            t2 = w.st("pm5.5", [], "( 1o = 1o -> ( ( 1o = 1o -> %s ) <-> %s ) )" % (Q, Q))
            t3 = w.st("ax-mp", [t1, t2], "( ( 1o = 1o -> %s ) <-> %s )" % (Q, Q))
            f5 = w.st("biantrur", [f4], "( ( 1o = 1o -> %s ) <-> ( ( 1o = (/) -> %s ) /\\ ( 1o = 1o -> %s ) ) )" % (Q, P, Q))
        g1 = w.st("bitr3i", [f5, t3], "( %s <-> %s )" % (cur, target))
        g2 = w.st("bitri", [last, g1], "( %s <-> %s )" % (VJ, target))
        g3 = w.st("anbi2i", [g2], "( ( %s e. LW /\\ %s ) <-> ( %s e. LW /\\ %s ) )" % (J, VJ, J, target))
        w.st("bitri", [b, g3], "( %s e. %s <-> ( %s e. LW /\\ %s ) )" % (J, SD, J, target))
        w.end()


def main():
    defs = ["@set CS_%s %s" % (r["name"], cs_stmt(r)) for r in RULES]
    open("k5defs.msrc", "w").write("\n".join(defs) + "\n")
    w = W()
    CLd = conj([closure_conj(r, "d") for r in RULES])
    w.raw("$( The judgment: the least set of lookup facts")
    w.raw("   ` <. (/) , <. G , <. I , A >. >. >. ` ( Lean4Lean's ` Lookup G I A ` ) and")
    w.raw("   definitional equalities ` <. 1o , <. G , <. X , <. Y , A >. >. >. >. ` ")
    w.raw("   ( ` G |- X == Y : A ` ) closed under the rules of ` VEnv.IsDefEq ` , for the")
    w.raw("   environment ` E = <. constants , defeqs >. ` . $)")
    w.raw("")
    w.raw("$c KDer $.")
    w.raw("$( Extend class notation with derivability. $)")
    w.raw("ckder $a class KDer $.")
    allv = sorted(set("e d q o".split() + [v for r in RULES for v, _ in r["vars"]]))
    w.raw("${")
    w.raw("  $d %s $." % " ".join(allv))
    w.raw("  $( Define derivability in an environment. $)")
    w.raw("  df-kder $a |- KDer = ( e e. _V |-> |^| { d e. ~P LW | %s } ) $." % CLd.replace(" E )", " e )"))
    w.raw("$}")
    w.raw("")
    gen_basics(w)
    gen_sel(w)
    open("k5gen.msrc", "w").write("\n".join(w.lines) + "\n")
    # soundness glue appended after the cores by k5spec
    w2 = W()
    for r in RULES:
        gen_snd(w2, r)
    open("k5snd.msrc", "w").write("\n".join(w2.lines) + "\n")
    open("k5cl.txt", "w").write(CLd + "\n")
    w3 = W()
    gen_tail(w3)
    open("k5tail1.msrc", "w").write("\n".join(w3.lines) + "\n")


if __name__ == "__main__":
    main()
