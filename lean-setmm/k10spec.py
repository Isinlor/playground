#!/usr/bin/env python3
"""Stage E, rule lemmas (k10): each rule of Lean4Lean's IsDefEq/Lookup as a
derivation lemma for ( KDer ` E ), without the ` e. LW ` guards of df-kder
(the guards hold for every instance with arguments of the right sorts).

kdr<rule> : ( ( E e. V /\\ SORTS /\\ PREMS ) -> CONCL e. ( KDer ` E ) )
where SORTS lists the sorts of the rule's variables followed by its side
condition, and PREMS the premises (absent for rules without premises), both
nested as in df-kder.  Writes k10.msrc."""
import genkd as G
from kh import P, L, LV, OMM, rsp_chain

K = "( KDer ` E )"
CL = G.conj([G.closure_conj(r, "d") for r in G.RULES])
RX = "{ d e. ~P LW | %s }" % CL

# ---------------------------------------------------------------- helpers
p = P("klvlw", "Levels lie in ` LW ` .")
p.st("omex", [], "_om e. _V", "1")
p.st("pwid", ["1"], "_om e. ~P _om", "2")
p.st("kulvss", [], "( _om e. ~P _om -> ( KLv ` _om ) C_ LW )", "3")
p.st("ax-mp", ["2", "3"], "( KLv ` _om ) C_ LW", "4")
p.st("sseli", ["4"], "( A e. ( KLv ` _om ) -> A e. LW )", "5")
p.done()

SUBSET = {"KCtx": "kctxss", "KEx": "kexss"}
CLOSED = {"_om": "kuomlw", LV: "klvlw", OMM: "kulvmaplw"}
NUM = {"1o": "1onn", "2o": "2onn", "3o": "3onn", "4o": "4onn", "5o": "5onn"}


def split_pair(t):
    """'<. A , B >.' -> (A, B) or None"""
    tk = t.split()
    if not (tk[0] == "<." and tk[-1] == ">."):
        return None
    depth = 0
    for i, x in enumerate(tk[1:-1], 1):
        if x in ("<.", "(", "{"):
            depth += 1
        elif x in (">.", ")", "}"):
            depth -= 1
        elif x == "," and depth == 0:
            return " ".join(tk[1:i]), " ".join(tk[i + 1:-1])
    return None


class Gen:
    def __init__(self, p, H, sorts):
        self.p, self.H, self.sorts = p, H, sorts   # sorts: var -> (sort, label of ( H -> v e. sort ))
        self.cache = {}

    def st(self, rule, refs, stmt):
        return self.p.st(rule, refs, "( %s -> %s )" % (self.H, stmt))

    def om(self, t):
        """( H -> t e. _om ) for a numeral, a variable of sort _om, or suc of one"""
        if t in NUM or t == "(/)":
            c = self.p.st(NUM.get(t, "peano1"), [], "%s e. _om" % t)
            return self.p.st("a1i", [c], "( %s -> %s e. _om )" % (self.H, t))
        tk = t.split()
        if tk[0] == "suc":
            a = self.om(" ".join(tk[1:]))
            c = self.p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (" ".join(tk[1:]), t))
            return self.p.st("syl", [a, c], "( %s -> %s e. _om )" % (self.H, t))
        srt, lab = self.sorts[t]
        assert srt == "_om", t
        return lab

    def kex(self, t):
        """( H -> t e. KEx ) for a variable of sort KEx or KLift/KInst/KInsL of such"""
        if t in self.sorts:
            srt, lab = self.sorts[t]
            assert srt == "KEx", t
            return lab
        tk = t.split()
        # ( ( KLift ` A ) ` <. N , K >. ) etc.
        assert tk[0] == "(" and tk[1] == "(" and tk[3] == "`", t
        op = tk[2]
        i = 4
        depth = 0
        while True:
            if tk[i] in ("(", "<."):
                depth += 1
            elif tk[i] in (")", ">."):
                if depth == 0:
                    break
                depth -= 1
            i += 1
        a = " ".join(tk[4:i])
        assert tk[i + 1] == "`" and tk[-1] == ")"
        arg = " ".join(tk[i + 2:-1])
        la = self.kex(a)
        if op == "KInsL":
            lu = self.sorts[arg][1]
            return self._ap("kinslex", [la, lu], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (a, arg, OMM, t), t)
        n, k = split_pair(arg)
        lk = self.om(k)
        if op == "KLift":
            ln = self.om(n)
            return self._ap("kliftex", [la, ln, lk], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (a, n, k, t), t)
        assert op == "KInst", t
        ln = self.kex(n)
        return self._ap("kinstex", [la, ln, lk], "( ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) -> %s e. KEx )" % (a, n, k, t), t)

    def _ap(self, lem, labs, closed, t):
        c = self.p.st(lem, [], closed)
        rule = "syl2anc" if len(labs) == 2 else "syl3anc"
        return self.st(rule, labs + [c], "%s e. KEx" % t)

    def lw(self, t):
        """( H -> t e. LW )"""
        if t in self.cache:
            return self.cache[t]
        r = self._lw(t)
        self.cache[t] = r
        return r

    def _lw(self, t):
        if t == "(/)":
            c = self.p.st("lw0", [], "(/) e. LW")
            return self.p.st("a1i", [c], "( %s -> (/) e. LW )" % self.H)
        if t in NUM or t.startswith("suc "):
            a = self.om(t)
            c = self.p.st("kuomlw", [], "( %s e. _om -> %s e. LW )" % (t, t))
            return self.st("syl", [a, c], "%s e. LW" % t)
        sp = split_pair(t)
        if sp:
            a, b = sp
            la, lb = self.lw(a), self.lw(b)
            c = self.p.st("lwop", [], "( ( %s e. LW /\\ %s e. LW ) -> %s e. LW )" % (a, b, t))
            return self.st("syl2anc", [la, lb, c], "%s e. LW" % t)
        if t in self.sorts:
            srt, lab = self.sorts[t]
            if srt in SUBSET:
                c = self.p.st(SUBSET[srt], [], "%s C_ LW" % srt)
                return self.st("sselid", [c, lab], "%s e. LW" % t)
            c = self.p.st(CLOSED[srt], [], "( %s e. %s -> %s e. LW )" % (t, srt, t))
            return self.st("syl", [lab, c], "%s e. LW" % t)
        a = self.kex(t)
        c = self.p.st("kexss", [], "KEx C_ LW")
        return self.st("sselid", [c, a], "%s e. LW" % t)


def gen_rule(r):
    name = "kdr" + r["name"]
    sorts = G.sorts_of(r)
    prems = ["%s e. %s" % (q, K) for q in r["prem"]]
    SR = G.conj(sorts)
    PR = G.conj(prems) if prems else None
    H = "( E e. V /\\ %s /\\ %s )" % (SR, PR) if prems else "( E e. V /\\ %s )" % SR
    Q = r["concl"]
    p = P(name, "Rule ` %s ` as a derivation lemma (Lean4Lean's ` IsDefEq ` / ` Lookup `)." % r["name"])
    Hd = "( %s /\\ d e. ~P LW )" % H
    H2 = "( %s /\\ %s )" % (Hd, CL)

    def emit(rule, refs, stmt):
        return p.st(rule, refs, stmt)
    h0 = p.st("simpll", [], "( %s -> %s )" % (H2, H))
    simp = ("simp1", "simp2", "simp3") if prems else ("simpl", "simpr")
    e1 = p.st(simp[0], [], "( %s -> E e. V )" % H)
    e2 = p.st("syl", [h0, e1], "( %s -> E e. V )" % H2)
    s1 = p.st(simp[1], [], "( %s -> %s )" % (H, SR))
    s2 = p.st("syl", [h0, s1], "( %s -> %s )" % (H2, SR))
    slabs = G.leaves(sorts, s2, H2, emit)
    svars = {}
    for (v, srt), lab in zip(r["vars"], slabs):
        svars[v] = (srt, lab)
    side_lab = slabs[len(r["vars"])] if r["side"] else None
    # the closure clause for this rule, from CL(d)
    c0 = p.st("simpr", [], "( %s -> %s )" % (H2, CL))
    clabs = G.leaves([G.closure_conj(x, "d") for x in G.RULES], c0, H2, emit)
    cl = clabs[[x["name"] for x in G.RULES].index(r["name"])]
    ante = G.conj(([r["side"]] if r["side"] else []) + ["%s e. d" % q for q in r["prem"]] + ["%s e. LW" % Q])
    body = "( %s -> %s e. d )" % (ante, Q)
    step = rsp_chain(p, H2, cl, [(v, s, svars[v][1]) for v, s in r["vars"]], body)
    parts = []
    if r["side"]:
        parts.append((side_lab, r["side"]))
    if prems:
        k1 = p.st("kderval", [], "( E e. V -> %s = |^| %s )" % (K, RX))
        k2 = p.st("syl", [e2, k1], "( %s -> %s = |^| %s )" % (H2, K, RX))
        m1 = p.st("simplr", [], "( %s -> d e. ~P LW )" % H2)
        m2 = p.st("jca", [m1, c0], "( %s -> ( d e. ~P LW /\\ %s ) )" % (H2, CL))
        m3 = p.st("rabid", [], "( d e. %s <-> ( d e. ~P LW /\\ %s ) )" % (RX, CL))
        m4 = p.st("sylibr", [m2, m3], "( %s -> d e. %s )" % (H2, RX))
        m5 = p.st("intss1", [], "( d e. %s -> |^| %s C_ d )" % (RX, RX))
        m6 = p.st("syl", [m4, m5], "( %s -> |^| %s C_ d )" % (H2, RX))
        m7 = p.st("eqsstrd", [k2, m6], "( %s -> %s C_ d )" % (H2, K))
        q1 = p.st(simp[2], [], "( %s -> %s )" % (H, PR))
        q2 = p.st("syl", [h0, q1], "( %s -> %s )" % (H2, PR))
        qlabs = G.leaves(prems, q2, H2, emit)
        for q, ql in zip(r["prem"], qlabs):
            parts.append((p.st("sseldd", [m7, ql], "( %s -> %s e. d )" % (H2, q)), "%s e. d" % q))
    g = Gen(p, H2, svars)
    parts.append((g.lw(Q), "%s e. LW" % Q))
    a = G.build(parts, H2, emit)
    f1 = p.st("mpd", [a, step], "( %s -> %s e. d )" % (H2, Q))
    f2 = p.st("ex", [f1], "( %s -> ( %s -> %s e. d ) )" % (Hd, CL, Q))
    f3 = p.st("ralrimiva", [f2], "( %s -> A. d e. ~P LW ( %s -> %s e. d ) )" % (H, CL, Q))
    f4 = p.st("opex", [], "%s e. _V" % Q)
    f5 = p.st("elintrab", [f4], "( %s e. |^| %s <-> A. d e. ~P LW ( %s -> %s e. d ) )" % (Q, RX, CL, Q))
    f6 = p.st("sylibr", [f3, f5], "( %s -> %s e. |^| %s )" % (H, Q, RX))
    k3 = p.st("kderval", [], "( E e. V -> %s = |^| %s )" % (K, RX))
    k4 = p.st("syl", [e1, k3], "( %s -> %s = |^| %s )" % (H, K, RX))
    p.st("eleqtrrd", [f6, k4], "( %s -> %s e. %s )" % (H, Q, K))
    p.done()


for r in G.RULES:
    gen_rule(r)
open("k10.msrc", "w").write("\n".join(L))
