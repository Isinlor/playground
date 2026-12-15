#!/usr/bin/env python3
"""A small proof planner for the nested step's final context: a target is
proved by introducing its quantifiers over level valuations, constructors and
formers, its guards and its conjunctions, down to atoms; an atom is a
hypothesis, or one of Step 4c's facts at the auxiliary model (kn4g's general
facts at the current constructor, former or owner and level valuation, or the
block's levels ` SGN ` of it), or else a needed fact: its closure over the
variables and guards in scope that it mentions, which becomes a hypothesis.
` plan ` collects the needed facts (a dry run); ` prove ` emits the proof."""
import re
from kind import Ctx, tstr
from kasm import tinst, tsub
from k13b import D1, D2, D3, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k41h import NF, Mm, Os, USp
from k72c import SGs
from k81c import SGN
from k82a import ORC
from kn4c import split_q, split_bin, conj_parts, inst_fam, FAMS
import k87b
from k87b import Gs, VAR, OJN

DOMS = (D1, Mm, ORC, NF)
SGB = SGs[len("( n e. _om |-> "):-2]
SIGS = (("id", None), ("n1", "n1"), ("j'", "j'"))
CANON = {D1: ("s0", "l1", "x0", "z0"), Mm: ("j1", "m1", "y0", "w0"), ORC: ("j1", "m1", "y0", "w0"), NF: ("t1", "e0", "d0", "q0")}
FRESH = ("k1", "v1", "p1", "q1", "y1", "z1", "x1", "g1", "h1", "m0", "l0", "r1", "u0", "i0", "w1", "s1")


def sig_term(kind, zs):
    if kind == "id":
        return zs
    return "( %s e. _om |-> %s )" % (kind, tsub(SGB, {"n": kind, "s": zs}))


def lookup4c(atom, scope):
    """( fam , k , var , val , valsrc , sigkind , zs ) with inst_fam = atom , or None"""
    zss = [v for v, d in scope if d == D1]
    jvs = [(v, d) for v, d in scope if d in (Mm, ORC)]
    evs = [v for v, d in scope if d == NF]
    for fam in ("LSJ", "LSE", "LJ", "LE"):
        var, bv, dom = VAR[fam]
        vals = []
        if var == "J":
            vals = [(j, ("J", j, d)) for j, d in jvs]
        else:
            vals = [(e, ("E", e, NF)) for e in evs] + [(Os(j), ("O", j, d)) for j, d in jvs]
        sigs = [(None, None, None)] if "S" not in fam else [(sig_term(kd, z), kd, z) for z in zss for kd, _ in SIGS]
        for val, src in vals:
            for sig, kd, z in sigs:
                for k in range(len(FAMS[fam])):
                    if inst_fam(fam, k, var, val, sig) == atom:
                        return (fam, k, var, val, src, kd, z)
    return None


def closure(atom, scope, guards):
    """the atom quantified over the scope variables it mentions ( in order ) , with the guards that mention only those"""
    tok = set(atom.split())
    used = [(v, d) for v, d in scope if v in tok]
    uv = set(v for v, d in used)
    gs = [g for g in guards if (set(g.split()) & set(v for v, d in scope)) and set(v for v, d in scope if v in g.split()) <= uv]
    body = atom
    for g in reversed(gs):
        body = "( %s -> %s )" % (g, body)
    names = {}
    taken = set(atom.split()) | set(" ".join(gs).split())
    for v, d in used:
        nm = [x for x in CANON[d] if x not in taken and x not in names.values()][0]
        names[v] = nm
    body = tsub(body, names)
    out = body
    for v, d in reversed(used):
        out = "A. %s e. %s %s" % (names[v], d, out)
    return out, used, gs, names


class Planner:
    def __init__(self, avail):
        """avail : the hypotheses that may be used ( strings )"""
        self.avail = set(avail)
        self.needs = []
        self.g4c = []

    def run(self, p, c, tgt, scope=(), guards=(), dry=True):
        scope, guards = list(scope), list(guards)
        if tgt in guards or tgt in self.avail or lookup4c(tgt, scope):
            return self.atom(p, c, tgt, scope, guards, dry)
        q = split_q(tgt)
        if q and q[1] in DOMS:
            x, dom, body = q
            tok = set(tgt.split()) | (set(c.H.split()) if c is not None else set()) | set(v for v, d in scope)
            v = [w for w in FRESH if w not in tok][0]
            if dry:
                return self.run(p, c, tsub(body, {x: v}), scope + [(v, dom)], guards, True)
            return ral_intro(p, c, x, v, dom, lambda w: tsub(body, {x: w}), lambda c2: self.run(p, c2, tsub(body, {x: v}), scope + [(v, dom)], guards, False))
        b = split_bin(tgt, "->")
        if b and (set(b[0].split()) & set(v for v, d in scope)):
            G, X = b
            if dry:
                return self.run(p, c, X, scope, guards + [G], True)
            c2 = Ctx(p, (c.t, G))
            r = self.run(p, c2, X, scope, guards + [G], False)
            return p.st("ex", [r], "( %s -> %s )" % (c.H, tgt))
        ps = conj_parts(tgt)
        if len(ps) > 1:
            labs = [self.run(p, c, x, scope, guards, dry) for x in ps]
            if dry:
                return None
            return c.st("jca" if len(ps) == 2 else "3jca", labs, tgt)
        return self.atom(p, c, tgt, scope, guards, dry)

    def atom(self, p, c, a, scope, guards, dry):
        if a in guards:
            return None if dry else c.get(a)
        if a in self.avail:
            if dry:
                if a not in self.needs:
                    self.needs.append(a)
                return None
            return c.get(a)
        r = lookup4c(a, scope)
        if r:
            fam, k, var, val, src, kd, z = r
            g = Gs(fam, k)
            if g not in self.g4c:
                self.g4c.append(g)
            if src[0] == "O" and OJN not in self.g4c:
                self.g4c.append(OJN)
            if dry:
                return None
            return self.emit4c(p, c, r)
        cl, used, gs, names = closure(a, scope, guards)
        if dry:
            if cl not in self.needs:
                self.needs.append(cl)
            return None
        lab = c.get(cl)
        body = cl
        for v, d in used:
            qq = split_q(body)
            assert qq[0] == names[v] and qq[1] == d
            lab = rsp_at(p, c, qq[0], v, d, lambda w, qq=qq: tsub(qq[2], {qq[0]: w}), lab, c.get("%s e. %s" % (v, d)))
            body = tsub(qq[2], {qq[0]: v})
        for g in gs:
            sb = split_bin(body, "->")
            assert sb[0] == g
            lab = c.st("mpd", [c.get(g), lab], sb[1])
            body = sb[1]
        assert body == a
        return lab

    def emit4c(self, p, c, r):
        fam, k, var, val, src, kd, z = r
        bvar, bv, dom = VAR[fam]
        lab = c.get(Gs(fam, k))
        sig = None
        if "S" in fam:
            sig = sig_term(kd, z)
            zD = c.get("%s e. %s" % (z, D1))
            if kd == "id":
                sD = zD
            else:
                KLO = "( ( KLv ` _om ) ^m _om )"
                us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
                SGj = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` %s ) )" % (USp, z)
                sgj = c.st("syl2anc", [zD, us, p.st("kusucl", [], "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (z, D1, USp, KLO, SGj, D1))], "%s e. %s" % (SGj, D1))
                if sig == SGj:
                    sD = sgj
                else:
                    ej = p.st("cbvmptv", [p.st("!cong", [], "( j = %s -> ( ( KEv ` ( %s ` j ) ) ` %s ) = %s )" % (kd, USp, z, tsub(SGB, {"n": kd, "s": z})))], "%s = %s" % (SGj, sig))
                    sD = c.st("eqeltrrd", [c.st("a1i", [ej], "%s = %s" % (SGj, sig)), sgj], "%s e. %s" % (sig, D1))
            lab = rsp_at(p, c, "l'", sig, D1, lambda w: "A. %s e. %s %s" % (bv, dom, inst_fam(fam, k, bvar, bv, w)), lab, sD)
        kind, v0, d0 = src
        vD = c.get("%s e. %s" % (v0, d0))
        if d0 == ORC:
            vD = c.st("syl", [vD, p.st("elrabi", [], "( %s e. %s -> %s e. %s )" % (v0, ORC, v0, Mm))], "%s e. %s" % (v0, Mm))
        if kind == "O":
            vD = rsp_at(p, c, "o", v0, Mm, lambda o: "%s e. %s" % (Os(o), NF), c.get(OJN), vD)
        return rsp_at(p, c, bv, val, dom, lambda w: inst_fam(fam, k, bvar, w, sig), lab, vD)
