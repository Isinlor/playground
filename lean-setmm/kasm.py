"""Assembling instances of lemmas whose hypotheses are nested conjunctions:
token substitution on tuple trees and building the conjunction from labels."""
from kind import tstr


def tsub(s, m):
    """simultaneous substitution of single tokens"""
    return " ".join(m.get(t, t) for t in s.split())


def tinst(t, m):
    if isinstance(t, str):
        return tsub(t, m)
    return tuple(tinst(x, m) for x in t)


def leaves(t):
    if isinstance(t, str):
        return [t]
    out = []
    for x in t:
        out += leaves(x)
    return out


def build(p, c, t, facts):
    """( c.H -> tstr(t) ) from facts (leaf string -> label) or the context's own nodes"""
    s = tstr(t)
    if s in facts:
        return facts[s]
    if s in c.paths:
        return c.get(s)
    if isinstance(t, str):
        raise KeyError("missing leaf: " + s[:400])
    labs = [build(p, c, x, facts) for x in t]
    return c.st("jca" if len(t) == 2 else "3jca", labs, s)


def missing(c, t, facts):
    return [x for x in leaves(t) if x not in facts and x not in c.paths]


def apply(p, c, lemma, H_t, concl, facts):
    """( c.H -> concl ) from lemma |- ( tstr(H_t) -> concl )"""
    h = build(p, c, H_t, facts)
    return c.st("syl", [h, p.st(lemma, [], "( %s -> %s )" % (tstr(H_t), concl))], concl)
