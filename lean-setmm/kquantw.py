#!/usr/bin/env python3
"""v2 copy of kquant (k97i, k97j's templates).  Helpers for the nested step's final assembly (k85g's loop made generic):
a lemma stated at a fixed level valuation ` s ` and possibly a fixed
constructor ` J ` is applied under a context that mentions neither.  Its
leaves are quantified over the level valuations ( ` s0 ` ) and over a domain
of constructors ( ` j1 ` ) where they mention them; the leaves whose values
bind a level variable ( ` V = TT ( M' , T' ) ` , kgt's ` G_R ` ) are written
with the bound variables renamed and given back by ` kalpha ` ."""
from kasm import tinst, tsub
from kfree import free
from k13b import D1
from k13c import rsp_at, ral_intro
from kalpha import alpha
from k41h import NF
from k97j import G_R
from k82c import TTp
from k97i import VRT

VTT = "V = %s" % TTp
TT1 = tsub(TTp, {"o": "w1", "s": "s1"})
VTT1 = "V = %s" % TT1
SR = "k0"
G_R1 = tsub(G_R, {"s": SR})
assert not set(["w1", "s1"]) & set(TTp.split()) and SR not in G_R.split()


def h_vtt(p, c3):
    """( c3.H -> V = TT ( M' , T' ) ) from VTT1 in c3"""
    al, AL = alpha(p, TT1, {"w1": "o", "s1": "s"})
    assert AL == TTp
    return c3.st("eqtrd", [c3.get(VTT1), c3.st("a1i", [al], "%s = %s" % (TT1, TTp))], VTT)


def h_gr(p, c3):
    """( c3.H -> G_R ) from G_R1 in c3"""
    TVR = [v for v in ("t'", "w'", "x0", "q0", "g1", "h1") if v not in set(c3.H.split()) | set(VRT("t").split())][0]

    def pt(ct):
        tN = ct.get("%s e. %s" % (TVR, NF))
        g1 = rsp_at(p, ct, "t", TVR, NF, lambda t: "( T' ` ( R ` %s ) ) = %s" % (t, tsub(VRT(t), {"s": SR})), ct.get(G_R1), tN)
        V1 = tsub(VRT(TVR), {"s": SR})
        al, AL = alpha(p, V1, {SR: "s"})
        assert AL == VRT(TVR)
        return ct.st("eqtrd", [g1, ct.st("a1i", [al], "%s = %s" % (V1, VRT(TVR)))], "( T' ` ( R ` %s ) ) = %s" % (TVR, VRT(TVR)))
    assert G_R == "A. t e. %s ( T' ` ( R ` t ) ) = %s" % (NF, VRT("t"))
    return ral_intro(p, c3, "t", TVR, NF, lambda t: "( T' ` ( R ` %s ) ) = %s" % (t, VRT(t)), pt)


SPECIAL = {VTT: ("fn", VTT1, h_vtt), G_R: ("fn", G_R1, h_gr)}


def quantify(lvs, ML, skip, special=SPECIAL, SV="s0", JV="j1", JDOM=None):
    """the context ( list ) and the recipe ( leaf -> ( kind , q [ , fn ] ) ) for the leaves lvs of a lemma at s and J:
    leaf l becomes l [ ML ] with s , J quantified as s0 e. D1 , j1 e. JDOM where they occur"""
    toks = set(" ".join(lvs).split())
    assert SV not in toks and JV not in toks
    spec, nct = {}, []
    for l in lvs:
        if l in skip:
            continue
        if l in special:
            spec[l] = special[l]
            q = special[l][1]
        else:
            l2 = tinst(l, ML)
            fs = "s" in l2.split() and free(l2, "s")
            fj = "J" in l2.split()
            assert not ("s" in l2.split() and not fs), l2[:200]
            assert JDOM is not None or not fj, l2[:200]
            q = tinst(l2, {"s": SV, "J": JV})
            if fj:
                q = "A. %s e. %s %s" % (JV, JDOM, q)
            if fs:
                q = "A. %s e. %s %s" % (SV, D1, q)
            spec[l] = (("s" if fs else "") + ("J" if fj else ""), q)
        if q not in nct:
            nct.append(q)
    for q in nct:
        assert "s" not in q.split() and "J" not in q.split(), q[:200]
    return nct, spec


def supply(p, c3, spec, ML, sD, jv=None, jD=None, SV="s0", JV="j1", JDOM=None):
    """the facts ( leaf [ ML , J := jv ] -> label in c3 ) of quantify's recipe, at the level valuation s ( sD : s e. D1 in c3 )
    and the constructor jv ( jD : jv e. JDOM in c3 )"""
    facts = {}
    MJ = dict(ML) if jv is None else dict(ML, J=jv)
    for l, ent in spec.items():
        kind, q = ent[0], ent[1]
        target = tinst(l, MJ)
        if kind == "fn":
            facts[target] = ent[2](p, c3)
            continue
        lab, body = c3.get(q), q
        if "s" in kind:
            pre = "A. %s e. %s " % (SV, D1)
            assert body.startswith(pre)
            inner = body[len(pre):]
            lab = rsp_at(p, c3, SV, "s", D1, lambda v, inner=inner: tinst(inner, {SV: v}), lab, sD)
            body = tinst(inner, {SV: "s"})
        if "J" in kind:
            pre = "A. %s e. %s " % (JV, JDOM)
            assert body.startswith(pre)
            inner = body[len(pre):]
            lab = rsp_at(p, c3, JV, jv, JDOM, lambda v, inner=inner: tinst(inner, {JV: v}), lab, jD)
            body = tinst(inner, {JV: jv})
        assert body == target, (body[:200], target[:200])
        facts[target] = lab
    return facts
