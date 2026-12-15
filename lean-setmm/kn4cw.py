#!/usr/bin/env python3
"""v2 copy of kn4c (k99g-k99i's hypotheses, with KTw's ` K ` , ` Q ` 's value and the witness map ` S" ` ).  Helpers for the nested step's assembly: the final context (the union of
the hypotheses of knmod's sources, in the final names ` Y" := dom ( 1st ` E ) ` ,
` Z := R0 ` ), recipes deriving its members from Step 4c's facts at the
auxiliary model ( k48a's ` PERJ ` , ` PERE ` , ` SEMSR ` ), and two proof tools:
` split_all ` (labels of every node of a conjunction) and ` inst_prove `
(a formula from another one that differs by the names of its bound
variables)."""
import functools
import re
from kind import Ctx, tstr
from kasm import tinst, tsub, leaves
from k13b import D1, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k44m import conj_split
from k41h import NF, Mm, Os
from k97h import SGN
from k97i import ORC
import k48a
import k48b
import k51b
import k99g
import k99h
import k99i
import k86c

DE = "dom ( 1st ` E )"
FMAP = {'Y"': DE, "Z": R0}


def _union():
    out = []
    for H in (k86c.KNMOD_H[0], k86c.KNMOD_H[1][:2], k99g.KIOTA_H, k99h.KNRENT_H, k99i.KNCENT_H, k99i.KNFENT_H, k99i.KAGYN_H):
        for l in leaves(H):
            if l not in out:
                out.append(l)
    return out


UNION = _union()
UF = [tsub(l, FMAP) for l in UNION]
SG0 = tsub(SGN, {"s": "s0"})
KMADM_L = leaves(k51b.KMADM_H)
KMXR_L = leaves(k48b.KMINDXR_H)
L0 = list(k48a.L0)
FAMS = {"LJ": k48a.LJ, "LE": k48a.LE, "LSJ": k48a.LSJ, "LSE": k48a.LSE}
BIND = {"A.", "E.", "E!", "E*", "iota_", "LamL", "PiL", "U_", "|^|_", "X_"}


# memoized for build speed: a pure function of its argument (keep it so)
@functools.lru_cache(maxsize=None)
def canon(s):
    t = s.split()
    names = {}
    for i, tk in enumerate(t):
        if tk in BIND and i + 1 < len(t) and t[i + 1] not in names:
            names[t[i + 1]] = "_b%d" % (len(names) + 1)
        if tk in ("(", "{", ",") and i + 2 < len(t) and t[i + 2] == "e." and re.fullmatch(r"[a-z][a-z0-9']*", t[i + 1]) and t[i + 1] not in names:
            names[t[i + 1]] = "_b%d" % (len(names) + 1)
    return " ".join(names.get(x, x) for x in t)


PREFIX = {"dom", "ran", "suc", "U.", "~P", "|^|"}


def dom_end(t, i):
    """index of the last token of the class term starting at t[i]"""
    if t[i] in PREFIX:
        return dom_end(t, i + 1)
    if t[i] not in ("(", "<.", "{"):
        return i
    d = 0
    for j in range(i, len(t)):
        if t[j] in ("(", "<.", "{"):
            d += 1
        elif t[j] in (")", ">.", "}"):
            d -= 1
            if d == 0:
                return j
    raise ValueError("unbalanced")


def split_q(s):
    """'A. x e. D B' -> ( x , D , B ) or None"""
    t = s.split()
    if len(t) < 5 or t[0] != "A." or t[2] != "e.":
        return None
    j = dom_end(t, 3)
    return t[1], " ".join(t[3:j + 1]), " ".join(t[j + 1:])


def split_bin(s, op):
    """'( A op B )' -> ( A , B ) at depth one, or None"""
    t = s.split()
    if not t or t[0] != "(" or t[-1] != ")":
        return None
    d = 0
    for j in range(1, len(t) - 1):
        if t[j] in ("(", "<.", "{"):
            d += 1
        elif t[j] in (")", ">.", "}"):
            d -= 1
        elif d == 0 and t[j] == op:
            return " ".join(t[1:j]), " ".join(t[j + 1:-1])
    return None


def conj_parts(s):
    t = s.split()
    if t and t[0] == "(" and t[-1] == ")":
        ps = conj_split(s)
        if len(ps) > 1:
            return ps
    return [s]


def peel(l):
    pre, b = [], l
    for _ in range(2):
        q = split_q(b)
        if not q:
            break
        v, d, rest = q
        if d == D1 and not pre:
            pre.append((v, d))
            b = rest
        elif d in (Mm, ORC, NF) and not [1 for x in pre if x[1] != D1]:
            pre.append((v, d))
            b = rest
        else:
            break
    return pre, b


def unguard(b, jv):
    for g in ("-. %s e. N" % Os(jv), "%s e. N" % Os(jv)):
        sb = split_bin(b, "->")
        if sb and sb[0] == g:
            return sb[1], g
    return b, None


# memoized for build speed: a pure function of its arguments and the constants FAMS, DE
@functools.lru_cache(maxsize=None)
def inst_fam(fam, k, var, val, sig):
    m = {var: val}
    if sig:
        m["S"] = sig
    return tsub(tsub(FAMS[fam][k], m), {"Y": DE})


def recipe(l):
    if l in KMADM_L or l in KMXR_L or l in L0:
        return ("CTX",)
    for x in KMADM_L + KMXR_L:
        if canon(x) == canon(l):
            return ("ALPHA", x)
    pre, b = peel(l)
    sv = [v for v, d in pre if d == D1]
    jv = [(v, d) for v, d in pre if d in (Mm, ORC)]
    ev = [v for v, d in pre if d == NF]
    sigmas = [None] if not sv else [("SGN", tsub(SG0, {"s0": sv[0]})), ("id", sv[0])]
    for sg in sigmas:
        bb, g = (unguard(b, jv[0][0]) if jv else (b, None))
        Sv = sg[1] if sg else None
        for fam, var, how in (("LSJ", "J", "J"), ("LJ", "J", "J"), ("LSE", "E", "E"), ("LE", "E", "E"), ("LSE", "E", "O"), ("LE", "E", "O")):
            if ("S" in fam) != bool(Sv):
                continue
            if how == "J":
                if not jv:
                    continue
                val = jv[0][0]
            elif how == "O":
                if not jv:
                    continue
                val = Os(jv[0][0])
            else:
                if not ev:
                    continue
                val = ev[0]
            for k in range(len(FAMS[fam])):
                if inst_fam(fam, k, var, val, Sv) == bb:
                    return ("ALL", fam, k, how, sg[0] if sg else None, g)
        if jv and jv[0][1] == Mm and Sv:
            mv = jv[0][0]
            for k, X in enumerate(FAMS["LSJ"]):
                if not X.startswith("A. m e. ( ( KXt ` "):
                    continue
                X2 = inst_fam("LSJ", k, "J", "jx", Sv)
                q = split_q(X2)
                comps = conj_parts(tsub(q[2], {"m": R0}))
                bx = tsub(bb, {mv: "jx"})
                if bx in comps:
                    return ("PJL", k, sg[0], comps.index(bx), False)
                cc = [canon(x) for x in comps]
                if canon(bx) in cc:
                    return ("PJL", k, sg[0], cc.index(canon(bx)), True)
    return None


def split_all(p, c, lab, s, out):
    """labels ( c.H -> node ) for every node of the conjunction s"""
    out[s] = lab
    ps = conj_parts(s)
    if len(ps) == 1:
        return out
    rules = ("simpld", "simprd") if len(ps) == 2 else ("simp1d", "simp2d", "simp3d")
    for r, q in zip(rules, ps):
        split_all(p, c, c.st(r, [lab], q), q, out)
    return out


def inst_prove(p, c, lab, src, tgt, avoid):
    """( c.H -> tgt ) from ( c.H -> src ) when tgt is src with bound variables renamed"""
    if src == tgt:
        return lab
    qs, qt = split_q(src), split_q(tgt)
    if qs and qt:
        xs, Ds, Bs = qs
        xt, Dt, Bt = qt
        assert Ds == Dt, (Ds[:80], Dt[:80])
        used = set(c.H.split()) | set(src.split()) | set(tgt.split()) | set(avoid)
        fv = [v for v in ("k1", "v1", "p1", "q1", "y1", "z1", "x1", "g1", "h1", "m0", "l1") if v not in used][0]

        def pr(c2):
            s2 = rsp_at(p, c2, xs, fv, Ds, lambda v: tsub(Bs, {xs: v}), up(p, lab, src, [c.H, c2.H]), c2.get("%s e. %s" % (fv, Dt)))
            return inst_prove(p, c2, s2, tsub(Bs, {xs: fv}), tsub(Bt, {xt: fv}), avoid)
        return ral_intro(p, c, xt, fv, Dt, lambda v: tsub(Bt, {xt: v}), pr)
    bs, bt = split_bin(src, "->"), split_bin(tgt, "->")
    if bs and bt:
        assert bs[0] == bt[0], (bs[0][:80], bt[0][:80])
        c2 = Ctx(p, (c.t, bt[0]))
        b2 = c2.st("mpd", [c2.get(bt[0]), up(p, lab, src, [c.H, c2.H])], bs[1])
        r = inst_prove(p, c2, b2, bs[1], bt[1], avoid)
        return p.st("ex", [r], "( %s -> %s )" % (c.H, tgt))
    ps, pt = conj_parts(src), conj_parts(tgt)
    assert len(ps) == len(pt) > 1, (src[:80], tgt[:80])
    rules = ("simpld", "simprd") if len(ps) == 2 else ("simp1d", "simp2d", "simp3d")
    labs = [inst_prove(p, c, c.st(r, [lab], a), a, b, avoid) for r, a, b in zip(rules, ps, pt)]
    return c.st("jca" if len(ps) == 2 else "3jca", labs, tgt)
