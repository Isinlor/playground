#!/usr/bin/env python3
"""Renaming the bound variables of maps-to binders ( ` ( x e. A |-> B ) ` ) in a
class term: alpha ( p , T , ren ) proves ` |- T = T' ` , where ` T' ` is ` T `
with each binder variable x in ren renamed to ren [ x ] (fresh variables).
Each binder: the domain and the body renamed inside ( ` mpteq12i ` ), then the
binder itself ( ` cbvmptv ` ); a term that is not such a binder: its maximal
renamed binders replaced one by one ( ` !cong ` ).  The terms must have no
other binders on the path to a renamed one."""
from k13b import trep


def _match(t, i):
    d = 0
    for j in range(i, len(t)):
        if t[j] == "(":
            d += 1
        elif t[j] == ")":
            d -= 1
            if d == 0:
                return j
    raise ValueError("unbalanced")


def _is_mpt(t, i, ren):
    if not (t[i] == "(" and i + 2 < len(t) and t[i + 1] in ren and t[i + 2] == "e."):
        return False
    d = 0
    for j in range(i, _match(t, i) + 1):
        if t[j] == "(":
            d += 1
        elif t[j] == ")":
            d -= 1
        elif d == 1 and t[j] in ("|->", ","):
            return t[j] == "|->"
    return False


def _spans(t, ren):
    out, i = [], 0
    while i < len(t):
        if _is_mpt(t, i, ren):
            j = _match(t, i)
            out.append(" ".join(t[i:j + 1]))
            i = j + 1
        else:
            i += 1
    return out


def _mpt(p, s, ren):
    t = s.split()
    x = t[1]
    d, k = 0, None
    for i in range(len(t)):
        if t[i] == "(":
            d += 1
        elif t[i] == ")":
            d -= 1
        elif t[i] == "|->" and d == 1:
            k = i
            break
    A, B = " ".join(t[3:k]), " ".join(t[k + 1:-1])
    la, A2 = alpha(p, A, ren)
    lb, B2 = alpha(p, B, ren)
    y = ren[x]
    assert y not in B2.split() and y not in A2.split()
    M1 = "( %s e. %s |-> %s )" % (x, A2, B2)
    e1 = p.st("mpteq12i", [la, lb], "%s = %s" % (s, M1))
    B3 = trep(B2, x, y)
    M2 = "( %s e. %s |-> %s )" % (y, A2, B3)
    e2 = p.st("cbvmptv", [p.st("!cong", [], "( %s = %s -> %s = %s )" % (x, y, B2, B3))], "%s = %s" % (M1, M2))
    return p.st("eqtri", [e1, e2], "%s = %s" % (s, M2)), M2


def alpha(p, s, ren):
    t = s.split()
    if _is_mpt(t, 0, ren) and _match(t, 0) == len(t) - 1:
        return _mpt(p, s, ren)
    sp = []
    for x in _spans(t, ren):
        if x not in sp:
            sp.append(x)
    if not sp:
        return p.st("eqid", [], "%s = %s" % (s, s)), s
    cur, lab = s, p.st("eqid", [], "%s = %s" % (s, s))
    for x in sp:
        lx, x2 = _mpt(p, x, ren)
        nxt = cur.replace(x, x2)
        st = p.st("ax-mp", [lx, p.st("!cong", [], "( %s = %s -> %s = %s )" % (x, x2, cur, nxt))], "%s = %s" % (cur, nxt))
        lab = p.st("eqtri", [lab, st], "%s = %s" % (s, nxt))
        cur = nxt
    return lab, cur
