#!/usr/bin/env python3
"""Stage E, closedness and scope (part c): every judgment derivable in an
environment with closed, scoped entries is closed below the length of its
context and mentions only declared constants, when its context is well formed
(Lean4Lean's IsDefEq.closedN', with the analogous statement for constants).
Writes k11c.msrc."""
import genkd as G
from genkd import RULES, conj, leaves, build, closure_conj, sorts_of, split_j, comp_ex, LK, DQ
from kh import P, L, LV, OMM
from kind import Ctx, tstr, T, CL, NMk, LIFT, INST, INSL, node, lift_to

EV = "( ~P ( _om X. ( _om X. KEx ) ) X. ~P ( _om X. ( KEx X. ( KEx X. KEx ) ) ) )"
M = "dom ( 1st ` E )"
LWM = "( LW ^m _om )"
ZE = "<. (/) , (/) >."

CLE1 = "A. d e. _om A. e e. _om A. f e. KEx ( <. d , <. e , f >. >. e. ( 1st ` E ) -> ( ( KCl ` f ) ` (/) ) = 1o )"
CLE2 = ("A. e e. _om A. f e. KEx A. s e. KEx A. v e. KEx ( <. e , <. f , <. s , v >. >. >. e. ( 2nd ` E ) -> "
        "( ( ( KCl ` f ) ` (/) ) = 1o /\\ ( ( KCl ` s ) ` (/) ) = 1o /\\ ( ( KCl ` v ) ` (/) ) = 1o ) )")
HYP_t = (("E e. %s" % EV, "E e. KScp"), (CLE1, CLE2))
HYP = tstr(HYP_t)


def NM(E, x):
    return "E. h e. ~P _om ( h C_ dom ( 1st ` %s ) /\\ ( ( KNm ` %s ) ` h ) = 1o )" % (E, x)


def CG(g, n):
    return "( ( KCg ` %s ) ` <. %s , %s >. ) = 1o" % (g, n, M)


def OK(x, n):
    return "( %s /\\ %s )" % (CL(x, n), NMk(x, M))


def VLK(g, i, a, n="n"):
    return "A. %s e. _om ( %s -> ( %s e. %s /\\ %s ) )" % (n, CG(g, n), i, n, OK(a, n))


def VDQ(g, x, y, a, n="n"):
    return "A. %s e. _om ( %s -> ( %s /\\ %s /\\ %s ) )" % (n, CG(g, n), OK(x, n), OK(y, n), OK(a, n))


def RES(j, n):
    tag, c = split_j(j)
    if tag == "(/)":
        return "( %s e. %s /\\ %s )" % (c[1], n, OK(c[2], n))
    return "( %s /\\ %s /\\ %s )" % (OK(c[1], n), OK(c[2], n), OK(c[3], n))


def VJ(j, n="n"):
    tag, c = split_j(j)
    return VLK(*c, n=n) if tag == "(/)" else VDQ(*c, n=n)


def conj_t(xs):
    if len(xs) == 1:
        return xs[0]
    if len(xs) <= 3:
        return tuple(xs)
    return (conj_t(xs[:3]), conj_t(xs[3:]))


def vex(p, v):
    return p.st("vex", [], "%s e. _V" % v)


def sethood(p, t):
    """|- t e. _V for a term built from setvars, pairs and function values"""
    tk = t.split()
    if len(tk) == 1:
        if t == "(/)":
            return p.st("0ex", [], "(/) e. _V")
        if t in ("1o", "2o", "3o", "4o", "5o"):
            return p.st({"1o": "1oex", "2o": "2oex", "3o": "3oex", "4o": "4oex", "5o": "5oex"}[t], [], "%s e. _V" % t)
        return vex(p, t)
    if tk[0] == "<.":
        return p.st("opex", [], "%s e. _V" % t)
    if tk[0] == "(" and tk[-1] == ")" and "`" in tk:
        return p.st("fvex", [], "%s e. _V" % t)
    raise ValueError(t)


# ------------------------------------------------------------------ helpers
p = P("kevdm", "The constants declared by an environment are natural numbers.")
p.st("xp1st", [], "( E e. %s -> ( 1st ` E ) e. ~P ( _om X. ( _om X. KEx ) ) )" % EV, "1")
p.st("elpwi", [], "( ( 1st ` E ) e. ~P ( _om X. ( _om X. KEx ) ) -> ( 1st ` E ) C_ ( _om X. ( _om X. KEx ) ) )", "2")
p.st("syl", ["1", "2"], "( E e. %s -> ( 1st ` E ) C_ ( _om X. ( _om X. KEx ) ) )" % EV, "3")
p.st("dmss", [], "( ( 1st ` E ) C_ ( _om X. ( _om X. KEx ) ) -> dom ( 1st ` E ) C_ dom ( _om X. ( _om X. KEx ) ) )", "4")
p.st("syl", ["3", "4"], "( E e. %s -> dom ( 1st ` E ) C_ dom ( _om X. ( _om X. KEx ) ) )" % EV, "5")
p.st("dmxpss", [], "dom ( _om X. ( _om X. KEx ) ) C_ _om", "6")
p.st("sstrdi", ["5", "6"], "( E e. %s -> dom ( 1st ` E ) C_ _om )" % EV, "7")
p.st("fvex", [], "( 1st ` E ) e. _V", "8")
p.st("dmex", ["8"], "dom ( 1st ` E ) e. _V", "9")
p.st("elpw", ["9"], "( dom ( 1st ` E ) e. ~P _om <-> dom ( 1st ` E ) C_ _om )", "10")
p.st("sylibr", ["7", "10"], "( E e. %s -> dom ( 1st ` E ) e. ~P _om )" % EV, "11")
p.done()

p = P("knmdom", "An expression whose constants lie in a set of declared names has its constants among all declared names.")
H = "( ( dom ( 1st ` E ) e. ~P _om /\\ Y e. KEx ) /\\ %s )" % NM("E", "Y")
c = Ctx(p, ((("dom ( 1st ` E ) e. ~P _om", "Y e. KEx"), "h e. ~P _om"), ("h C_ dom ( 1st ` E )", "( ( KNm ` Y ) ` h ) = 1o")))
a = p.st("knmss", [], "( ( ( ( h e. ~P _om /\\ dom ( 1st ` E ) e. ~P _om ) /\\ h C_ dom ( 1st ` E ) ) /\\ Y e. KEx ) -> ( ( ( KNm ` Y ) ` h ) = 1o -> ( ( KNm ` Y ) ` dom ( 1st ` E ) ) = 1o ) )")
b = c.st("jca", [c.get("h e. ~P _om"), c.get("dom ( 1st ` E ) e. ~P _om")], "( h e. ~P _om /\\ dom ( 1st ` E ) e. ~P _om )")
b2 = c.st("jca", [b, c.get("h C_ dom ( 1st ` E )")], "( ( h e. ~P _om /\\ dom ( 1st ` E ) e. ~P _om ) /\\ h C_ dom ( 1st ` E ) )")
b3 = c.st("jca", [b2, c.get("Y e. KEx")], "( ( ( h e. ~P _om /\\ dom ( 1st ` E ) e. ~P _om ) /\\ h C_ dom ( 1st ` E ) ) /\\ Y e. KEx )")
d = c.st("syl", [b3, a], "( ( ( KNm ` Y ) ` h ) = 1o -> ( ( KNm ` Y ) ` dom ( 1st ` E ) ) = 1o )")
e = c.st("mpd", [c.get("( ( KNm ` Y ) ` h ) = 1o"), d], "( ( KNm ` Y ) ` dom ( 1st ` E ) ) = 1o")
H0 = "( ( dom ( 1st ` E ) e. ~P _om /\\ Y e. KEx ) /\\ h e. ~P _om )"
f = p.st("ex", [e], "( %s -> ( ( h C_ dom ( 1st ` E ) /\\ ( ( KNm ` Y ) ` h ) = 1o ) -> ( ( KNm ` Y ) ` dom ( 1st ` E ) ) = 1o ) )" % H0)
g = p.st("rexlimdva", [f], "( ( dom ( 1st ` E ) e. ~P _om /\\ Y e. KEx ) -> ( %s -> ( ( KNm ` Y ) ` dom ( 1st ` E ) ) = 1o ) )" % NM("E", "Y"))
p.st("imp", [g], "( %s -> ( ( KNm ` Y ) ` dom ( 1st ` E ) ) = 1o )" % H)
p.done()

p = P("knmdomr", "An expression whose constants are declared is scoped.")
a = p.st("ssid", [], "dom ( 1st ` E ) C_ dom ( 1st ` E )")
b = p.st("biantrur", [a], "( ( ( KNm ` Y ) ` dom ( 1st ` E ) ) = 1o <-> ( dom ( 1st ` E ) C_ dom ( 1st ` E ) /\\ ( ( KNm ` Y ) ` dom ( 1st ` E ) ) = 1o ) )")
cg = p.st("!cong", [], "( h = dom ( 1st ` E ) -> ( ( h C_ dom ( 1st ` E ) /\\ ( ( KNm ` Y ) ` h ) = 1o ) <-> ( dom ( 1st ` E ) C_ dom ( 1st ` E ) /\\ ( ( KNm ` Y ) ` dom ( 1st ` E ) ) = 1o ) ) )")
r = p.st("rspcev", [cg], "( ( dom ( 1st ` E ) e. ~P _om /\\ ( dom ( 1st ` E ) C_ dom ( 1st ` E ) /\\ ( ( KNm ` Y ) ` dom ( 1st ` E ) ) = 1o ) ) -> %s )" % NM("E", "Y"))
p.st("sylan2b", [b, r], "( ( dom ( 1st ` E ) e. ~P _om /\\ ( ( KNm ` Y ) ` dom ( 1st ` E ) ) = 1o ) -> %s )" % NM("E", "Y"))
p.done()


def subst(s, v, t):
    return " ".join(t if x == v else x for x in s.split())


def strip_q(f):
    """'A. x e. X body' -> (x, X, body) with X a single token or parenthesized"""
    tk = f.split()
    assert tk[0] == "A." and tk[2] == "e.", f[:40]
    x = tk[1]
    if tk[3] == "(":
        depth = 0
        for i in range(3, len(tk)):
            if tk[i] == "(":
                depth += 1
            elif tk[i] == ")":
                depth -= 1
                if depth == 0:
                    break
        X = " ".join(tk[3:i + 1])
        rest = " ".join(tk[i + 1:])
    else:
        X = tk[3]
        rest = " ".join(tk[4:])
    return x, X, rest


def rsp_inst(p, c, lab, f, vals):
    """lab: ( H -> f ), f = A. x1 e. X1 ... body ; vals: list of (term, memlab) => ( H -> body[vals] )"""
    cur, curf = lab, f
    for (t, mlab) in vals:
        x, X, rest = strip_q(curf)
        nxt = subst(rest, x, t)
        if t == x:
            r = p.st("rsp", [], "( %s -> ( %s e. %s -> %s ) )" % (curf, x, X, nxt))
            cur = c.st("sylc", [cur, mlab, r], nxt)
        else:
            cg = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, t, rest, nxt))
            r = p.st("rspcv", [cg], "( %s e. %s -> ( %s -> %s ) )" % (t, X, curf, nxt))
            cur = c.st("sylc", [mlab, cur, r], nxt)
        curf = nxt
    return cur, curf


INV1 = "A. p e. _om A. q e. _om A. r e. KEx ( <. p , <. q , r >. >. e. ( 1st ` E ) -> %s )" % NM("E", "r")
INV2 = "A. q e. _om A. a e. KEx A. b e. KEx A. r e. KEx ( <. q , <. a , <. b , r >. >. >. e. ( 2nd ` E ) -> ( %s /\\ %s /\\ %s ) )" % (NM("E", "a"), NM("E", "b"), NM("E", "r"))

p = P("kscpnm1", "The type of a constant of a scoped environment mentions only declared constants.")
c = Ctx(p, (("E e. %s" % EV, "E e. KScp"), ("C e. _om", "K e. _om", "Y e. KEx"), "<. C , <. K , Y >. >. e. ( 1st ` E )"))
i = c.st("syl", [c.get("E e. KScp"), p.st("kscpi", [], "( E e. KScp -> ( %s /\\ %s ) )" % (INV1, INV2))], "( %s /\\ %s )" % (INV1, INV2))
i1 = c.st("simpld", [i], INV1)
r, rf = rsp_inst(p, c, i1, INV1, [("C", c.get("C e. _om")), ("K", c.get("K e. _om")), ("Y", c.get("Y e. KEx"))])
nm = c.st("mpd", [c.get("<. C , <. K , Y >. >. e. ( 1st ` E )"), r], NM("E", "Y"))
dm = c.st("syl", [c.get("E e. %s" % EV), p.st("kevdm", [], "( E e. %s -> dom ( 1st ` E ) e. ~P _om )" % EV)], "dom ( 1st ` E ) e. ~P _om")
k = p.st("knmdom", [], "( ( ( dom ( 1st ` E ) e. ~P _om /\\ Y e. KEx ) /\\ %s ) -> %s )" % (NM("E", "Y"), NMk("Y", M)))
j = c.st("jca", [dm, c.get("Y e. KEx")], "( dom ( 1st ` E ) e. ~P _om /\\ Y e. KEx )")
c.st("syl2anc", [j, nm, k], NMk("Y", M))
p.done()

p = P("kscpnm2", "The sides and type of a definitional equality of a scoped environment mention only declared constants.")
c = Ctx(p, (("E e. %s" % EV, "E e. KScp"), ("K e. _om", ("A e. KEx", "B e. KEx", "Y e. KEx")), "<. K , <. A , <. B , Y >. >. >. e. ( 2nd ` E )"))
i = c.st("syl", [c.get("E e. KScp"), p.st("kscpi", [], "( E e. KScp -> ( %s /\\ %s ) )" % (INV1, INV2))], "( %s /\\ %s )" % (INV1, INV2))
i2 = c.st("simprd", [i], INV2)
r, rf = rsp_inst(p, c, i2, INV2, [("K", c.get("K e. _om")), ("A", c.get("A e. KEx")), ("B", c.get("B e. KEx")), ("Y", c.get("Y e. KEx"))])
nm = c.st("mpd", [c.get("<. K , <. A , <. B , Y >. >. >. e. ( 2nd ` E )"), r], "( %s /\\ %s /\\ %s )" % (NM("E", "A"), NM("E", "B"), NM("E", "Y")))
dm = c.st("syl", [c.get("E e. %s" % EV), p.st("kevdm", [], "( E e. %s -> dom ( 1st ` E ) e. ~P _om )" % EV)], "dom ( 1st ` E ) e. ~P _om")
outs = []
for X, rule in (("A", "simp1d"), ("B", "simp2d"), ("Y", "simp3d")):
    nx = c.st(rule, [nm], NM("E", X))
    k = p.st("knmdom", [], "( ( ( dom ( 1st ` E ) e. ~P _om /\\ %s e. KEx ) /\\ %s ) -> %s )" % (X, NM("E", X), NMk(X, M)))
    j = c.st("jca", [dm, c.get("%s e. KEx" % X)], "( dom ( 1st ` E ) e. ~P _om /\\ %s e. KEx )" % X)
    outs.append(c.st("syl2anc", [j, nx, k], NMk(X, M)))
c.st("3jca", outs, "( %s /\\ %s /\\ %s )" % (NMk("A", M), NMk("B", M), NMk("Y", M)))
p.done()

if __name__ == "__main__":
    open("k11c.msrc", "w").write("\n".join(L) + "\n")
