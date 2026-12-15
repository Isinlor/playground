#!/usr/bin/env python3
"""Stage E, closedness and scope (part e): the prelude's entries are closed,
closedness of entries is preserved by definitions and opaque declarations,
and the environments KEnvB, defined like KEnvA but with Lean4Lean's side
conditions only (fresh name, value of the type in the empty context), are
among the KEnvA; hence consistent.  Writes k11e.msrc."""
import kh
import k9spec as K9
import k7spec as K7
from k6b import EDEFf, EOPQf, DOKf, ev_ex, PG, FJ, EV1, EV2
import k11c as KC
from kpre import NUM, enc, nn_lab
from kind import Ctx, tstr, T, CL
del kh.L[:]
L = kh.L
P = kh.P

EV = KC.EV
ZE = "<. (/) , (/) >."
SPEC, DQS = K9.SPEC, K9.DQS
A, B, EC, ED, PRL = K9.A, K9.B, K9.EC, K9.ED, K9.PRL
SUBP, CLA, FAMA = K9.SUBP, K9.CLA, K9.FAMA


def CLE1f(E):
    return KC.CLE1.replace("( 1st ` E )", "( 1st ` %s )" % E)


def CLE2f(E):
    return KC.CLE2.replace("( 2nd ` E )", "( 2nd ` %s )" % E)


def CLEf(E):
    return "( %s /\\ %s )" % (CLE1f(E), CLE2f(E))


def numex(p, k):
    if k == 0:
        return p.st("0ex", [], "(/) e. _V")
    return p.st("elexi", [nn_lab(p, k)], "%s e. _V" % NUM(k))


class ClEval:
    """closed proofs of ( ( KCl ` enc(e) ) ` NUM(d) ) = 1o"""

    def __init__(self, p):
        self.p = p
        self.memo = {}
        self.ltmemo = {}

    def sethood(self, s):
        p = self.p
        tk = s.split()
        if tk[0] == "<.":
            return p.st("opex", [], "%s e. _V" % s)
        if tk[0] == "(" and tk[1] == "i" and tk[2] == "e.":
            return p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % s)
        # numeral
        k = NUM_INV[s]
        return numex(p, k)

    def cl(self, e, d):
        key = (enc(e), d)
        if key in self.memo:
            return self.memo[key]
        p = self.p
        x = enc(e)
        D = NUM(d)
        nn = nn_lab(p, d)
        t = e[0]
        if t == "b":
            i = e[1]
            v = "if ( %s e. %s , 1o , (/) )" % (NUM(i), D)
            eq = p.st("kclbv", [self.sethood(NUM(i))], "( %s e. _om -> ( ( KCl ` %s ) ` %s ) = %s )" % (D, x, D, v))
            eq2 = p.st("ax-mp", [nn, eq], "( ( KCl ` %s ) ` %s ) = %s" % (x, D, v))
            lt = K7.lt_lab(p, i, d, self.ltmemo)
            b = p.st("kuif1o2", [], "( %s = 1o <-> %s e. %s )" % (v, NUM(i), D))
            c = p.st("mpbir", [lt, b], "%s = 1o" % v)
            r = p.st("eqtri", [eq2, c], CL(x, D))
        elif t in ("S", "c"):
            parts = x.split(None, 3)[3][:-3].strip()  # after '<. tag ,'
            if t == "S":
                eq = p.st("kclsv", [self.sethood(parts)], "( %s e. _om -> %s )" % (D, CL(x, D)))
            else:
                a_, b_ = KCD.pair(parts)
                eq = p.st("kclcv", [self.sethood(a_), self.sethood(b_)], "( %s e. _om -> %s )" % (D, CL(x, D)))
            r = p.st("ax-mp", [nn, eq], CL(x, D))
        else:
            f, g = e[1], e[2]
            xa, xb = enc(f), enc(g)
            la = self.cl(f, d)
            if t == "a":
                lb = self.cl(g, d)
                D2 = D
                rule = "kclav"
            else:
                lb0 = self.cl(g, d + 1)
                D2 = "suc %s" % D
                rule = "kcllv" if t == "l" else "kclfv"
                if d + 1 <= 9:
                    df = p.st("df-%so" % (d + 1), [], "%s = suc %s" % (NUM(d + 1), D))
                    fv = p.st("fveq2i", [df], "( ( KCl ` %s ) ` %s ) = ( ( KCl ` %s ) ` suc %s )" % (xb, NUM(d + 1), xb, D))
                    lb = p.st("eqtr3i", [fv, lb0], CL(xb, D2))
                else:
                    lb = lb0
            cn = "( %s /\\ %s )" % (CL(xa, D), CL(xb, D2))
            v = "if ( %s , 1o , (/) )" % cn
            eq = p.st(rule, [self.sethood(xa), self.sethood(xb)], "( %s e. _om -> ( ( KCl ` %s ) ` %s ) = %s )" % (D, x, D, v))
            eq2 = p.st("ax-mp", [nn, eq], "( ( KCl ` %s ) ` %s ) = %s" % (x, D, v))
            j = p.st("pm3.2i", [la, lb], cn)
            b = p.st("kuif1o2", [], "( %s = 1o <-> %s )" % (v, cn))
            c = p.st("mpbir", [j, b], "%s = 1o" % v)
            r = p.st("eqtri", [eq2, c], CL(x, D))
        self.memo[key] = r
        return r


NUM_INV = {NUM(k): k for k in range(30)}
import k11d as KCD  # noqa: E402  (pair helper; its generated lines are discarded below)
del kh.L[:]


# ------------------------------------------------------------------ the prelude is closed
def gen_prelude():
    X1 = "<. d , <. e , f >. >."
    p = P("kpcl1", "The types of the prelude constants are closed.")
    ev = ClEval(p)
    sc = {}
    imp = p.st("pm2.21i", [p.st("noel", [], "-. %s e. (/)" % X1)], "( %s e. (/) -> %s )" % (X1, CL("f", "(/)")))
    for k in range(16):
        ty = enc(SPEC[k]["ty"])
        n = NUM(SPEC[k]["nlev"])
        clt = ev.cl(SPEC[k]["ty"], 0)
        o1 = p.st("opth", [p.st("vex", [], "d e. _V"), p.st("opex", [], "<. e , f >. e. _V")],
                  "( %s = %s <-> ( d = %s /\\ <. e , f >. = <. %s , %s >. ) )" % (X1, EC[k], NUM(k), n, ty))
        o2 = p.st("opth", [p.st("vex", [], "e e. _V"), p.st("vex", [], "f e. _V")],
                  "( <. e , f >. = <. %s , %s >. <-> ( e = %s /\\ f = %s ) )" % (n, ty, n, ty))
        a = p.st("simprbi", [o1], "( %s = %s -> <. e , f >. = <. %s , %s >. )" % (X1, EC[k], n, ty))
        b = p.st("simprbi", [o2], "( <. e , f >. = <. %s , %s >. -> f = %s )" % (n, ty, ty))
        c = p.st("syl", [a, b], "( %s = %s -> f = %s )" % (X1, EC[k], ty))
        cg = p.st("!cong", [], "( f = %s -> ( %s <-> %s ) )" % (ty, CL("f", "(/)"), CL(ty, "(/)")))
        d = p.st("mpbiri", [clt, cg], "( f = %s -> %s )" % (ty, CL("f", "(/)")))
        e = p.st("syl", [c, d], "( %s = %s -> %s )" % (X1, EC[k], CL("f", "(/)")))
        s = p.st("elsn", [p.st("opex", [], "%s e. _V" % X1)], "( %s e. { %s } <-> %s = %s )" % (X1, EC[k], X1, EC[k]))
        f = p.st("sylbi", [s, e], "( %s e. { %s } -> %s )" % (X1, EC[k], CL("f", "(/)")))
        g = p.st("jaoi", [imp, f], "( ( %s e. %s \\/ %s e. { %s } ) -> %s )" % (X1, A[k], X1, EC[k], CL("f", "(/)")))
        u = p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. { %s } ) )" % (X1, A[k + 1], X1, A[k], X1, EC[k]))
        imp = p.st("sylbi", [u, g], "( %s e. %s -> %s )" % (X1, A[k + 1], CL("f", "(/)")))
    df = p.st("df-kprl", [], "KPrl = %s" % PRL)
    f1 = p.st("fveq2i", [df], "( 1st ` KPrl ) = ( 1st ` %s )" % PRL)
    f2 = p.st("op1st", [K9.set_lab(p, A[16], sc), K9.set_lab(p, B[4], sc)], "( 1st ` %s ) = %s" % (PRL, A[16]))
    f3 = p.st("eqtri", [f1, f2], "( 1st ` KPrl ) = %s" % A[16])
    f4 = p.st("eleq2i", [f3], "( %s e. ( 1st ` KPrl ) <-> %s e. %s )" % (X1, X1, A[16]))
    body = "( %s e. ( 1st ` KPrl ) -> %s )" % (X1, CL("f", "(/)"))
    f5 = p.st("sylbi", [f4, imp], body)
    f6 = p.st("a1i", [f5], "( ( d e. _om /\\ e e. _om /\\ f e. KEx ) -> %s )" % body)
    p.st("rgen3", [f6], CLE1f("KPrl"))
    p.done()

    X2 = "<. e , <. f , <. s , v >. >. >."
    CC = "( %s /\\ %s /\\ %s )" % (CL("f", "(/)"), CL("s", "(/)"), CL("v", "(/)"))
    p = P("kpcl2", "The definitional equalities of the prelude are closed.")
    ev = ClEval(p)
    sc = {}
    imp = p.st("pm2.21i", [p.st("noel", [], "-. %s e. (/)" % X2)], "( %s e. (/) -> %s )" % (X2, CC))
    for j in range(4):
        n = NUM(DQS[j]["nlev"])
        Lx, Rx, Yx = enc(DQS[j]["L"]), enc(DQS[j]["R"]), enc(DQS[j]["Y"])
        cls = [ev.cl(DQS[j][k], 0) for k in ("L", "R", "Y")]
        o1 = p.st("opth", [p.st("vex", [], "e e. _V"), p.st("opex", [], "<. f , <. s , v >. >. e. _V")],
                  "( %s = %s <-> ( e = %s /\\ <. f , <. s , v >. >. = <. %s , <. %s , %s >. >. ) )" % (X2, ED[j], n, Lx, Rx, Yx))
        o2 = p.st("opth", [p.st("vex", [], "f e. _V"), p.st("opex", [], "<. s , v >. e. _V")],
                  "( <. f , <. s , v >. >. = <. %s , <. %s , %s >. >. <-> ( f = %s /\\ <. s , v >. = <. %s , %s >. ) )" % (Lx, Rx, Yx, Lx, Rx, Yx))
        o3 = p.st("opth", [p.st("vex", [], "s e. _V"), p.st("vex", [], "v e. _V")],
                  "( <. s , v >. = <. %s , %s >. <-> ( s = %s /\\ v = %s ) )" % (Rx, Yx, Rx, Yx))
        a = p.st("simprbi", [o1], "( %s = %s -> <. f , <. s , v >. >. = <. %s , <. %s , %s >. >. )" % (X2, ED[j], Lx, Rx, Yx))
        b = p.st("sylib", [a, o2], "( %s = %s -> ( f = %s /\\ <. s , v >. = <. %s , %s >. ) )" % (X2, ED[j], Lx, Rx, Yx))
        bf = p.st("simpld", [b], "( %s = %s -> f = %s )" % (X2, ED[j], Lx))
        bsv = p.st("simprd", [b], "( %s = %s -> <. s , v >. = <. %s , %s >. )" % (X2, ED[j], Rx, Yx))
        c = p.st("sylib", [bsv, o3], "( %s = %s -> ( s = %s /\\ v = %s ) )" % (X2, ED[j], Rx, Yx))
        cs = p.st("simpld", [c], "( %s = %s -> s = %s )" % (X2, ED[j], Rx))
        cv = p.st("simprd", [c], "( %s = %s -> v = %s )" % (X2, ED[j], Yx))
        parts = []
        for var, eqlab, tm, cl0 in (("f", bf, Lx, cls[0]), ("s", cs, Rx, cls[1]), ("v", cv, Yx, cls[2])):
            cg = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (var, tm, CL(var, "(/)"), CL(tm, "(/)")))
            d = p.st("mpbiri", [cl0, cg], "( %s = %s -> %s )" % (var, tm, CL(var, "(/)")))
            parts.append(p.st("syl", [eqlab, d], "( %s = %s -> %s )" % (X2, ED[j], CL(var, "(/)"))))
        e = p.st("3jca", parts, "( %s = %s -> %s )" % (X2, ED[j], CC))
        s = p.st("elsn", [p.st("opex", [], "%s e. _V" % X2)], "( %s e. { %s } <-> %s = %s )" % (X2, ED[j], X2, ED[j]))
        f = p.st("sylbi", [s, e], "( %s e. { %s } -> %s )" % (X2, ED[j], CC))
        g = p.st("jaoi", [imp, f], "( ( %s e. %s \\/ %s e. { %s } ) -> %s )" % (X2, B[j], X2, ED[j], CC))
        u = p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. { %s } ) )" % (X2, B[j + 1], X2, B[j], X2, ED[j]))
        imp = p.st("sylbi", [u, g], "( %s e. %s -> %s )" % (X2, B[j + 1], CC))
    df = p.st("df-kprl", [], "KPrl = %s" % PRL)
    f1 = p.st("fveq2i", [df], "( 2nd ` KPrl ) = ( 2nd ` %s )" % PRL)
    f2 = p.st("op2nd", [K9.set_lab(p, A[16], sc), K9.set_lab(p, B[4], sc)], "( 2nd ` %s ) = %s" % (PRL, B[4]))
    f3 = p.st("eqtri", [f1, f2], "( 2nd ` KPrl ) = %s" % B[4])
    f4 = p.st("eleq2i", [f3], "( %s e. ( 2nd ` KPrl ) <-> %s e. %s )" % (X2, X2, B[4]))
    body = "( %s e. ( 2nd ` KPrl ) -> %s )" % (X2, CC)
    f5 = p.st("sylbi", [f4, imp], body)
    g1 = p.st("a1i", [f5], "( v e. KEx -> %s )" % body)
    g2 = p.st("rgen", [g1], "A. v e. KEx %s" % body)
    g3 = p.st("a1i", [g2], "( ( e e. _om /\\ f e. KEx /\\ s e. KEx ) -> A. v e. KEx %s )" % body)
    p.st("rgen3", [g3], CLE2f("KPrl"))
    p.done()


gen_prelude()

X1 = "<. d , <. e , f >. >."
X2 = "<. e , <. f , <. s , v >. >. >."
CC = "( %s /\\ %s /\\ %s )" % (CL("f", "(/)"), CL("s", "(/)"), CL("v", "(/)"))
B1 = lambda E: "( %s e. ( 1st ` %s ) -> %s )" % (X1, E, CL("f", "(/)"))
B2 = lambda E: "( %s e. ( 2nd ` %s ) -> %s )" % (X2, E, CC)


def ralim(p, ph, inner_lab, binders, bodyE, bodyF):
    """inner_lab: ( ph -> ( bodyE -> bodyF ) ) ; binders [(x, X)] outermost first => quantified implication"""
    cur = inner_lab
    be, bf = bodyE, bodyF
    for x, X in reversed(binders):
        be, bf = "A. %s e. %s %s" % (x, X, be), "A. %s e. %s %s" % (x, X, bf)
        cur = p.st("ralimdv", [cur], "( %s -> ( %s -> %s ) )" % (ph, be, bf))
    return cur


BIND1 = [("d", "_om"), ("e", "_om"), ("f", "KEx")]
BIND2 = [("e", "_om"), ("f", "KEx"), ("s", "KEx"), ("v", "KEx")]


def gen_cle():
    # monotonicity
    p = P("kclesub", "Closedness of the entries passes to sub-environments.")
    S1 = "( 1st ` F ) C_ ( 1st ` E )"
    S2 = "( 2nd ` F ) C_ ( 2nd ` E )"
    a = p.st("ssel", [], "( %s -> ( %s e. ( 1st ` F ) -> %s e. ( 1st ` E ) ) )" % (S1, X1, X1))
    b = p.st("imim1d", [a], "( %s -> ( %s -> %s ) )" % (S1, B1("E"), B1("F")))
    c = ralim(p, S1, b, BIND1, B1("E"), B1("F"))
    a2 = p.st("ssel", [], "( %s -> ( %s e. ( 2nd ` F ) -> %s e. ( 2nd ` E ) ) )" % (S2, X2, X2))
    b2 = p.st("imim1d", [a2], "( %s -> ( %s -> %s ) )" % (S2, B2("E"), B2("F")))
    c2 = ralim(p, S2, b2, BIND2, B2("E"), B2("F"))
    e = p.st("im2anan9", [c, c2], "( ( %s /\\ %s ) -> ( %s -> %s ) )" % (S1, S2, CLEf("E"), CLEf("F")))
    p.st("imp", [e], "( ( ( %s /\\ %s ) /\\ %s ) -> %s )" % (S1, S2, CLEf("E"), CLEf("F")))
    p.done()

    # preservation by definitions and opaque declarations
    ED_ = EDEFf("w", "c", "k", "a", "b")
    EO_ = EOPQf("w", "c", "k", "a")
    E1 = "( ( 1st ` w ) u. { <. c , <. k , a >. >. } )"
    CID = "<. 2o , <. c , ( i e. _om |-> <. 4o , i >. ) >. >."
    ENT2 = "<. k , <. %s , <. b , a >. >. >." % CID
    E2 = "( ( 2nd ` w ) u. { %s } )" % ENT2
    PH = "( %s /\\ %s )" % (CL("a", "(/)"), CL("b", "(/)"))
    p = P("kcledef", "Definitions and opaque declarations with closed type and value keep the entries closed.")
    e1x = p.st("unex", [p.st("fvex", [], "( 1st ` w ) e. _V"), p.st("snex", [], "{ <. c , <. k , a >. >. } e. _V")], "%s e. _V" % E1)
    e2x = p.st("unex", [p.st("fvex", [], "( 2nd ` w ) e. _V"), p.st("snex", [], "{ %s } e. _V" % ENT2)], "%s e. _V" % E2)
    outs = []
    for Ex, first in ((ED_, p.st("op1st", [e1x, e2x], "( 1st ` %s ) = %s" % (ED_, E1))),
                      (EO_, p.st("op1st", [e1x, p.st("fvex", [], "( 2nd ` w ) e. _V")], "( 1st ` %s ) = %s" % (EO_, E1)))):
        # CLE1
        q1 = p.st("eleq2i", [first], "( %s e. ( 1st ` %s ) <-> %s e. %s )" % (X1, Ex, X1, E1))
        q2 = p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` w ) \\/ %s e. { <. c , <. k , a >. >. } ) )" % (X1, E1, X1, X1))
        q3 = p.st("elsn", [p.st("opex", [], "%s e. _V" % X1)], "( %s e. { <. c , <. k , a >. >. } <-> %s = <. c , <. k , a >. >. )" % (X1, X1))
        q4 = p.st("orbi2i", [q3], "( ( %s e. ( 1st ` w ) \\/ %s e. { <. c , <. k , a >. >. } ) <-> ( %s e. ( 1st ` w ) \\/ %s = <. c , <. k , a >. >. ) )" % (X1, X1, X1, X1))
        q5 = p.st("3bitri", [q1, q2, q4], "( %s e. ( 1st ` %s ) <-> ( %s e. ( 1st ` w ) \\/ %s = <. c , <. k , a >. >. ) )" % (X1, Ex, X1, X1))
        K = "( %s /\\ %s )" % (PH, B1("w"))
        k1 = p.st("simpr", [], "( %s -> %s )" % (K, B1("w")))
        o1 = p.st("opth", [p.st("vex", [], "d e. _V"), p.st("opex", [], "<. e , f >. e. _V")],
                  "( %s = <. c , <. k , a >. >. <-> ( d = c /\\ <. e , f >. = <. k , a >. ) )" % X1)
        o2 = p.st("opth", [p.st("vex", [], "e e. _V"), p.st("vex", [], "f e. _V")], "( <. e , f >. = <. k , a >. <-> ( e = k /\\ f = a ) )")
        o3 = p.st("simprbi", [o1], "( %s = <. c , <. k , a >. >. -> <. e , f >. = <. k , a >. )" % X1)
        o4 = p.st("simprbi", [o2], "( <. e , f >. = <. k , a >. -> f = a )")
        o5 = p.st("syl", [o3, o4], "( %s = <. c , <. k , a >. >. -> f = a )" % X1)
        cg = p.st("!cong", [], "( f = a -> ( %s <-> %s ) )" % (CL("f", "(/)"), CL("a", "(/)")))
        o6 = p.st("syl", [o5, cg], "( %s = <. c , <. k , a >. >. -> ( %s <-> %s ) )" % (X1, CL("f", "(/)"), CL("a", "(/)")))
        ka = p.st("simpll", [], "( %s -> %s )" % (K, CL("a", "(/)")))
        o7 = p.st("syl5ibrcom", [ka, o6], "( %s -> ( %s = <. c , <. k , a >. >. -> %s ) )" % (K, X1, CL("f", "(/)")))
        k2 = p.st("jaod", [k1, o7], "( %s -> ( ( %s e. ( 1st ` w ) \\/ %s = <. c , <. k , a >. >. ) -> %s ) )" % (K, X1, X1, CL("f", "(/)")))
        k3 = p.st("biimtrid", [q5, k2], "( %s -> %s )" % (K, B1(Ex)))
        k4 = p.st("ex", [k3], "( %s -> ( %s -> %s ) )" % (PH, B1("w"), B1(Ex)))
        c1 = ralim(p, PH, k4, BIND1, B1("w"), B1(Ex))
        # CLE2
        if Ex == ED_:
            sec = p.st("op2nd", [e1x, e2x], "( 2nd ` %s ) = %s" % (ED_, E2))
            r1 = p.st("eleq2i", [sec], "( %s e. ( 2nd ` %s ) <-> %s e. %s )" % (X2, Ex, X2, E2))
            r2 = p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` w ) \\/ %s e. { %s } ) )" % (X2, E2, X2, X2, ENT2))
            r3 = p.st("elsn", [p.st("opex", [], "%s e. _V" % X2)], "( %s e. { %s } <-> %s = %s )" % (X2, ENT2, X2, ENT2))
            r4 = p.st("orbi2i", [r3], "( ( %s e. ( 2nd ` w ) \\/ %s e. { %s } ) <-> ( %s e. ( 2nd ` w ) \\/ %s = %s ) )" % (X2, X2, ENT2, X2, X2, ENT2))
            r5 = p.st("3bitri", [r1, r2, r4], "( %s e. ( 2nd ` %s ) <-> ( %s e. ( 2nd ` w ) \\/ %s = %s ) )" % (X2, Ex, X2, X2, ENT2))
            K = "( %s /\\ %s )" % (PH, B2("w"))
            k1 = p.st("simpr", [], "( %s -> %s )" % (K, B2("w")))
            p1 = p.st("opth", [p.st("vex", [], "e e. _V"), p.st("opex", [], "<. f , <. s , v >. >. e. _V")],
                      "( %s = %s <-> ( e = k /\\ <. f , <. s , v >. >. = <. %s , <. b , a >. >. ) )" % (X2, ENT2, CID))
            p2 = p.st("opth", [p.st("vex", [], "f e. _V"), p.st("opex", [], "<. s , v >. e. _V")],
                      "( <. f , <. s , v >. >. = <. %s , <. b , a >. >. <-> ( f = %s /\\ <. s , v >. = <. b , a >. ) )" % (CID, CID))
            p3 = p.st("opth", [p.st("vex", [], "s e. _V"), p.st("vex", [], "v e. _V")], "( <. s , v >. = <. b , a >. <-> ( s = b /\\ v = a ) )")
            a1 = p.st("simprbi", [p1], "( %s = %s -> <. f , <. s , v >. >. = <. %s , <. b , a >. >. )" % (X2, ENT2, CID))
            a2 = p.st("sylib", [a1, p2], "( %s = %s -> ( f = %s /\\ <. s , v >. = <. b , a >. ) )" % (X2, ENT2, CID))
            af = p.st("simpld", [a2], "( %s = %s -> f = %s )" % (X2, ENT2, CID))
            asv = p.st("simprd", [a2], "( %s = %s -> <. s , v >. = <. b , a >. )" % (X2, ENT2))
            a3 = p.st("sylib", [asv, p3], "( %s = %s -> ( s = b /\\ v = a ) )" % (X2, ENT2))
            as_ = p.st("simpld", [a3], "( %s = %s -> s = b )" % (X2, ENT2))
            av = p.st("simprd", [a3], "( %s = %s -> v = a )" % (X2, ENT2))
            cid = p.st("kclcv", [p.st("vex", [], "c e. _V"), p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i e. _om |-> <. 4o , i >. ) e. _V")],
                       "( (/) e. _om -> %s )" % CL(CID, "(/)"))
            cid2 = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), cid], CL(CID, "(/)"))
            cidK = p.st("a1i", [cid2], "( %s -> %s )" % (K, CL(CID, "(/)")))
            kb = p.st("simplr", [], "( %s -> %s )" % (K, CL("b", "(/)")))
            ka2 = p.st("simpll", [], "( %s -> %s )" % (K, CL("a", "(/)")))
            parts = []
            for var, eqlab, tm, vl in (("f", af, CID, cidK), ("s", as_, "b", kb), ("v", av, "a", ka2)):
                cg = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (var, tm, CL(var, "(/)"), CL(tm, "(/)")))
                g1 = p.st("syl", [eqlab, cg], "( %s = %s -> ( %s <-> %s ) )" % (X2, ENT2, CL(var, "(/)"), CL(tm, "(/)")))
                parts.append(p.st("syl5ibrcom", [vl, g1], "( %s -> ( %s = %s -> %s ) )" % (K, X2, ENT2, CL(var, "(/)"))))
            pj = p.st("3jcad", parts, "( %s -> ( %s = %s -> %s ) )" % (K, X2, ENT2, CC))
            k2 = p.st("jaod", [k1, pj], "( %s -> ( ( %s e. ( 2nd ` w ) \\/ %s = %s ) -> %s ) )" % (K, X2, X2, ENT2, CC))
            k3 = p.st("biimtrid", [r5, k2], "( %s -> %s )" % (K, B2(Ex)))
            k4 = p.st("ex", [k3], "( %s -> ( %s -> %s ) )" % (PH, B2("w"), B2(Ex)))
            c2 = ralim(p, PH, k4, BIND2, B2("w"), B2(Ex))
        else:
            sec = p.st("op2nd", [e1x, p.st("fvex", [], "( 2nd ` w ) e. _V")], "( 2nd ` %s ) = ( 2nd ` w )" % EO_)
            cg = p.st("!cong", [], "( ( 2nd ` %s ) = ( 2nd ` w ) -> ( %s <-> %s ) )" % (EO_, CLE2f(EO_), CLE2f("w")))
            bi = p.st("ax-mp", [sec, cg], "( %s <-> %s )" % (CLE2f(EO_), CLE2f("w")))
            c2 = p.st("a1i", [p.st("biimpri", [bi], "( %s -> %s )" % (CLE2f("w"), CLE2f(EO_)))], "( %s -> ( %s -> %s ) )" % (PH, CLE2f("w"), CLE2f(EO_)))
        outs.append(p.st("anim12d", [c1, c2], "( %s -> ( %s -> %s ) )" % (PH, CLEf("w"), CLEf(Ex))))
    j = p.st("jcad", outs, "( %s -> ( %s -> ( %s /\\ %s ) ) )" % (PH, CLEf("w"), CLEf(ED_), CLEf(EO_)))
    p.st("impcom", [j], "( ( %s /\\ %s ) -> ( %s /\\ %s ) )" % (CLEf("w"), PH, CLEf(ED_), CLEf(EO_)))
    p.done()


gen_cle()

ED_ = EDEFf("w", "c", "k", "a", "b")
EO_ = EOPQf("w", "c", "k", "a")
DOK = DOKf("w", "c", "a", "b")
JDER = "<. 1o , <. <. (/) , (/) >. , <. b , <. b , a >. >. >. >. e. ( KDer ` w )"
DOKB = "( -. c e. dom ( 1st ` w ) /\\ %s )" % JDER


def CLB(x):
    return "( %s C_ %s /\\ A. w e. %s A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx ( %s -> ( %s e. %s /\\ %s e. %s ) ) )" % (
        SUBP, x, x, DOKB, ED_, x, EO_, x)


FAMB = "{ x e. ~P %s | %s }" % (EV, CLB("x"))


def gen_kenva_more():
    # KEnvA C_ EV
    p = P("kenvaev", "The environments with the axioms are environments.")
    evx = ev_ex(p)
    a = p.st("pwid", [evx], "%s e. ~P %s" % (EV, EV))
    b = p.st("ssrab2", [], "%s C_ %s" % (SUBP, EV))
    STEP = "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (DOK, ED_, EV, EO_, EV)
    H = "( ( w e. %s /\\ c e. _om ) /\\ ( k e. _om /\\ a e. KEx /\\ b e. KEx ) )" % EV
    c = Ctx(p, (("w e. %s" % EV, "c e. _om"), ("k e. _om", "a e. KEx", "b e. KEx")))
    d = p.st("kdefev", [], "( ( w e. %s /\\ ( c e. _om /\\ k e. _om ) /\\ ( a e. KEx /\\ b e. KEx ) ) -> ( %s e. %s /\\ %s e. %s ) )" % (EV, ED_, EV, EO_, EV))
    e = c.st("syl3anc", [c.get("w e. %s" % EV), c.st("jca", [c.get("c e. _om"), c.get("k e. _om")], "( c e. _om /\\ k e. _om )"),
                         c.st("jca", [c.get("a e. KEx"), c.get("b e. KEx")], "( a e. KEx /\\ b e. KEx )"), d], "( %s e. %s /\\ %s e. %s )" % (ED_, EV, EO_, EV))
    f = c.st("a1d", [e], STEP)
    g = p.st("ralrimivvva", [f], "( ( w e. %s /\\ c e. _om ) -> A. k e. _om A. a e. KEx A. b e. KEx %s )" % (EV, STEP))
    h = p.st("rgen2", [g], "A. w e. %s A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % (EV, STEP))
    cl = p.st("pm3.2i", [b, h], CLA(EV))
    f1 = p.st("!cong", [], "( x = %s -> ( %s <-> %s ) )" % (EV, CLA("x"), CLA(EV)))
    f2 = p.st("elrab", [f1], "( %s e. %s <-> ( %s e. ~P %s /\\ %s ) )" % (EV, FAMA, EV, EV, CLA(EV)))
    f3 = p.st("mpbir2an", [a, cl, f2], "%s e. %s" % (EV, FAMA))
    f4 = p.st("intss1", [], "( %s e. %s -> |^| %s C_ %s )" % (EV, FAMA, FAMA, EV))
    f5 = p.st("ax-mp", [f3, f4], "|^| %s C_ %s" % (FAMA, EV))
    f6 = p.st("df-kenva", [], "KEnvA = |^| %s" % FAMA)
    p.st("eqsstri", [f6, f5], "KEnvA C_ %s" % EV)
    p.done()

    # SUBP C_ KEnvA
    p = P("kenvasub", "The scoped sub-environments of the prelude are environments with the axioms.")
    a = p.st("simpl", [], "( %s -> %s C_ x )" % (CLA("x"), SUBP))
    b = p.st("rgenw", [a], "A. x e. ~P %s ( %s -> %s C_ x )" % (EV, CLA("x"), SUBP))
    c = p.st("ssintrab", [], "( %s C_ |^| %s <-> A. x e. ~P %s ( %s -> %s C_ x ) )" % (SUBP, FAMA, EV, CLA("x"), SUBP))
    d = p.st("mpbir", [b, c], "%s C_ |^| %s" % (SUBP, FAMA))
    e = p.st("df-kenva", [], "KEnvA = |^| %s" % FAMA)
    p.st("sseqtrri", [d, e], "%s C_ KEnvA" % SUBP)
    p.done()

    # KEnvA is closed under the steps
    p = P("kenvadef", "The environments with the axioms are closed under definitions and opaque declarations.")
    H_t = ("w e. KEnvA", ("c e. _om", "k e. _om"), (("a e. KEx", "b e. KEx"), DOK))
    H = tstr(H_t)
    C_t = ((H_t, "x e. ~P %s" % EV), CLA("x"))
    c = Ctx(p, C_t)
    df = p.st("df-kenva", [], "KEnvA = |^| %s" % FAMA)
    w1 = c.st("eleqtrdi", [c.get("w e. KEnvA"), df], "w e. |^| %s" % FAMA)
    w2 = p.st("elintrab", [p.st("vex", [], "w e. _V")], "( w e. |^| %s <-> A. x e. ~P %s ( %s -> w e. x ) )" % (FAMA, EV, CLA("x")))
    w3 = c.st("sylib", [w1, w2], "A. x e. ~P %s ( %s -> w e. x )" % (EV, CLA("x")))
    w4 = p.st("rsp", [], "( A. x e. ~P %s ( %s -> w e. x ) -> ( x e. ~P %s -> ( %s -> w e. x ) ) )" % (EV, CLA("x"), EV, CLA("x")))
    w5 = c.st("syl", [w3, w4], "( x e. ~P %s -> ( %s -> w e. x ) )" % (EV, CLA("x")))
    w6 = c.st("mpd", [c.get("x e. ~P %s" % EV), w5], "( %s -> w e. x )" % CLA("x"))
    w7 = c.st("mpd", [c.get(CLA("x")), w6], "w e. x")
    STEPX = "( %s -> ( %s e. x /\\ %s e. x ) )" % (DOK, ED_, EO_)
    QX = "A. w e. x A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % STEPX
    q1 = c.st("simprd", [c.get(CLA("x"))], QX)
    from k11c import rsp_inst
    q2, qf = rsp_inst(p, c, q1, QX, [("w", w7), ("c", c.get("c e. _om")), ("k", c.get("k e. _om")), ("a", c.get("a e. KEx")), ("b", c.get("b e. KEx"))])
    q3 = c.st("mpd", [c.get(DOK), q2], "( %s e. x /\\ %s e. x )" % (ED_, EO_))
    res = []
    for Ex, rule in ((ED_, "simpld"), (EO_, "simprd")):
        r1 = c.st(rule, [q3], "%s e. x" % Ex)
        H1 = tstr((H_t, "x e. ~P %s" % EV))
        r2 = p.st("ex", [r1], "( %s -> ( %s -> %s e. x ) )" % (H1, CLA("x"), Ex))
        r3 = p.st("ralrimiva", [r2], "( %s -> A. x e. ~P %s ( %s -> %s e. x ) )" % (H, EV, CLA("x"), Ex))
        r4 = p.st("elintrab", [p.st("opex", [], "%s e. _V" % Ex)], "( %s e. |^| %s <-> A. x e. ~P %s ( %s -> %s e. x ) )" % (Ex, FAMA, EV, CLA("x"), Ex))
        r5 = p.st("sylibr", [r3, r4], "( %s -> %s e. |^| %s )" % (H, Ex, FAMA))
        res.append(p.st("eleqtrrdi", [r5, df], "( %s -> %s e. KEnvA )" % (H, Ex)))
    p.st("jca", res, "( %s -> ( %s e. KEnvA /\\ %s e. KEnvA ) )" % (H, ED_, EO_))
    p.done()


def gen_kenvb():
    L.extend([
        "$( The environments with the axioms, with Lean4Lean's conditions on",
        "   declarations: those reachable from a scoped sub-environment of the",
        "   prelude by definitions and opaque declarations ` c : a := b ` where ` c `",
        "   is fresh and ` b : a ` is derivable in the empty context ( ` VDefVal.WF ` ,",
        "   ` VDecl.WF ` ).  Closedness and scope of ` a ` and ` b ` are not assumed. $)",
        "$c KEnvB $.",
        "$( Extend class notation with the environments with the axioms built by",
        "   Lean4Lean's declaration rules. $)",
        "ckenvb $a class KEnvB $.",
        "${",
        "  $d x w c k a b h i e $.",
        "  $( Define the environments built by Lean4Lean's declaration rules. $)",
        "  df-kenvb $a |- KEnvB = |^| %s $." % FAMB,
        "$}",
        ""])
    Y = "{ z e. KEnvA | %s }" % CLEf("z")
    p = P("kenvbss", "Every environment built by Lean4Lean's declaration rules from the prelude is an environment with the axioms (the closedness and scope conditions of ` KEnvA ` follow from typing, ` kderclo ` ).")
    # Y e. ~P EV
    y1 = p.st("ssrab2", [], "%s C_ KEnvA" % Y)
    y2 = p.st("sstri", [y1, p.st("kenvaev", [], "KEnvA C_ %s" % EV)], "%s C_ %s" % (Y, EV))
    evx = ev_ex(p)
    kax = p.st("ssexi", [evx, p.st("kenvaev", [], "KEnvA C_ %s" % EV)], "KEnvA e. _V")
    yx = p.st("rabex", [kax], "%s e. _V" % Y)
    y3 = p.st("elpw", [yx], "( %s e. ~P %s <-> %s C_ %s )" % (Y, EV, Y, EV))
    y4 = p.st("mpbir", [y2, y3], "%s e. ~P %s" % (Y, EV))
    elY = lambda X: (p.st("rabid", [], "( z e. %s <-> ( z e. KEnvA /\\ %s ) )" % (Y, CLEf("z"))) if X == "z" else
                     p.st("elrab", [p.st("!cong", [], "( z = %s -> ( %s <-> %s ) )" % (X, CLEf("z"), CLEf(X)))],
                          "( %s e. %s <-> ( %s e. KEnvA /\\ %s ) )" % (X, Y, X, CLEf(X))))
    # SUBP C_ Y
    PS = lambda e: "( ( ( 1st ` %s ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` %s ) C_ ( 2nd ` KPrl ) ) /\\ %s e. KScp )" % (e, e, e)
    Hd = "g e. %s" % SUBP
    s0 = p.st("!cong", [], "( e = g -> ( %s <-> %s ) )" % (PS("e"), PS("g")))
    s1 = p.st("elrab", [s0], "( g e. %s <-> ( g e. %s /\\ %s ) )" % (SUBP, EV, PS("g")))
    s2 = p.st("simprbi", [s1], "( %s -> %s )" % (Hd, PS("g")))
    s3 = p.st("simpld", [s2], "( %s -> ( ( 1st ` g ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` g ) C_ ( 2nd ` KPrl ) ) )" % Hd)
    s4 = p.st("a1i", [p.st("pm3.2i", [p.st("kpcl1", [], CLE1f("KPrl")), p.st("kpcl2", [], CLE2f("KPrl"))], CLEf("KPrl"))], "( %s -> %s )" % (Hd, CLEf("KPrl")))
    s5 = p.st("kclesub", [], "( ( ( ( 1st ` g ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` g ) C_ ( 2nd ` KPrl ) ) /\\ %s ) -> %s )" % (CLEf("KPrl"), CLEf("g")))
    s6 = p.st("syl2anc", [s3, s4, s5], "( %s -> %s )" % (Hd, CLEf("g")))
    s7 = p.st("sseli", [p.st("kenvasub", [], "%s C_ KEnvA" % SUBP)], "( %s -> g e. KEnvA )" % Hd)
    s8 = p.st("jca", [s7, s6], "( %s -> ( g e. KEnvA /\\ %s ) )" % (Hd, CLEf("g")))
    s9 = p.st("sylibr", [s8, elY("g")], "( %s -> g e. %s )" % (Hd, Y))
    s10 = p.st("ssriv", [s9], "%s C_ %s" % (SUBP, Y))
    # the step
    C_t = ((("w e. %s" % Y, "c e. _om"), ("k e. _om", "a e. KEx", "b e. KEx")), DOKB)
    c = Ctx(p, C_t)
    wy = c.st("sylib", [c.get("w e. %s" % Y), elY("w")], "( w e. KEnvA /\\ %s )" % CLEf("w"))
    wa = c.st("simpld", [wy], "w e. KEnvA")
    wc = c.st("simprd", [wy], CLEf("w"))
    wev = c.st("sselid", [p.st("kenvaev", [], "KEnvA C_ %s" % EV), wa], "w e. %s" % EV)
    wsc = c.st("simpld", [c.st("syl", [wa, p.st("kenvaind", [], "( w e. KEnvA -> %s )" % PG("w"))], PG("w"))], "w e. KScp")
    HYPw = "( ( w e. %s /\\ w e. KScp ) /\\ %s )" % (EV, CLEf("w"))
    hw = c.st("jca", [c.st("jca", [wev, wsc], "( w e. %s /\\ w e. KScp )" % EV), wc], HYPw)
    CLNM = "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (CL("a", "(/)"), CL("b", "(/)"), KC.NM("w", "a"), KC.NM("w", "b"))
    kd = p.st("kderclo", [], "( ( %s /\\ %s ) -> %s )" % (HYPw, JDER, CLNM))
    jd = c.st("simprd", [c.get(DOKB)], JDER)
    cn = c.st("syl2anc", [hw, jd, kd], CLNM)
    nd = c.st("simpld", [c.get(DOKB)], "-. c e. dom ( 1st ` w )")
    dok = c.st("3jca", [nd, jd, cn], DOK)
    kad = p.st("kenvadef", [], "( ( w e. KEnvA /\\ ( c e. _om /\\ k e. _om ) /\\ ( ( a e. KEx /\\ b e. KEx ) /\\ %s ) ) -> ( %s e. KEnvA /\\ %s e. KEnvA ) )" % (DOK, ED_, EO_))
    ck = c.st("jca", [c.get("c e. _om"), c.get("k e. _om")], "( c e. _om /\\ k e. _om )")
    ab = c.st("jca", [c.st("jca", [c.get("a e. KEx"), c.get("b e. KEx")], "( a e. KEx /\\ b e. KEx )"), dok], "( ( a e. KEx /\\ b e. KEx ) /\\ %s )" % DOK)
    ka = c.st("syl3anc", [wa, ck, ab, kad], "( %s e. KEnvA /\\ %s e. KEnvA )" % (ED_, EO_))
    clab = c.st("simpld", [cn], "( %s /\\ %s )" % (CL("a", "(/)"), CL("b", "(/)")))
    kcd = p.st("kcledef", [], "( ( %s /\\ ( %s /\\ %s ) ) -> ( %s /\\ %s ) )" % (CLEf("w"), CL("a", "(/)"), CL("b", "(/)"), CLEf(ED_), CLEf(EO_)))
    kc = c.st("syl2anc", [wc, clab, kcd], "( %s /\\ %s )" % (CLEf(ED_), CLEf(EO_)))
    outs = []
    for Ex, rule in ((ED_, "simpld"), (EO_, "simprd")):
        m1 = c.st(rule, [ka], "%s e. KEnvA" % Ex)
        m2 = c.st(rule, [kc], CLEf(Ex))
        m3 = c.st("jca", [m1, m2], "( %s e. KEnvA /\\ %s )" % (Ex, CLEf(Ex)))
        outs.append(c.st("sylibr", [m3, elY(Ex)], "%s e. %s" % (Ex, Y)))
    st = c.st("jca", outs, "( %s e. %s /\\ %s e. %s )" % (ED_, Y, EO_, Y))
    STEPY = "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (DOKB, ED_, Y, EO_, Y)
    H0 = "( ( w e. %s /\\ c e. _om ) /\\ ( k e. _om /\\ a e. KEx /\\ b e. KEx ) )" % Y
    t1 = p.st("ex", [st], "( %s -> %s )" % (H0, STEPY))
    t2 = p.st("ralrimivvva", [t1], "( ( w e. %s /\\ c e. _om ) -> A. k e. _om A. a e. KEx A. b e. KEx %s )" % (Y, STEPY))
    t3 = p.st("rgen2", [t2], "A. w e. %s A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % (Y, STEPY))
    cl = p.st("pm3.2i", [s10, t3], CLB(Y))
    f1 = p.st("!cong", [], "( x = %s -> ( %s <-> %s ) )" % (Y, CLB("x"), CLB(Y)))
    f2 = p.st("elrab", [f1], "( %s e. %s <-> ( %s e. ~P %s /\\ %s ) )" % (Y, FAMB, Y, EV, CLB(Y)))
    f3 = p.st("mpbir2an", [y4, cl, f2], "%s e. %s" % (Y, FAMB))
    f4 = p.st("intss1", [], "( %s e. %s -> |^| %s C_ %s )" % (Y, FAMB, FAMB, Y))
    f5 = p.st("ax-mp", [f3, f4], "|^| %s C_ %s" % (FAMB, Y))
    f6 = p.st("sstri", [f5, y1], "|^| %s C_ KEnvA" % FAMB)
    f7 = p.st("df-kenvb", [], "KEnvB = |^| %s" % FAMB)
    p.st("eqsstri", [f7, f6], "KEnvB C_ KEnvA")
    p.done()

    p = P("kenvbcons", "Consistency of Lean4Lean's judgment with Eq, Iff, Nonempty, Quot and the three axioms, for environments built by Lean4Lean's declaration rules: no term has type ` forall p : Prop , p ` in the empty context.")
    a = p.st("sseli", [p.st("kenvbss", [], "KEnvB C_ KEnvA")], "( E e. KEnvB -> E e. KEnvA )")
    b = p.st("kenvacons", [], "( E e. KEnvA -> -. %s e. ( KDer ` E ) )" % FJ)
    p.st("syl", [a, b], "( E e. KEnvB -> -. %s e. ( KDer ` E ) )" % FJ)
    p.done()

    p = P("kenvbpre", "The whole prelude environment is built by Lean4Lean's declaration rules (from itself).")
    kx = p.st("kprlev", [], "KPrl e. %s" % EV)
    s1 = p.st("ssid", [], "( 1st ` KPrl ) C_ ( 1st ` KPrl )")
    s2 = p.st("ssid", [], "( 2nd ` KPrl ) C_ ( 2nd ` KPrl )")
    s3 = p.st("pm3.2i", [s1, s2], "( ( 1st ` KPrl ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` KPrl ) C_ ( 2nd ` KPrl ) )")
    s4 = p.st("kprlscp", [], "KPrl e. KScp")
    s5 = p.st("pm3.2i", [s3, s4], PS("KPrl"))
    s6a = p.st("!cong", [], "( e = KPrl -> ( %s <-> %s ) )" % (PS("e"), PS("KPrl")))
    s6 = p.st("elrab", [s6a], "( KPrl e. %s <-> ( KPrl e. %s /\\ %s ) )" % (SUBP, EV, PS("KPrl")))
    s7 = p.st("mpbir2an", [kx, s5, s6], "KPrl e. %s" % SUBP)
    c1 = p.st("simpl", [], "( %s -> %s C_ x )" % (CLB("x"), SUBP))
    c2 = p.st("a1i", [s7], "( %s -> KPrl e. %s )" % (CLB("x"), SUBP))
    c3 = p.st("sseldd", [c1, c2], "( %s -> KPrl e. x )" % CLB("x"))
    c4 = p.st("rgenw", [c3], "A. x e. ~P %s ( %s -> KPrl e. x )" % (EV, CLB("x")))
    kxv = p.st("elexi", [kx], "KPrl e. _V")
    c5 = p.st("elintrab", [kxv], "( KPrl e. |^| %s <-> A. x e. ~P %s ( %s -> KPrl e. x ) )" % (FAMB, EV, CLB("x")))
    c6 = p.st("mpbir", [c4, c5], "KPrl e. |^| %s" % FAMB)
    c7 = p.st("df-kenvb", [], "KEnvB = |^| %s" % FAMB)
    p.st("eleqtrri", [c6, c7], "KPrl e. KEnvB")
    p.done()


gen_kenva_more()
gen_kenvb()

if __name__ == "__main__":
    open("k11e.msrc", "w").write("\n".join(L) + "\n")
