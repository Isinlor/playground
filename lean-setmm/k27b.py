#!/usr/bin/env python3
"""Step 4b (k27, the recursor's value), second part: the number of leading
binder types of an expression, as ` df-krtr ` writes it (the least ` n `
whose body after ` n ` binders is not a Pi).  Every expression has a
non-Pi body after finitely many binders ( knpiw ), so that number is a
natural number with Pis before it ( knpiex , knpiexm for the two bound
variables the generators use).  Writes k27b.msrc."""
import kh
from kh import P
from kind import Ctx, kexi_ind, node
from k13b import KPS, up
from k13c import ral_intro
from k16a import BD
import ksmoke as S

FIVE = lambda X, n: "( 1st ` %s ) = 5o" % BD(X, n)
EXN = lambda X: "E. n e. _om -. %s" % FIVE(X, "n")
OMM = "( ( KLv ` _om ) ^m _om )"


def gen_knpiw():
    p = P("knpiw", "Every expression has a body, after finitely many binder types, that is not a Pi.")
    ev = S.Ev(p, None, None)
    ka = "T."

    def zero_case(c, X, t, Xk):
        """( c.H -> E. n e. _om -. FIVE(X, n) ) for X of tag t < 5, with Xk: ( c.H -> X e. KEx )"""
        b0 = c.st("syl", [Xk, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (X, BD(X, "(/)"), X))], "%s = %s" % (BD(X, "(/)"), X))
        f1 = c.st("fveq2d", [b0], "( 1st ` %s ) = ( 1st ` %s )" % (BD(X, "(/)"), X))
        tg, rest = S.pair(X)
        rv = p.st("opex", [], "%s e. _V" % rest) if rest.startswith("<.") else p.st("vex", [], "%s e. _V" % rest)
        o1 = p.st("op1st", [ev.isset(tg), rv], "( 1st ` %s ) = %s" % (X, tg))
        f2 = c.st("eqtrd", [f1, c.st("a1i", [o1], "( 1st ` %s ) = %s" % (X, tg))], "( 1st ` %s ) = %s" % (BD(X, "(/)"), tg))
        ne = c.st("a1i", [ev.neq(t, 5)], "-. %s = 5o" % tg)
        bi = c.st("syl", [f2, p.st("!cong", [], "( ( 1st ` %s ) = %s -> ( %s <-> %s = 5o ) )" % (BD(X, "(/)"), tg, FIVE(X, "(/)"), tg))],
                  "( %s <-> %s = 5o )" % (FIVE(X, "(/)"), tg))
        n5 = c.st("mtbird", [ne, bi], "-. %s" % FIVE(X, "(/)"))
        rs = p.st("rspcev", [p.st("!cong", [], "( n = (/) -> ( -. %s <-> -. %s ) )" % (FIVE(X, "n"), FIVE(X, "(/)")))],
                  "( ( (/) e. _om /\\ -. %s ) -> %s )" % (FIVE(X, "(/)"), EXN(X)))
        return c.st("syl2anc", [c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), n5, rs], EXN(X))
    cb = Ctx(p, (ka, "i e. _om"))
    bvK = cb.st("syl", [cb.get("i e. _om"), p.st("kexbv", [], "( i e. _om -> <. (/) , i >. e. KEx )")], "<. (/) , i >. e. KEx")
    lab_bv = zero_case(cb, "<. (/) , i >.", 0, bvK)
    cs = Ctx(p, (ka, "l e. ( KLv ` _om )"))
    soK = cs.st("syl", [cs.get("l e. ( KLv ` _om )"), p.st("kexso", [], "( l e. ( KLv ` _om ) -> <. 1o , l >. e. KEx )")], "<. 1o , l >. e. KEx")
    lab_so = zero_case(cs, "<. 1o , l >.", 1, soK)
    cc = Ctx(p, (ka, ("c e. _om", "u e. %s" % OMM)))
    coK = cc.st("syl2anc", [cc.get("c e. _om"), cc.get("u e. %s" % OMM), p.st("kexco", [], "( ( c e. _om /\\ u e. %s ) -> <. 2o , <. c , u >. >. e. KEx )" % OMM)],
                "<. 2o , <. c , u >. >. e. KEx")
    lab_co = zero_case(cc, "<. 2o , <. c , u >. >.", 2, coK)
    cn = Ctx(p, (ka, (("a e. KEx", EXN("a")), ("b e. KEx", EXN("b")))))
    aK, bK = cn.get("a e. KEx"), cn.get("b e. KEx")
    X3, X4, X5 = node("app", "a", "b"), node("lam", "a", "b"), node("pi", "a", "b")
    BIN = "( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx )" % (X3, X4, X5)
    kb = cn.st("syl2anc", [aK, bK, p.st("kexbin", [], "( ( a e. KEx /\\ b e. KEx ) -> %s )" % BIN)], BIN)
    l3 = zero_case(cn, X3, 3, cn.st("simp1d", [kb], "%s e. KEx" % X3))
    l4 = zero_case(cn, X4, 4, cn.st("simp2d", [kb], "%s e. KEx" % X4))
    EXM = lambda X: "E. m e. _om -. %s" % FIVE(X, "m")
    eb = cn.st("sylib", [cn.get(EXN("b")), p.st("cbvrexvw", [p.st("!cong", [], "( n = m -> ( -. %s <-> -. %s ) )" % (FIVE("b", "n"), FIVE("b", "m")))],
                                                 "( %s <-> %s )" % (EXN("b"), EXM("b")))], EXM("b"))
    c5 = Ctx(p, (cn.t, ("m e. _om", "-. %s" % FIVE("b", "m"))))
    sm = c5.get("m e. _om")
    bs = c5.st("syl", [sm, p.st("kbdsuc", [p.st("vex", [], "a e. _V"), p.st("vex", [], "b e. _V")], "( m e. _om -> %s = %s )" % (BD(X5, "suc m"), BD("b", "m")))],
               "%s = %s" % (BD(X5, "suc m"), BD("b", "m")))
    bi = c5.st("syl", [bs, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (BD(X5, "suc m"), BD("b", "m"), FIVE(X5, "suc m"), FIVE("b", "m")))],
               "( %s <-> %s )" % (FIVE(X5, "suc m"), FIVE("b", "m")))
    n5 = c5.st("mtbird", [c5.get("-. %s" % FIVE("b", "m")), bi], "-. %s" % FIVE(X5, "suc m"))
    ssm = c5.st("syl", [sm, p.st("peano2", [], "( m e. _om -> suc m e. _om )")], "suc m e. _om")
    rs = p.st("rspcev", [p.st("!cong", [], "( n = suc m -> ( -. %s <-> -. %s ) )" % (FIVE(X5, "n"), FIVE(X5, "suc m")))],
              "( ( suc m e. _om /\\ -. %s ) -> %s )" % (FIVE(X5, "suc m"), EXN(X5)))
    ex5 = c5.st("syl2anc", [ssm, n5, rs], EXN(X5))
    r5 = p.st("rexlimdvaa", [ex5], "( %s -> ( %s -> %s ) )" % (cn.H, EXM("b"), EXN(X5)))
    l5 = cn.st("mpd", [eb, r5], EXN(X5))
    lab_bin = cn.st("3jca", [l3, l4, l5], "( %s /\\ %s /\\ %s )" % (EXN(X3), EXN(X4), EXN(X5)))
    ind = kexi_ind(p, ka, EXN, {"bv": lab_bv, "so": lab_so, "co": lab_co, "bin": lab_bin}, A="X")
    p.st("mpan", [p.st("tru", [], "T."), ind], "( X e. KEx -> %s )" % EXN("X"))
    p.done()


def NPIv(X, v):
    return "|^| { %s e. _om | -. %s }" % (v, FIVE(X, v))


def KNPI_C(X, v):
    NP = NPIv(X, v)
    return "( %s e. _om /\\ %s /\\ -. %s )" % (NP, KPS(X, NP), FIVE(X, NP))


def gen_knpiex(name, v):
    p = P(name, "The number of leading binder types of an expression (the least ` n ` whose "
          "body is not a Pi) is a natural number, with Pis before it.")
    Sx = "{ %s e. _om | -. %s }" % (v, FIVE("X", v))
    NP = NPIv("X", v)
    c = Ctx(p, "X e. KEx")
    xK = c.get("X e. KEx")
    ex = c.st("syl", [xK, p.st("knpiw", [], "( X e. KEx -> %s )" % EXN("X"))], EXN("X"))
    if v != "n":
        cb = p.st("cbvrexvw", [p.st("!cong", [], "( n = %s -> ( -. %s <-> -. %s ) )" % (v, FIVE("X", "n"), FIVE("X", v)))],
                  "( %s <-> E. %s e. _om -. %s )" % (EXN("X"), v, FIVE("X", v)))
        ex = c.st("sylib", [ex, cb], "E. %s e. _om -. %s" % (v, FIVE("X", v)))
    ne = c.st("sylibr", [ex,
                         p.st("rabn0", [], "( %s =/= (/) <-> E. %s e. _om -. %s )" % (Sx, v, FIVE("X", v)))], "%s =/= (/)" % Sx)
    son = p.st("sstri", [p.st("ssrab2", [], "%s C_ _om" % Sx), p.st("omsson", [], "_om C_ On")], "%s C_ On" % Sx)
    ins = c.st("syl2anc", [c.st("a1i", [son], "%s C_ On" % Sx), ne, p.st("onint", [], "( ( %s C_ On /\\ %s =/= (/) ) -> %s e. %s )" % (Sx, Sx, NP, Sx))],
               "%s e. %s" % (NP, Sx))
    Sa = "{ a e. _om | -. %s }" % FIVE("X", "a")
    cba = p.st("cbvrabv", [p.st("!cong", [], "( %s = a -> ( -. %s <-> -. %s ) )" % (v, FIVE("X", v), FIVE("X", "a")))], "%s = %s" % (Sx, Sa))
    insa = c.st("eleqtrd", [ins, c.st("a1i", [cba], "%s = %s" % (Sx, Sa))], "%s e. %s" % (NP, Sa))
    er = p.st("elrab", [p.st("!cong", [], "( a = %s -> ( -. %s <-> -. %s ) )" % (NP, FIVE("X", "a"), FIVE("X", NP)))],
              "( %s e. %s <-> ( %s e. _om /\\ -. %s ) )" % (NP, Sa, NP, FIVE("X", NP)))
    i2 = c.st("sylib", [insa, er], "( %s e. _om /\\ -. %s )" % (NP, FIVE("X", NP)))
    npo, nf = c.st("simpld", [i2], "%s e. _om" % NP), c.st("simprd", [i2], "-. %s" % FIVE("X", NP))
    nm = p.st("mpan", [son, p.st("onnmin", [], "( ( %s C_ On /\\ a e. %s ) -> -. a e. %s )" % (Sx, Sx, NP))], "( a e. %s -> -. a e. %s )" % (Sx, NP))
    er2 = p.st("elrab", [p.st("!cong", [], "( %s = a -> ( -. %s <-> -. %s ) )" % (v, FIVE("X", v), FIVE("X", "a")))],
               "( a e. %s <-> ( a e. _om /\\ -. %s ) )" % (Sx, FIVE("X", "a")))

    def pis(c2):
        ch2 = [c.H, c2.H]
        an = c2.get("a e. %s" % NP)
        ao = c2.st("syl2anc", [an, up(p, npo, "%s e. _om" % NP, ch2), p.st("elnn", [], "( ( a e. %s /\\ %s e. _om ) -> a e. _om )" % (NP, NP))], "a e. _om")
        nin = c2.st("mt2d", [an, c2.st("a1i", [nm], "( a e. %s -> -. a e. %s )" % (Sx, NP))], "-. a e. %s" % Sx)
        c3 = Ctx(p, (c2.t, "-. %s" % FIVE("X", "a")))
        ins3 = c3.st("mpbird", [c3.st("jca", [up(p, ao, "a e. _om", [c2.H, c3.H]), c3.get("-. %s" % FIVE("X", "a"))], "( a e. _om /\\ -. %s )" % FIVE("X", "a")),
                                c3.st("a1i", [er2], "( a e. %s <-> ( a e. _om /\\ -. %s ) )" % (Sx, FIVE("X", "a")))], "a e. %s" % Sx)
        imp = p.st("ex", [ins3], "( %s -> ( -. %s -> a e. %s ) )" % (c2.H, FIVE("X", "a"), Sx))
        nn = c2.st("mtod", [nin, imp], "-. -. %s" % FIVE("X", "a"))
        return c2.st("notnotrd", [nn], FIVE("X", "a"))
    kp = ral_intro(p, c, "k", "a", NP, lambda k: FIVE("X", k), pis)
    c.st("3jca", [npo, kp, nf], KNPI_C("X", v))
    p.done()


if __name__ == "__main__":
    gen_knpiw()
    gen_knpiex("knpiex", "n'")
    gen_knpiex("knpiexm", "m'")
    open("k27b.msrc", "w").write("\n".join(kh.L) + "\n")
