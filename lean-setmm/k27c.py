#!/usr/bin/env python3
"""Step 4b (k27, the recursor's value), third part: lifting and
instantiating level parameters keep an expression's tag ( kliftfst ,
kinslfst ) and its number of leading binder types ( knpilift ,
knpiinsl ); renaming the bound variable of that number ( knpicbv ,
knpicbvn ).  Writes k27c.msrc."""
import kh
from kh import P
from kind import Ctx, kexi_ind, node
from k13b import KPS, up
from k16a import BD, LIFT, INSL
import ksmoke as S
from k27b import FIVE, NPIv, KNPI_C, gen_knpiex

OMM = "( ( KLv ` _om ) ^m _om )"
LWO = "( LW ^m _om )"
TG = {"app": "3o", "lam": "4o", "pi": "5o"}


def gen_kfst(name, desc, OP, ka, rules):
    """( ( ka /\\ X e. KEx ) -> ( 1st ` OP(X) ) = ( 1st ` X ) ) by cases on X"""
    p = P(name, desc)
    ev = S.Ev(p, None, None)
    PH = lambda w: "( 1st ` %s ) = ( 1st ` %s )" % (OP(w), w)

    def case(c, X, Xv, rule, hyps, rule_stmt_ante, ante_labs):
        """OP(X) = Xv by rule; then 1st of both is the tag"""
        r = p.st(rule, hyps, "( %s -> %s = %s )" % (rule_stmt_ante, OP(X), Xv))
        if len(ante_labs) == 1:
            e = c.st("syl", [ante_labs[0], r], "%s = %s" % (OP(X), Xv))
        else:
            e = c.st("syl2anc", ante_labs + [r], "%s = %s" % (OP(X), Xv))
        tg, rest = S.pair(Xv)
        tg2, rest2 = S.pair(X)
        o1 = p.st("op1st", [ev.isset(tg), ev.isset(rest)], "( 1st ` %s ) = %s" % (Xv, tg))
        o2 = p.st("op1st", [ev.isset(tg2), ev.isset(rest2)], "( 1st ` %s ) = %s" % (X, tg2))
        f = c.st("fveq2d", [e], "( 1st ` %s ) = ( 1st ` %s )" % (OP(X), Xv))
        return c.st("eqtr4d", [c.st("eqtrd", [f, c.st("a1i", [o1], "( 1st ` %s ) = %s" % (Xv, tg))], "( 1st ` %s ) = %s" % (OP(X), tg)),
                               c.st("a1i", [o2], "( 1st ` %s ) = %s" % (X, tg2))], PH(X))
    labs = {}
    cb = Ctx(p, (ka, "i e. _om"))
    labs["bv"] = rules["bv"](p, cb, case, ev)
    cs = Ctx(p, (ka, "l e. ( KLv ` _om )"))
    labs["so"] = rules["so"](p, cs, case, ev)
    cc = Ctx(p, (ka, ("c e. _om", "u e. %s" % OMM)))
    labs["co"] = rules["co"](p, cc, case, ev)
    cn = Ctx(p, (ka, (("a e. KEx", PH("a")), ("b e. KEx", PH("b")))))
    ls = [rules["bin"](p, cn, case, ev, op) for op in ("app", "lam", "pi")]
    labs["bin"] = cn.st("3jca", ls, "( %s /\\ %s /\\ %s )" % tuple(PH(node(op, "a", "b")) for op in ("app", "lam", "pi")))
    kexi_ind(p, ka, PH, labs, A="X")
    p.done()


def lift_rules():
    LIFTo = lambda X: LIFT(X, "L", "C")
    PRE = "( L e. _om /\\ C e. _om )"

    def bv(p, c, case, ev):
        Xv = "<. (/) , if ( i e. C , i , ( L +o i ) ) >."
        return case(c, "<. (/) , i >.", Xv, "kliftbp", [p.st("vex", [], "i e. _V")], PRE, [c.get(PRE)])

    def so(p, c, case, ev):
        return case(c, "<. 1o , l >.", "<. 1o , l >.", "kliftsp", [p.st("vex", [], "l e. _V")], PRE, [c.get(PRE)])

    def co(p, c, case, ev):
        X = "<. 2o , <. c , u >. >."
        return case(c, X, X, "kliftcp", [p.st("vex", [], "c e. _V"), p.st("vex", [], "u e. _V")], PRE, [c.get(PRE)])

    def bin_(p, c, case, ev, op):
        X = node(op, "a", "b")
        K2 = "<. L , suc C >." if op != "app" else "<. L , C >."
        Xv = "<. %s , <. %s , %s >. >." % (TG[op], LIFT("a", "L", "C"), "( ( KLift ` b ) ` %s )" % K2)
        rule = {"app": "kliftap", "lam": "kliftlp", "pi": "kliftfp"}[op]
        return case(c, X, Xv, rule, [p.st("vex", [], "a e. _V"), p.st("vex", [], "b e. _V")], PRE, [c.get(PRE)])
    return LIFTo, PRE, dict(bv=bv, so=so, co=co, bin=bin_)


def insl_rules():
    INSLo = lambda X: INSL(X, "U")
    PRE = "U e. %s" % LWO

    def bv(p, c, case, ev):
        return case(c, "<. (/) , i >.", "<. (/) , i >.", "kinslbv", [p.st("vex", [], "i e. _V")], PRE, [c.get(PRE)])

    def so(p, c, case, ev):
        Xv = "<. 1o , ( ( KInL ` l ) ` U ) >."
        return case(c, "<. 1o , l >.", Xv, "kinslsv", [p.st("vex", [], "l e. _V")], PRE, [c.get(PRE)])

    def co(p, c, case, ev):
        X = "<. 2o , <. c , u >. >."
        Xv = "<. 2o , <. c , ( j e. _om |-> ( ( KInL ` ( u ` j ) ) ` U ) ) >. >."
        return case(c, X, Xv, "kinslcv", [p.st("vex", [], "c e. _V"), p.st("vex", [], "u e. _V")], PRE, [c.get(PRE)])

    def bin_(p, c, case, ev, op):
        X = node(op, "a", "b")
        Xv = "<. %s , <. %s , %s >. >." % (TG[op], INSL("a", "U"), INSL("b", "U"))
        rule = {"app": "kinslav", "lam": "kinsllv", "pi": "kinslfv"}[op]
        return case(c, X, Xv, rule, [p.st("vex", [], "a e. _V"), p.st("vex", [], "b e. _V")], PRE, [c.get(PRE)])
    return INSLo, PRE, dict(bv=bv, so=so, co=co, bin=bin_)


def gen_knpiop(name, desc, OP, PRE_t, kdm, kdm_pre, kbd_out, fst):
    """npi_n(OP(X)) = npi_n(X)"""
    p = P(name, desc)
    NP = NPIv("X", "m'")
    c = Ctx(p, ("X e. KEx", PRE_t))
    xK = c.get("X e. KEx")
    kn = c.st("syl", [xK, p.st("knpiexm", [], "( X e. KEx -> %s )" % KNPI_C("X", "m'"))], KNPI_C("X", "m'"))
    npo, kps, nf = c.st("simp1d", [kn], "%s e. _om" % NP), c.st("simp2d", [kn], KPS("X", NP)), c.st("simp3d", [kn], "-. %s" % FIVE("X", NP))
    OX = OP("X")
    H3 = "( X e. KEx /\\ %s e. _om /\\ %s )" % (NP, KPS("X", NP))
    h3 = c.st("3jca", [xK, npo, kps], H3)
    out = kdm(NP)
    km = c.st("syl2anc", [h3, kdm_pre[0](c), p.st(kdm_pre[2], [], "( ( %s /\\ %s ) -> %s )" % (H3, kdm_pre[1], out))], out)
    kpo = c.st("simp2d", [km], KPS(OX, NP))
    kb = kbd_out(NP)
    bdo = c.st("simprd", [c.st("simp3d", [km], kb[0])], kb[1])
    bx = c.st("syl3anc", [xK, npo, kps, p.st("kbdex", [], "( ( X e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (NP, KPS("X", NP), BD("X", NP)))], "%s e. KEx" % BD("X", NP))
    f1 = fst(p, c, bx, npo, NP)
    t1 = c.st("eqtrd", [c.st("fveq2d", [bdo], "( 1st ` %s ) = ( 1st ` %s )" % (BD(OX, NP), kb[2])), f1], "( 1st ` %s ) = ( 1st ` %s )" % (BD(OX, NP), BD("X", NP)))
    bi = c.st("syl", [t1, p.st("!cong", [], "( ( 1st ` %s ) = ( 1st ` %s ) -> ( %s <-> %s ) )" % (BD(OX, NP), BD("X", NP), FIVE(OX, NP), FIVE("X", NP)))],
              "( %s <-> %s )" % (FIVE(OX, NP), FIVE("X", NP)))
    nf2 = c.st("mtbird", [nf, bi], "-. %s" % FIVE(OX, NP))
    v1 = c.st("syl3anc", [npo, nf2, kpo, p.st("knpival", [], "( ( %s e. _om /\\ -. %s /\\ %s ) -> %s = %s )" % (NP, FIVE(OX, NP), KPS(OX, NP), NPIv(OX, "n"), NP))],
              "%s = %s" % (NPIv(OX, "n"), NP))
    c.st("eqtrdi", [v1, p.st("knpicbv", [], "%s = %s" % (NP, NPIv("X", "n")))], "%s = %s" % (NPIv(OX, "n"), NPIv("X", "n")))
    p.done()


def gen_knpicbv(name, v):
    p = P(name, "Renaming the bound variable of the number of leading binder types.")
    cb = p.st("cbvrabv", [p.st("!cong", [], "( %s = n -> ( -. %s <-> -. %s ) )" % (v, FIVE("X", v), FIVE("X", "n")))],
              "{ %s e. _om | -. %s } = { n e. _om | -. %s }" % (v, FIVE("X", v), FIVE("X", "n")))
    p.st("inteqi", [cb], "%s = %s" % (NPIv("X", v), NPIv("X", "n")))
    p.done()


def kdm_lift(N):
    LX = LIFT("X", "L", "C")
    return "( %s e. KEx /\\ %s /\\ ( A. k e. %s ( 1st ` ( 2nd ` %s ) ) = %s /\\ %s = %s ) )" % (
        LX, KPS(LX, N), N, BD(LX, "k"), LIFT("( 1st ` ( 2nd ` %s ) )" % BD("X", "k"), "L", "( C +o k )"), BD(LX, N), LIFT(BD("X", N), "L", "( C +o %s )" % N))


def kbd_lift(N):
    LX = LIFT("X", "L", "C")
    a = "( A. k e. %s ( 1st ` ( 2nd ` %s ) ) = %s /\\ %s = %s )" % (N, BD(LX, "k"), LIFT("( 1st ` ( 2nd ` %s ) )" % BD("X", "k"), "L", "( C +o k )"), BD(LX, N), LIFT(BD("X", N), "L", "( C +o %s )" % N))
    return a, "%s = %s" % (BD(LX, N), LIFT(BD("X", N), "L", "( C +o %s )" % N)), LIFT(BD("X", N), "L", "( C +o %s )" % N)


def fst_lift(p, c, bx, npo, N):
    co = c.st("syl2anc", [c.get("C e. _om"), npo, p.st("nnacl", [], "( ( C e. _om /\\ %s e. _om ) -> ( C +o %s ) e. _om )" % (N, N))], "( C +o %s ) e. _om" % N)
    Z = BD("X", N)
    h = c.st("jca", [c.get("L e. _om"), co], "( L e. _om /\\ ( C +o %s ) e. _om )" % N)
    k = p.st("kliftfst", [], "( ( ( L e. _om /\\ ( C +o %s ) e. _om ) /\\ %s e. KEx ) -> ( 1st ` %s ) = ( 1st ` %s ) )" % (N, Z, LIFT(Z, "L", "( C +o %s )" % N), Z))
    return c.st("syl2anc", [h, bx, k], "( 1st ` %s ) = ( 1st ` %s )" % (LIFT(Z, "L", "( C +o %s )" % N), Z))


def kdm_insl(N):
    IX = INSL("X", "U")
    return "( %s e. KEx /\\ %s /\\ ( A. k e. %s ( 1st ` ( 2nd ` %s ) ) = %s /\\ %s = %s ) )" % (
        IX, KPS(IX, N), N, BD(IX, "k"), INSL("( 1st ` ( 2nd ` %s ) )" % BD("X", "k"), "U"), BD(IX, N), INSL(BD("X", N), "U"))


def kbd_insl(N):
    IX = INSL("X", "U")
    a = "( A. k e. %s ( 1st ` ( 2nd ` %s ) ) = %s /\\ %s = %s )" % (N, BD(IX, "k"), INSL("( 1st ` ( 2nd ` %s ) )" % BD("X", "k"), "U"), BD(IX, N), INSL(BD("X", N), "U"))
    return a, "%s = %s" % (BD(IX, N), INSL(BD("X", N), "U")), INSL(BD("X", N), "U")


def fst_insl(p, c, bx, npo, N):
    Z = BD("X", N)
    ul = c.st("syl", [c.get("U e. %s" % OMM), p.st("sseli", [p.st("kulvmap", [], "%s C_ %s" % (OMM, LWO))], "( U e. %s -> U e. %s )" % (OMM, LWO))], "U e. %s" % LWO)
    k = p.st("kinslfst", [], "( ( U e. %s /\\ %s e. KEx ) -> ( 1st ` %s ) = ( 1st ` %s ) )" % (LWO, Z, INSL(Z, "U"), Z))
    return c.st("syl2anc", [ul, bx, k], "( 1st ` %s ) = ( 1st ` %s )" % (INSL(Z, "U"), Z))


if __name__ == "__main__":
    gen_knpiex("knpiexn", "n")
    LIFTo, PREl, rl = lift_rules()
    gen_kfst("kliftfst", "Lifting keeps an expression's tag.", LIFTo, PREl, rl)
    INSLo, PREi, ri = insl_rules()
    gen_kfst("kinslfst", "Instantiating level parameters keeps an expression's tag.", INSLo, PREi, ri)
    gen_knpicbv("knpicbv", "m'")
    gen_knpicbv("knpicbvn", "n'")
    gen_knpiop("knpilift", "Lifting keeps the number of leading binder types.", LIFTo, ("L e. _om", "C e. _om"), kdm_lift,
               (lambda c: c.get("( L e. _om /\\ C e. _om )"), "( L e. _om /\\ C e. _om )", "kdmlift"), kbd_lift, fst_lift)
    gen_knpiop("knpiinsl", "Instantiating level parameters keeps the number of leading binder types.", INSLo, "U e. %s" % OMM, kdm_insl,
               (lambda c: c.get("U e. %s" % OMM), "U e. %s" % OMM, "kdminsl"), kbd_insl, fst_insl)
    open("k27c.msrc", "w").write("\n".join(kh.L) + "\n")
