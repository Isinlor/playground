#!/usr/bin/env python3
"""Step 4a, semantics of telescopes (k13, lemmas): ` KBd ` , ` KXt ` and ` KCu `
at zero binders, the binder case, and the typing of ` KCu ` : the iterated
lambda over a telescope lies in the telescope's product when its body lies in
the codomain at every value reached.  Writes k13b.msrc."""
import kh
from kh import P
from kind import Ind, Ctx, tstr, node, T as Tac

D1 = "( _om ^m _om )"
D2 = "( LW ^m _om )"
D3 = "( ( LW ^m ( _om ^m _om ) ) ^m _om )"
WD = "( %s X. ( %s X. %s ) )" % (D1, D2, D3)
FD = "( LW ^m %s )" % D2
CD = "( %s X. %s )" % (FD, WD)
OMM = "( ( KLv ` _om ) ^m _om )"
LV = "( KLv ` _om )"
BVi, SOl, COcu = "<. (/) , i >.", "<. 1o , l >.", "<. 2o , <. c , u >. >."
SUFT = {"(/)": "b", "1o": "s", "2o": "c", "3o": "a", "4o": "l", "5o": "f"}
TAGN = {"(/)": 0, "1o": 1, "2o": 2, "3o": 3, "4o": 4, "5o": 5}


def W(S, R, T):
    return "<. %s , <. %s , %s >. >." % (S, R, T)


def KI(e, w):
    return "( ( KI ` %s ) ` %s )" % (e, w)


def vexl(p, v):
    return p.st("vex", [], "%s e. _V" % v)


def tag_of(w):
    return w.split()[1]


def cases(name, desc, ka_t, PH, case_fn, final_A="A"):
    """kexi with PH(w) and case_fn(p, c, w, hyps) giving ( c.H -> PH(w) )"""
    p = P(name, desc)
    ka = tstr(ka_t)
    ind = Ind(p, ka, [], lambda w, v: PH(w))
    out = {}
    for key, w, vs, srt in (("bv", BVi, ["i"], "i e. _om"), ("so", SOl, ["l"], "l e. %s" % LV),
                            ("co", COcu, ["c", "u"], ("c e. _om", "u e. %s" % OMM))):
        c = Ctx(p, (ka_t, srt))
        out[key] = case_fn(p, c, w, [vexl(p, v) for v in vs])
    c = Ctx(p, (ka_t, (("a e. KEx", PH("a")), ("b e. KEx", PH("b")))))
    labs = {op: case_fn(p, c, node(op, "a", "b"), [vexl(p, "a"), vexl(p, "b")]) for op in ("app", "lam", "pi")}
    b = ind.finish_bin(labs)
    return p, ind.run(out["bv"], out["so"], out["co"], b, final_A)


# ------------------------------------------------------------------ KBd at zero
def gen_kbd0():
    PH = lambda w: "( ( KBd ` %s ) ` (/) ) = %s" % (w, w)

    def case(p, c, w, hs):
        alt = "( ( KBd ` b ) ` U. (/) )" if tag_of(w) == "5o" else "(/)"
        e = p.st("kbd%sv" % SUFT[tag_of(w)], hs, "( (/) e. _om -> ( ( KBd ` %s ) ` (/) ) = if ( (/) = (/) , %s , %s ) )" % (w, w, alt))
        e2 = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), e], "( ( KBd ` %s ) ` (/) ) = if ( (/) = (/) , %s , %s )" % (w, w, alt))
        i = p.st("iftrue", [], "( (/) = (/) -> if ( (/) = (/) , %s , %s ) = %s )" % (w, alt, w))
        i2 = p.st("ax-mp", [p.st("eqid", [], "(/) = (/)"), i], "if ( (/) = (/) , %s , %s ) = %s" % (w, alt, w))
        return c.st("a1i", [p.st("eqtri", [e2, i2], PH(w))], PH(w))
    p, r = cases("kbd0", "An expression is its own body after no binders.", "T.", PH, case)
    p.st("mpan", [p.st("tru", [], "T."), r], "( A e. KEx -> %s )" % PH("A"))
    p.done()


# ------------------------------------------------------------------ KXt and KCu at zero
def gen_zero(name, F, dom, val, desc):
    PH = lambda w: "( ( %s ` %s ) ` <. (/) , X >. ) = %s" % (F, w, val)
    ka = "X e. %s" % dom

    def case(p, c, w, hs):
        t = tag_of(w)
        eqs = [l for l in kh_eq_lines(F, t)]
        lem = "%s%sp" % (F.lower(), SUFT[t])
        # the equation at N = (/)
        alt = ALT[F] if t == "5o" else "(/)"
        alt = alt.replace("@B", "b")
        stmt = "( ( (/) e. _om /\\ X e. %s ) -> ( ( %s ` %s ) ` <. (/) , X >. ) = if ( (/) = (/) , %s , %s ) )" % (dom, F, w, val, alt)
        e = p.st(lem, hs, stmt)
        z = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
        e2 = c.st("syl2anc", [z, c.get(ka), e], "( ( %s ` %s ) ` <. (/) , X >. ) = if ( (/) = (/) , %s , %s )" % (F, w, val, alt))
        i = p.st("iftrue", [], "( (/) = (/) -> if ( (/) = (/) , %s , %s ) = %s )" % (val, alt, val))
        i2 = p.st("ax-mp", [p.st("eqid", [], "(/) = (/)"), i], "if ( (/) = (/) , %s , %s ) = %s" % (val, alt, val))
        return c.st("eqtrdi", [e2, i2], PH(w))
    p, r = cases(name, desc, ka, PH, case)
    p.done()


def kh_eq_lines(F, t):
    return []


ALT = {
    "KXt": "U_ y e. ( ( ( KI ` a ) ` X ) i^i LW ) ( ( KXt ` @B ) ` <. U. (/) , <. ( 1st ` X ) , <. ( ( 1st ` ( 2nd ` X ) ) KCons y ) , ( 2nd ` ( 2nd ` X ) ) >. >. >. )",
    "KCu": "LamL y e. ( ( ( KI ` a ) ` ( 2nd ` X ) ) i^i LW ) ( ( KCu ` @B ) ` <. U. (/) , <. ( 1st ` X ) , <. ( 1st ` ( 2nd ` X ) ) , <. ( ( 1st ` ( 2nd ` ( 2nd ` X ) ) ) KCons y ) , ( 2nd ` ( 2nd ` ( 2nd ` X ) ) ) >. >. >. >. )",
}


def gen_kex5():
    INV = lambda w: "( %s = <. 5o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >. /\\ ( ( 1st ` ( 2nd ` %s ) ) e. KEx /\\ ( 2nd ` ( 2nd ` %s ) ) e. KEx ) )" % (w, w, w, w, w)
    PH = lambda w: "( ( 1st ` %s ) = 5o -> %s )" % (w, INV(w))

    def case(p, c, w, hs):
        t = tag_of(w)
        inner = " ".join(w.split()[3:-1])
        def texl(t=t):
            if t in ("(/)", "1o", "2o"):
                return p.st({"(/)": "0ex", "1o": "1oex", "2o": "2oex"}[t], [], "%s e. _V" % t)
            return p.st("elexi", [p.st("%sonn" % t[0], [], "%s e. _om" % t)], "%s e. _V" % t)
        if len(hs) == 1:
            cex = hs[0]
        else:
            cex = p.st("opex", [], "%s e. _V" % inner)
        o1 = p.st("op1st", [texl(), cex],
                  "( 1st ` %s ) = %s" % (w, t))
        if t != "5o":
            ne = p.st("kutag5%d" % TAGN[t], [], "5o =/= %s" % t)
            ne2 = p.st("necomi", [ne], "%s =/= 5o" % t)
            q = p.st("eqeq1i", [o1], "( ( 1st ` %s ) = 5o <-> %s = 5o )" % (w, t))
            n1 = p.st("neii", [ne2], "-. %s = 5o" % t)
            n2 = p.st("mtbir", [n1, q], "-. ( 1st ` %s ) = 5o" % w)
            r = p.st("pm2.21i", [n2], PH(w))
            return c.st("a1i", [r], PH(w))
        o2 = p.st("op2nd", [texl(), cex], "( 2nd ` %s ) = <. a , b >." % w)
        f1 = p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. a , b >. )" % w)
        f2 = p.st("op1st", [vexl(p, "a"), vexl(p, "b")], "( 1st ` <. a , b >. ) = a")
        f3 = p.st("eqtri", [f1, f2], "( 1st ` ( 2nd ` %s ) ) = a" % w)
        g1 = p.st("fveq2i", [o2], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` <. a , b >. )" % w)
        g2 = p.st("op2nd", [vexl(p, "a"), vexl(p, "b")], "( 2nd ` <. a , b >. ) = b")
        g3 = p.st("eqtri", [g1, g2], "( 2nd ` ( 2nd ` %s ) ) = b" % w)
        h1 = p.st("opeq12i", [f3, g3], "<. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. = <. a , b >." % (w, w))
        h2 = p.st("opeq2i", [h1], "<. 5o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >. = %s" % (w, w, w))
        h3 = p.st("eqcomi", [h2], "%s = <. 5o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >." % (w, w, w))
        ka_ = c.st("a1i", [h3], "%s = <. 5o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >." % (w, w, w))
        x1 = p.st("eleq1i", [f3], "( ( 1st ` ( 2nd ` %s ) ) e. KEx <-> a e. KEx )" % w)
        x2 = p.st("eleq1i", [g3], "( ( 2nd ` ( 2nd ` %s ) ) e. KEx <-> b e. KEx )" % w)
        y1 = c.st("sylibr", [c.get("a e. KEx"), x1], "( 1st ` ( 2nd ` %s ) ) e. KEx" % w)
        y2 = c.st("sylibr", [c.get("b e. KEx"), x2], "( 2nd ` ( 2nd ` %s ) ) e. KEx" % w)
        z = c.st("jca", [ka_, c.st("jca", [y1, y2], "( ( 1st ` ( 2nd ` %s ) ) e. KEx /\\ ( 2nd ` ( 2nd ` %s ) ) e. KEx )" % (w, w))], INV(w))
        return c.st("a1d", [z], PH(w))
    p, r = cases("kex5", "An expression whose tag is that of a binder type is one, with its parts expressions.", "T.", PH, case)
    p.st("mpan", [p.st("tru", [], "T."), r], "( A e. KEx -> %s )" % PH("A"))
    p.done()


X5 = "<. 5o , <. A , B >. >."
WSRT = W("S", "R", "T")


def gen_steps():
    # KBd after one more binder
    p = P("kbdsuc", "The body after ` k + 1 ` binders of a binder type.")
    p.lines += ["@hyp kbdsuc.1 |- A e. _V", "@hyp kbdsuc.2 |- B e. _V"]
    c = Ctx(p, "K e. _om")
    e = p.st("kbdfv", ["kbdsuc.1", "kbdsuc.2"], "( suc K e. _om -> ( ( KBd ` %s ) ` suc K ) = if ( suc K = (/) , %s , ( ( KBd ` B ) ` U. suc K ) ) )" % (X5, X5))
    sk = p.st("peano2", [], "( K e. _om -> suc K e. _om )")
    e2 = p.st("syl", [sk, e], "( K e. _om -> ( ( KBd ` %s ) ` suc K ) = if ( suc K = (/) , %s , ( ( KBd ` B ) ` U. suc K ) ) )" % (X5, X5))
    n0 = p.st("peano3", [], "( K e. _om -> suc K =/= (/) )")
    n1 = p.st("neneqd", [n0], "( K e. _om -> -. suc K = (/) )")
    i = p.st("iffalsed", [n1], "( K e. _om -> if ( suc K = (/) , %s , ( ( KBd ` B ) ` U. suc K ) ) = ( ( KBd ` B ) ` U. suc K ) )" % X5)
    u = p.st("kuunisuc", [], "( K e. _om -> U. suc K = K )")
    u2 = p.st("fveq2d", [u], "( K e. _om -> ( ( KBd ` B ) ` U. suc K ) = ( ( KBd ` B ) ` K ) )")
    a = p.st("eqtrd", [e2, i], "( K e. _om -> ( ( KBd ` %s ) ` suc K ) = ( ( KBd ` B ) ` U. suc K ) )" % X5)
    p.st("eqtrd", [a, u2], "( K e. _om -> ( ( KBd ` %s ) ` suc K ) = ( ( KBd ` B ) ` K ) )" % X5)
    p.done()

    for name, F, X, dom, val0, body in (
        ("kxtsuc", "KXt", WSRT, WD, "{ R }",
         "U_ y e. ( %s i^i LW ) ( ( KXt ` B ) ` <. N , %s >. )" % (KI("A", WSRT), W("S", "( R KCons y )", "T"))),
        ("kcusuc", "KCu", "<. F , %s >." % WSRT, CD, "( F ` R )",
         "LamL y e. ( %s i^i LW ) ( ( KCu ` B ) ` <. N , <. F , %s >. >. )" % (KI("A", WSRT), W("S", "( R KCons y )", "T")))):
        p = P(name, "The %s through one more binder." % ("values reached" if F == "KXt" else "iterated lambda"))
        p.lines += ["@hyp %s.1 |- A e. _V" % name, "@hyp %s.2 |- B e. _V" % name]
        H_t = ("N e. _om", ("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3)) if F == "KXt" else \
            ("N e. _om", (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), "F e. %s" % FD))
        c = Ctx(p, H_t)
        # X e. dom
        rt = c.st("opelxpd", [c.get("R e. %s" % D2), c.get("T e. %s" % D3)], "<. R , T >. e. ( %s X. %s )" % (D2, D3))
        w1 = c.st("opelxpd", [c.get("S e. %s" % D1), rt], "%s e. %s" % (WSRT, WD))
        if F == "KCu":
            xin = c.st("opelxpd", [c.get("F e. %s" % FD), w1], "%s e. %s" % (X, CD))
            raw_alt = "LamL y e. ( ( ( KI ` A ) ` ( 2nd ` %s ) ) i^i LW ) ( ( KCu ` B ) ` <. U. suc N , <. ( 1st ` %s ) , <. ( 1st ` ( 2nd ` %s ) ) , <. ( ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) KCons y ) , ( 2nd ` ( 2nd ` ( 2nd ` %s ) ) ) >. >. >. >. )" % (X, X, X, X, X)
            raw0 = "( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) )" % (X, X)
        else:
            xin = w1
            raw_alt = "U_ y e. ( ( ( KI ` A ) ` %s ) i^i LW ) ( ( KXt ` B ) ` <. U. suc N , <. ( 1st ` %s ) , <. ( ( 1st ` ( 2nd ` %s ) ) KCons y ) , ( 2nd ` ( 2nd ` %s ) ) >. >. >. )" % (X, X, X, X)
            raw0 = "{ ( 1st ` ( 2nd ` %s ) ) }" % X
        sn = c.st("syl", [c.get("N e. _om"), p.st("peano2", [], "( N e. _om -> suc N e. _om )")], "suc N e. _om")
        e = p.st("%sfp" % F.lower(), ["%s.1" % name, "%s.2" % name], "( ( suc N e. _om /\\ %s e. %s ) -> ( ( %s ` %s ) ` <. suc N , %s >. ) = if ( suc N = (/) , %s , %s ) )" % (X, dom, F, X5, X, raw0, raw_alt))
        e2 = c.st("syl2anc", [sn, xin, e], "( ( %s ` %s ) ` <. suc N , %s >. ) = if ( suc N = (/) , %s , %s )" % (F, X5, X, raw0, raw_alt))
        n0 = c.st("syl", [c.get("N e. _om"), p.st("peano3", [], "( N e. _om -> suc N =/= (/) )")], "suc N =/= (/)")
        n1 = c.st("neneqd", [n0], "-. suc N = (/)")
        i = c.st("iffalsed", [n1], "if ( suc N = (/) , %s , %s ) = %s" % (raw0, raw_alt, raw_alt))
        cur = c.st("eqtrd", [e2, i], "( ( %s ` %s ) ` <. suc N , %s >. ) = %s" % (F, X5, X, raw_alt))
        curt = raw_alt
        # rewrite projections and U. suc N
        rew = [("U. suc N", "N", c.st("syl", [c.get("N e. _om"), p.st("kuunisuc", [], "( N e. _om -> U. suc N = N )")], "U. suc N = N"))]
        def opg(which, A_, B_, la, lb, A_dom, B_dom):
            rule = "op1stg" if which == 1 else "op2ndg"
            v = A_ if which == 1 else B_
            st = p.st(rule, [], "( ( %s e. %s /\\ %s e. %s ) -> ( %s ` <. %s , %s >. ) = %s )" % (A_, A_dom, B_, B_dom, "1st" if which == 1 else "2nd", A_, B_, v))
            return c.st("syl2anc", [la, lb, st], "( %s ` <. %s , %s >. ) = %s" % ("1st" if which == 1 else "2nd", A_, B_, v))
        RT_ = "<. R , T >."
        sR, sT, sS = c.get("R e. %s" % D2), c.get("T e. %s" % D3), c.get("S e. %s" % D1)
        r1 = opg(1, "R", "T", sR, sT, D2, D3)       # 1st <. R , T >. = R
        r2 = opg(2, "R", "T", sR, sT, D2, D3)       # 2nd <. R , T >. = T
        s1 = opg(1, "S", RT_, sS, rt, D1, "( %s X. %s )" % (D2, D3))  # 1st W = S
        s2 = opg(2, "S", RT_, sS, rt, D1, "( %s X. %s )" % (D2, D3))  # 2nd W = <. R , T >.
        if F == "KCu":
            sF = c.get("F e. %s" % FD)
            f1 = opg(1, "F", WSRT, sF, w1, FD, WD)
            f2 = opg(2, "F", WSRT, sF, w1, FD, WD)
            rew += [("( 1st ` %s )" % X, "F", f1), ("( 2nd ` %s )" % X, WSRT, f2)]
        rew += [("( 2nd ` %s )" % WSRT, RT_, s2), ("( 1st ` %s )" % WSRT, "S", s1),
                ("( 1st ` %s )" % RT_, "R", r1), ("( 2nd ` %s )" % RT_, "T", r2)]
        for old, new, lab in rew:
            while old in curt:
                nxt = curt.replace(old, new)
                cg = p.st("!cong", [], "( %s = %s -> %s = %s )" % (old, new, curt, nxt))
                b = c.st("syl", [lab, cg], "%s = %s" % (curt, nxt))
                cur = c.st("eqtrd", [cur, b], "( ( %s ` %s ) ` <. suc N , %s >. ) = %s" % (F, X5, X, nxt))
                curt = nxt
        assert curt == body, (curt, body)
        p.done()


def KPS(e, N, k="k"):
    return "A. %s e. %s ( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (k, N, e, k)


def HYP(e, N, r):
    return "A. q e. ( ( KXt ` %s ) ` <. %s , %s >. ) ( F ` q ) e. %s" % (e, N, W("S", r, "T"), KI("( ( KBd ` %s ) ` %s )" % (e, N), W("S", "q", "T")))


def CON(e, N, r):
    return "( ( KCu ` %s ) ` <. %s , <. F , %s >. >. ) e. %s" % (e, N, W("S", r, "T"), KI(e, W("S", r, "T")))


def BODY(e, r, N):
    return "( ( %s /\\ %s ) -> %s )" % (KPS(e, N), HYP(e, N, r), CON(e, N, r))


CTX_t = (("S e. %s" % D1, "T e. %s" % D3), "F e. %s" % FD)
CTX = tstr(CTX_t)


def PH(N, e="e", r="r"):
    return "( %s -> A. %s e. KEx A. %s e. %s %s )" % (CTX, e, r, D2, BODY(e, r, N))


def memb(p, c, r):
    """labels: <. r , T >. e. ( D2 X. D3 ), W e. WD, <. F , W >. e. CD"""
    rt = c.st("opelxpd", [c.get("%s e. %s" % (r, D2)) if r == "r" else MEMR[0], c.get("T e. %s" % D3)], "<. %s , T >. e. ( %s X. %s )" % (r, D2, D3))
    return rt


def proj_rewrite(p, c, cur, curt, lhs, rules):
    """rules: list of (old, new, label of ( H -> old = new )); rewrites curt (the RHS of cur: ( H -> lhs = curt ))"""
    for old, new, lab in rules:
        while old in curt:
            nxt = curt.replace(old, new)
            cg = p.st("!cong", [], "( %s = %s -> %s = %s )" % (old, new, curt, nxt))
            b = c.st("syl", [lab, cg], "%s = %s" % (curt, nxt))
            cur = c.st("eqtrd", [cur, b], "%s = %s" % (lhs, nxt))
            curt = nxt
    return cur, curt


def opg(p, c, which, A_, B_, la, lb, A_dom, B_dom):
    rule = "op1stg" if which == 1 else "op2ndg"
    v = A_ if which == 1 else B_
    f = "1st" if which == 1 else "2nd"
    st = p.st(rule, [], "( ( %s e. %s /\\ %s e. %s ) -> ( %s ` <. %s , %s >. ) = %s )" % (A_, A_dom, B_, B_dom, f, A_, B_, v))
    return c.st("syl2anc", [la, lb, st], "( %s ` <. %s , %s >. ) = %s" % (f, A_, B_, v))


def proj_rules(p, c, rlab, r):
    """projection rules for X = <. F , <. S , <. r , T >. >. >."""
    sS, sT, sF = c.get("S e. %s" % D1), c.get("T e. %s" % D3), c.get("F e. %s" % FD)
    RT_ = "<. %s , T >." % r
    WW = W("S", r, "T")
    rt = c.st("opelxpd", [rlab, sT], "%s e. ( %s X. %s )" % (RT_, D2, D3))
    w1 = c.st("opelxpd", [sS, rt], "%s e. %s" % (WW, WD))
    X = "<. F , %s >." % WW
    rules = [("( 1st ` %s )" % X, "F", opg(p, c, 1, "F", WW, sF, w1, FD, WD)),
             ("( 2nd ` %s )" % X, WW, opg(p, c, 2, "F", WW, sF, w1, FD, WD)),
             ("( 2nd ` %s )" % WW, RT_, opg(p, c, 2, "S", RT_, sS, rt, D1, "( %s X. %s )" % (D2, D3))),
             ("( 1st ` %s )" % WW, "S", opg(p, c, 1, "S", RT_, sS, rt, D1, "( %s X. %s )" % (D2, D3))),
             ("( 1st ` %s )" % RT_, r, opg(p, c, 1, r, "T", rlab, sT, D2, D3)),
             ("( 2nd ` %s )" % RT_, "T", opg(p, c, 2, r, "T", rlab, sT, D2, D3))]
    xin = c.st("opelxpd", [sF, w1], "%s e. %s" % (X, CD))
    return rules, w1, xin


def gen_kcutyp():
    p = P("kcutyp", "The iterated lambda of the model over the first ` N ` binders of a telescope lies in its product, when its body lies in the codomain at every value reached.")
    # base case
    B_t = ((CTX_t, ("e e. KEx", "r e. %s" % D2)), (KPS("e", "(/)"), HYP("e", "(/)", "r")))
    c = Ctx(p, B_t)
    rules, w1, xin = proj_rules(p, c, c.get("r e. %s" % D2), "r")
    X = "<. F , %s >." % W("S", "r", "T")
    k0 = p.st("kcu0", [], "( ( %s e. %s /\\ e e. KEx ) -> ( ( KCu ` e ) ` <. (/) , %s >. ) = ( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) ) )" % (X, CD, X, X, X))
    lhs = "( ( KCu ` e ) ` <. (/) , %s >. )" % X
    cur = c.st("syl2anc", [xin, c.get("e e. KEx"), k0], "%s = ( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) )" % (lhs, X, X))
    cur, curt = proj_rewrite(p, c, cur, "( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) )" % (X, X), lhs, rules)
    assert curt == "( F ` r )", curt
    WW = W("S", "r", "T")
    x0 = p.st("kxt0", [], "( ( %s e. %s /\\ e e. KEx ) -> ( ( KXt ` e ) ` <. (/) , %s >. ) = { ( 1st ` ( 2nd ` %s ) ) } )" % (WW, WD, WW, WW))
    lx = "( ( KXt ` e ) ` <. (/) , %s >. )" % WW
    xc = c.st("syl2anc", [w1, c.get("e e. KEx"), x0], "%s = { ( 1st ` ( 2nd ` %s ) ) }" % (lx, WW))
    xc, xt = proj_rewrite(p, c, xc, "{ ( 1st ` ( 2nd ` %s ) ) }" % WW, lx, rules)
    assert xt == "{ r }", xt
    rin = c.st("eleqtrrd", [c.st("a1i", [p.st("snid", [p.st("vex", [], "r e. _V")], "r e. { r }")], "r e. { r }"), xc], "r e. %s" % lx)
    hyp = c.get(HYP("e", "(/)", "r"))
    body0 = "( F ` q ) e. %s" % KI("( ( KBd ` e ) ` (/) )", W("S", "q", "T"))
    body1 = "( F ` r ) e. %s" % KI("( ( KBd ` e ) ` (/) )", WW)
    cg = p.st("!cong", [], "( q = r -> ( %s <-> %s ) )" % (body0, body1))
    rs = p.st("rspcv", [cg], "( r e. %s -> ( %s -> %s ) )" % (lx, HYP("e", "(/)", "r"), body1))
    v1 = c.st("sylc", [rin, hyp, rs], body1)
    kb = c.st("syl", [c.get("e e. KEx"), p.st("kbd0", [], "( e e. KEx -> ( ( KBd ` e ) ` (/) ) = e )")], "( ( KBd ` e ) ` (/) ) = e")
    cg2 = p.st("!cong", [], "( ( ( KBd ` e ) ` (/) ) = e -> ( %s <-> ( F ` r ) e. %s ) )" % (body1, KI("e", WW)))
    v2 = c.st("mpbid", [v1, c.st("syl", [kb, cg2], "( %s <-> ( F ` r ) e. %s )" % (body1, KI("e", WW)))], "( F ` r ) e. %s" % KI("e", WW))
    base = c.st("eqeltrd", [cur, v2], CON("e", "(/)", "r"))
    H0 = tstr((CTX_t, ("e e. KEx", "r e. %s" % D2)))
    b1 = p.st("ex", [base], "( %s -> %s )" % (H0, BODY("e", "r", "(/)")))
    b2 = p.st("ralrimivva", [b1], "( %s -> A. e e. KEx A. r e. %s %s )" % (CTX, D2, BODY("e", "r", "(/)")))
    st4 = kcutyp_step(p)
    fin = finds_close(p, b2, st4)
    p.done()


def trep(s, old, new):
    a, o = s.split(), old.split()
    out, i = [], 0
    while i < len(a):
        if a[i:i + len(o)] == o:
            out.extend(new.split())
            i += len(o)
        else:
            out.append(a[i])
            i += 1
    return " ".join(out)


def rw(p, c, lab, phi, eqlab, old, new):
    """from ( H -> phi ) and ( H -> old = new ) get ( H -> phi[old:=new] )"""
    phi2 = trep(phi, old, new)
    cg = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (old, new, phi, phi2))
    b = c.st("syl", [eqlab, cg], "( %s <-> %s )" % (phi, phi2))
    return c.st("mpbid", [lab, b], phi2), phi2


def eq_sub(p, c, eqlab, old, new, t):
    """( H -> old = new ) gives ( H -> t = t[old:=new] )"""
    t2 = trep(t, old, new)
    cg = p.st("!cong", [], "( %s = %s -> %s = %s )" % (old, new, t, t2))
    return c.st("syl", [eqlab, cg], "%s = %s" % (t, t2)), t2


ADR = {1: "adantr", 2: "ad2antrr", 3: "ad3antrrr", 4: "ad4antr", 5: "ad5antr", 6: "ad6antr", 7: "ad7antr", 8: "ad8antr", 9: "ad9antr", 10: "ad10antr"}


def conj2(H):
    """( X , Y ) for H = ( X /\\ Y ) , else None"""
    t = H.split()
    if t[0] != "(" or t[-1] != ")":
        return None
    depth, cut = 0, []
    for i, x in enumerate(t[1:-1], 1):
        if x in ("(", "<.", "{"):
            depth += 1
        elif x in (")", ">.", "}"):
            depth -= 1
            if depth < 0:
                return None
        elif x == "/\\" and depth == 0:
            cut.append(i)
    if depth != 0 or len(cut) != 1:
        return None
    return " ".join(t[1:cut[0]]), " ".join(t[cut[0] + 1:-1])


def left_depth(A, H):
    """d with H = ( ... ( A /\\ X1 ) ... /\\ Xd ) ( two-place conjunctions ) , 0 for H = A , or None"""
    d = 0
    while H != A:
        sp = conj2(H)
        if sp is None:
            return None
        H, d = sp[0], d + 1
    return d


def up(p, lab, x, chain):
    """( chain[-1] -> x ) from lab : ( chain[0] -> x ) , each context the previous one or a conjunction with it on its
    left spine ( adantr , ad2antrr , ... )"""
    for a, h in zip(chain, chain[1:]):
        d = left_depth(a, h)
        if d == 0:
            continue
        lab = p.st(ADR[d] if d is not None else "adantr", [lab], "( %s -> %s )" % (h, x))
    return lab


def kcutyp_step(p):
    sn = "suc n"
    A1, B1 = "( 1st ` ( 2nd ` e ) )", "( 2nd ` ( 2nd ` e ) )"
    X5 = "<. 5o , <. %s , %s >. >." % (A1, B1)
    WW = W("S", "r", "T")
    RK = "( r KCons y )"
    WK = W("S", RK, "T")
    SRT = "( S e. %s /\\ r e. %s /\\ T e. %s )" % (D1, D2, D3)
    H0_t = (("n e. _om", PH("n", "s", "t")), CTX_t)
    H1_t = (H0_t, ("e e. KEx", "r e. %s" % D2))
    H_t = (H1_t, (KPS("e", sn), HYP("e", sn, "r")))
    c = Ctx(p, H_t)
    sN, sS, sT, sF = c.get("n e. _om"), c.get("S e. %s" % D1), c.get("T e. %s" % D3), c.get("F e. %s" % FD)
    sE, sR = c.get("e e. KEx"), c.get("r e. %s" % D2)
    nnord = p.st("nnord", [], "( n e. _om -> Ord n )")
    ordn = c.st("syl", [sN, nnord], "Ord n")
    z = c.st("syl", [ordn, p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
    kk = "( 1st ` ( ( KBd ` e ) ` k ) ) = 5o"
    kz = trep(kk, "k", "(/)")
    rs = p.st("rspcv", [p.st("!cong", [], "( k = (/) -> ( %s <-> %s ) )" % (kk, kz))],
              "( (/) e. suc n -> ( %s -> %s ) )" % (KPS("e", sn), kz))
    f0 = c.st("sylc", [z, c.get(KPS("e", sn)), rs], kz)
    kb0 = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> ( ( KBd ` e ) ` (/) ) = e )")], "( ( KBd ` e ) ` (/) ) = e")
    f1, _ = rw(p, c, f0, kz, kb0, "( ( KBd ` e ) ` (/) )", "e")
    k5 = p.st("kex5", [], "( e e. KEx -> ( ( 1st ` e ) = 5o -> ( e = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (X5, A1, B1))
    cj = c.st("sylc", [sE, f1, k5], "( e = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (X5, A1, B1))
    eX = c.st("simpld", [cj], "e = %s" % X5)
    bK = c.st("simprrd", [cj], "%s e. KEx" % B1)
    vA = p.st("fvex", [], "%s e. _V" % A1)
    vB = p.st("fvex", [], "%s e. _V" % B1)
    sSRT = c.st("3jca", [sS, sR, sT], SRT)
    a_xt = c.st("jca", [sN, sSRT], "( n e. _om /\\ %s )" % SRT)
    a_cu = c.st("jca", [sN, c.st("jca", [sSRT, sF], "( %s /\\ F e. %s )" % (SRT, FD))],
                "( n e. _om /\\ ( %s /\\ F e. %s ) )" % (SRT, FD))
    DOM = "( %s i^i LW )" % KI(A1, WW)
    Cy = "( ( KCu ` %s ) ` <. n , <. F , %s >. >. )" % (B1, WK)
    By = KI(B1, WK)
    LAM = "LamL y e. %s %s" % (DOM, Cy)
    PI = "PiL y e. %s %s" % (DOM, By)
    # KCu e (suc n) = LamL
    cuX = "( ( KCu ` %s ) ` <. suc n , <. F , %s >. >. )" % (X5, WW)
    cue = "( ( KCu ` e ) ` <. suc n , <. F , %s >. >. )" % WW
    i_cu = p.st("kcusuc", [vA, vB], "( ( n e. _om /\\ ( %s /\\ F e. %s ) ) -> %s = %s )" % (SRT, FD, cuX, LAM))
    cu1 = c.st("syl", [a_cu, i_cu], "%s = %s" % (cuX, LAM))
    cu0 = c.st("syl", [eX, p.st("!cong", [], "( e = %s -> %s = %s )" % (X5, cue, cuX))], "%s = %s" % (cue, cuX))
    cu = c.st("eqtrd", [cu0, cu1], "%s = %s" % (cue, LAM))
    # KI e = PiL
    kiX, kie = KI(X5, WW), KI("e", WW)
    i_ki = p.st("kift", [vA, vB], "( %s -> %s = %s )" % (SRT, kiX, PI))
    ki1 = c.st("syl", [sSRT, i_ki], "%s = %s" % (kiX, PI))
    ki0 = c.st("syl", [eX, p.st("!cong", [], "( e = %s -> %s = %s )" % (X5, kie, kiX))], "%s = %s" % (kie, kiX))
    ki = c.st("eqtrd", [ki0, ki1], "%s = %s" % (kie, PI))
    # KBd e (suc n) = KBd B1 n
    bdX, bde, bdB = "( ( KBd ` %s ) ` suc n )" % X5, "( ( KBd ` e ) ` suc n )", "( ( KBd ` %s ) ` n )" % B1
    kb1 = c.st("syl", [sN, p.st("kbdsuc", [vA, vB], "( n e. _om -> %s = %s )" % (bdX, bdB))], "%s = %s" % (bdX, bdB))
    kb0_ = c.st("syl", [eX, p.st("!cong", [], "( e = %s -> %s = %s )" % (X5, bde, bdX))], "%s = %s" % (bde, bdX))
    kbe = c.st("eqtrd", [kb0_, kb1], "%s = %s" % (bde, bdB))
    # KXt e (suc n) = U_ y ...
    XB = "( ( KXt ` %s ) ` <. n , %s >. )" % (B1, WK)
    IU = "U_ y e. %s %s" % (DOM, XB)
    xtX, xte = "( ( KXt ` %s ) ` <. suc n , %s >. )" % (X5, WW), "( ( KXt ` e ) ` <. suc n , %s >. )" % WW
    i_xt = p.st("kxtsuc", [vA, vB], "( ( n e. _om /\\ %s ) -> %s = %s )" % (SRT, xtX, IU))
    xt1 = c.st("syl", [a_xt, i_xt], "%s = %s" % (xtX, IU))
    xt0 = c.st("syl", [eX, p.st("!cong", [], "( e = %s -> %s = %s )" % (X5, xte, xtX))], "%s = %s" % (xte, xtX))
    xeq = c.st("eqtrd", [xt0, xt1], "%s = %s" % (xte, IU))
    # KPS ( B1 , n ) via a fresh binder j
    cJ = Ctx(p, (H_t, "j e. n"))
    chJ = [c.H, cJ.H]
    jn, nO = cJ.get("j e. n"), cJ.get("n e. _om")
    jom = cJ.st("syl2anc", [jn, nO, p.st("elnn", [], "( ( j e. n /\\ n e. _om ) -> j e. _om )")], "j e. _om")
    ordn2 = cJ.st("syl", [nO, nnord], "Ord n")
    sj = cJ.st("mpbid", [jn, cJ.st("syl", [ordn2, p.st("ordsucelsuc", [], "( Ord n -> ( j e. n <-> suc j e. suc n ) )")],
                                    "( j e. n <-> suc j e. suc n )")], "suc j e. suc n")
    ksj = trep(kk, "k", "suc j")
    rs = p.st("rspcv", [p.st("!cong", [], "( k = suc j -> ( %s <-> %s ) )" % (kk, ksj))],
              "( suc j e. suc n -> ( %s -> %s ) )" % (KPS("e", sn), ksj))
    g0 = cJ.st("sylc", [sj, cJ.get(KPS("e", sn)), rs], ksj)
    g1, ph1 = rw(p, cJ, g0, ksj, up(p, eX, "e = %s" % X5, chJ), "e", X5)
    bdXj, bdBj = "( ( KBd ` %s ) ` suc j )" % X5, "( ( KBd ` %s ) ` j )" % B1
    kbs = cJ.st("syl", [jom, p.st("kbdsuc", [vA, vB], "( j e. _om -> %s = %s )" % (bdXj, bdBj))], "%s = %s" % (bdXj, bdBj))
    g2, ph2 = rw(p, cJ, g1, ph1, kbs, bdXj, bdBj)
    ralj = p.st("ralrimiva", [g2], "( %s -> A. j e. n %s )" % (c.H, ph2))
    pk = trep(ph2, "j", "k")
    cbj = p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( %s <-> %s ) )" % (ph2, pk))],
               "( A. j e. n %s <-> %s )" % (ph2, KPS(B1, "n")))
    kpsB = c.st("sylib", [ralj, cbj], KPS(B1, "n"))
    # inner: fixed y
    c2 = Ctx(p, (H_t, "y e. %s" % DOM))
    ch2 = [c.H, c2.H]
    yD = c2.get("y e. %s" % DOM)
    yL = c2.st("syl", [yD, p.st("elinel2", [], "( y e. %s -> y e. LW )" % DOM)], "y e. LW")
    rk = c2.st("syl2anc", [c2.get("r e. %s" % D2), yL, p.st("kconscl", [], "( ( r e. %s /\\ y e. LW ) -> %s e. %s )" % (D2, RK, D2))],
               "%s e. %s" % (RK, D2))
    # HYP ( B1 , n , r KCons y ) via a fresh binder u
    c4 = Ctx(p, ((H_t, "y e. %s" % DOM), "u e. %s" % XB))
    ch4 = [c.H, c2.H, c4.H]
    ss = p.st("ssiun2", [], "( y e. %s -> %s C_ %s )" % (DOM, XB, IU))
    ssl = c4.st("syl", [c4.get("y e. %s" % DOM), ss], "%s C_ %s" % (XB, IU))
    u1 = c4.st("sseldd", [ssl, c4.get("u e. %s" % XB)], "u e. %s" % IU)
    u2 = c4.st("eleqtrrd", [u1, up(p, xeq, "%s = %s" % (xte, IU), ch4)], "u e. %s" % xte)
    hq = "( F ` q ) e. %s" % KI(bde, W("S", "q", "T"))
    hu = trep(hq, "q", "u")
    rs = p.st("rspcv", [p.st("!cong", [], "( q = u -> ( %s <-> %s ) )" % (hq, hu))],
              "( u e. %s -> ( %s -> %s ) )" % (xte, HYP("e", sn, "r"), hu))
    h0 = c4.st("sylc", [u2, c4.get(HYP("e", sn, "r")), rs], hu)
    h1, phu = rw(p, c4, h0, hu, up(p, kbe, "%s = %s" % (bde, bdB), ch4), bde, bdB)
    ralu = p.st("ralrimiva", [h1], "( %s -> A. u e. %s %s )" % (c2.H, XB, phu))
    phq = trep(phu, "u", "q")
    cbu = p.st("cbvralvw", [p.st("!cong", [], "( u = q -> ( %s <-> %s ) )" % (phu, phq))],
               "( A. u e. %s %s <-> %s )" % (XB, phu, HYP(B1, "n", RK)))
    hypB = c2.st("sylib", [ralu, cbu], HYP(B1, "n", RK))
    # induction hypothesis at ( B1 , r KCons y )
    ALLst = "A. s e. KEx A. t e. %s %s" % (D2, BODY("s", "t", "n"))
    ih = c2.st("mpd", [c2.get(CTX), c2.get(PH("n", "s", "t"))], ALLst)
    r2 = p.st("rspc2v", [p.st("!cong", [], "( s = %s -> ( %s <-> %s ) )" % (B1, BODY("s", "t", "n"), BODY(B1, "t", "n"))),
                         p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (RK, BODY(B1, "t", "n"), BODY(B1, RK, "n")))],
              "( ( %s e. KEx /\\ %s e. %s ) -> ( %s -> %s ) )" % (B1, RK, D2, ALLst, BODY(B1, RK, "n")))
    bd = c2.st("sylc", [c2.st("jca", [up(p, bK, "%s e. KEx" % B1, ch2), rk], "( %s e. KEx /\\ %s e. %s )" % (B1, RK, D2)), ih, r2],
               BODY(B1, RK, "n"))
    cn = c2.st("mpd", [c2.st("jca", [up(p, kpsB, KPS(B1, "n"), ch2), hypB], "( %s /\\ %s )" % (KPS(B1, "n"), HYP(B1, "n", RK))), bd],
               CON(B1, "n", RK))
    assert CON(B1, "n", RK) == "%s e. %s" % (Cy, By)
    ralY = p.st("ralrimiva", [cn], "( %s -> A. y e. %s %s e. %s )" % (c.H, DOM, Cy, By))
    domV = c.st("a1i", [p.st("inex2", [p.st("lwex", [], "LW e. _V")], "%s e. _V" % DOM)], "%s e. _V" % DOM)
    lp = c.st("syl2anc", [domV, ralY, p.st("lamlpi", [], "( ( %s e. _V /\\ A. y e. %s %s e. %s ) -> %s e. %s )" % (DOM, DOM, Cy, By, LAM, PI))],
              "%s e. %s" % (LAM, PI))
    res = c.st("eqeltrd", [cu, lp], "%s e. %s" % (cue, PI))
    res2 = c.st("eleqtrrd", [res, ki], CON("e", sn, "r"))
    H1, H0 = tstr(H1_t), tstr(H0_t)
    s1 = p.st("ex", [res2], "( %s -> %s )" % (H1, BODY("e", "r", sn)))
    s2 = p.st("ralrimivva", [s1], "( %s -> A. e e. KEx A. r e. %s %s )" % (H0, D2, BODY("e", "r", sn)))
    s3 = p.st("ex", [s2], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n", "s", "t"), PH(sn)))
    return p.st("ex", [s3], "( n e. _om -> ( %s -> %s ) )" % (PH("n", "s", "t"), PH(sn)))


def finds_close(p, b2, st4):
    f1 = p.st("!cong", [], "( m = (/) -> ( %s <-> %s ) )" % (PH("m"), PH("(/)")))
    c1 = p.st("!cong", [], "( e = s -> ( %s <-> %s ) )" % (BODY("e", "r", "m"), BODY("s", "r", "m")))
    c2 = p.st("!cong", [], "( r = t -> ( %s <-> %s ) )" % (BODY("s", "r", "m"), BODY("s", "t", "m")))
    cv = p.st("cbvral2vw", [c1, c2], "( A. e e. KEx A. r e. %s %s <-> A. s e. KEx A. t e. %s %s )" % (D2, BODY("e", "r", "m"), D2, BODY("s", "t", "m")))
    cb = p.st("imbi2i", [cv], "( %s <-> %s )" % (PH("m"), PH("m", "s", "t")))
    f2a = p.st("!cong", [], "( m = n -> ( %s <-> %s ) )" % (PH("m", "s", "t"), PH("n", "s", "t")))
    f2 = p.st("bitrid", [cb, f2a], "( m = n -> ( %s <-> %s ) )" % (PH("m"), PH("n", "s", "t")))
    f3 = p.st("!cong", [], "( m = suc n -> ( %s <-> %s ) )" % (PH("m"), PH("suc n")))
    f4 = p.st("!cong", [], "( m = N -> ( %s <-> %s ) )" % (PH("m"), PH("N")))
    return p.st("finds", [f1, f2, f3, f4, b2, st4], "( N e. _om -> %s )" % PH("N"))
    return


if __name__ == "__main__":
    gen_kbd0()
    gen_kex5()
    gen_steps()
    gen_zero("kxt0", "KXt", WD, "{ ( 1st ` ( 2nd ` X ) ) }", "No binders: only the given values are reached.")
    gen_zero("kcu0", "KCu", CD, "( ( 1st ` X ) ` ( 1st ` ( 2nd ` ( 2nd ` X ) ) ) )", "No binders: the iterated lambda is the body.")
    gen_kcutyp()
    open("k13b.msrc", "w").write("\n".join(kh.L) + "\n")
