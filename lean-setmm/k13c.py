#!/usr/bin/env python3
"""Step 4a, semantics of telescopes (k13, second part): ` KRc ` and ` KPl `
at zero and through one binder, the shift of reached valuations, the
composition of ` KXt ` along ` m + n ` binders, iterated application ` KAw `
and its value on ` KCu ` and on elements of products, the value of ` KBa `
spines, the tuples ` KTu ` and the application ` KAt ` to a tuple.  The
inductions over the number of binders generalize over the expression and
the starting valuation (class ` TInd `).  Writes k13c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import (D1, D2, D3, WD, FD, CD, W, KI, KPS, trep, rw, eq_sub, up, cases, tag_of, SUFT, vexl, ALT,
                  gen_zero)

ALT["KRc"] = "<. 5o , <. a , ( ( KRc ` @B ) ` <. U. (/) , X >. ) >. >."


def XT(e, N, r):
    return "( ( KXt ` %s ) ` <. %s , %s >. )" % (e, N, W("S", r, "T"))


def CU(e, N, F, r):
    return "( ( KCu ` %s ) ` <. %s , <. %s , %s >. >. )" % (e, N, F, W("S", r, "T"))


def AW(v, n, r):
    return "( KAw ` <. %s , <. %s , %s >. >. )" % (v, n, r)


X5g = "<. 5o , <. A , B >. >."


# ------------------------------------------------------------------ KRc, KPl at zero and through a binder
def gen_kpl0():
    PH = lambda w: "( ( KPl ` %s ) ` (/) ) = %s" % (w, w)

    def case(p, c, w, hs):
        t = tag_of(w)
        alt = "<. 4o , <. a , ( ( KPl ` b ) ` U. (/) ) >. >." if t == "5o" else "(/)"
        e = p.st("kpl%sv" % SUFT[t], hs, "( (/) e. _om -> ( ( KPl ` %s ) ` (/) ) = if ( (/) = (/) , %s , %s ) )" % (w, w, alt))
        e2 = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), e], "( ( KPl ` %s ) ` (/) ) = if ( (/) = (/) , %s , %s )" % (w, w, alt))
        i = p.st("iftrue", [], "( (/) = (/) -> if ( (/) = (/) , %s , %s ) = %s )" % (w, alt, w))
        i2 = p.st("ax-mp", [p.st("eqid", [], "(/) = (/)"), i], "if ( (/) = (/) , %s , %s ) = %s" % (w, alt, w))
        return c.st("a1i", [p.st("eqtri", [e2, i2], PH(w))], PH(w))
    p, r = cases("kpl0", "No binders turned into lambdas: the expression itself.", "T.", PH, case)
    p.st("mpan", [p.st("tru", [], "T."), r], "( A e. KEx -> %s )" % PH("A"))
    p.done()


def gen_sucs():
    # KRc through one more binder
    p = P("krcsuc", "Replacing the body after ` k + 1 ` binders of a binder type.")
    p.lines += ["@hyp krcsuc.1 |- A e. _V", "@hyp krcsuc.2 |- B e. _V"]
    c = Ctx(p, ("K e. _om", "X e. LW"))
    alt = "<. 5o , <. A , ( ( KRc ` B ) ` <. U. suc K , X >. ) >. >."
    e = p.st("krcfp", ["krcsuc.1", "krcsuc.2"], "( ( suc K e. _om /\\ X e. LW ) -> ( ( KRc ` %s ) ` <. suc K , X >. ) = if ( suc K = (/) , X , %s ) )" % (X5g, alt))
    sk = c.st("syl", [c.get("K e. _om"), p.st("peano2", [], "( K e. _om -> suc K e. _om )")], "suc K e. _om")
    e2 = c.st("syl2anc", [sk, c.get("X e. LW"), e], "( ( KRc ` %s ) ` <. suc K , X >. ) = if ( suc K = (/) , X , %s )" % (X5g, alt))
    n0 = c.st("syl", [c.get("K e. _om"), p.st("peano3", [], "( K e. _om -> suc K =/= (/) )")], "suc K =/= (/)")
    i = c.st("iffalsed", [c.st("neneqd", [n0], "-. suc K = (/)")], "if ( suc K = (/) , X , %s ) = %s" % (alt, alt))
    a = c.st("eqtrd", [e2, i], "( ( KRc ` %s ) ` <. suc K , X >. ) = %s" % (X5g, alt))
    u = c.st("syl", [c.get("K e. _om"), p.st("kuunisuc", [], "( K e. _om -> U. suc K = K )")], "U. suc K = K")
    b, t = eq_sub(p, c, u, "U. suc K", "K", alt)
    c.st("eqtrd", [a, b], "( ( KRc ` %s ) ` <. suc K , X >. ) = %s" % (X5g, t))
    p.done()
    # KPl through one more binder
    p = P("kplsuc", "Turning ` k + 1 ` binders of a binder type into lambdas.")
    p.lines += ["@hyp kplsuc.1 |- A e. _V", "@hyp kplsuc.2 |- B e. _V"]
    c = Ctx(p, "K e. _om")
    alt = "<. 4o , <. A , ( ( KPl ` B ) ` U. suc K ) >. >."
    e = p.st("kplfv", ["kplsuc.1", "kplsuc.2"], "( suc K e. _om -> ( ( KPl ` %s ) ` suc K ) = if ( suc K = (/) , %s , %s ) )" % (X5g, X5g, alt))
    sk = p.st("peano2", [], "( K e. _om -> suc K e. _om )")
    e2 = p.st("syl", [sk, e], "( K e. _om -> ( ( KPl ` %s ) ` suc K ) = if ( suc K = (/) , %s , %s ) )" % (X5g, X5g, alt))
    n0 = p.st("peano3", [], "( K e. _om -> suc K =/= (/) )")
    i = p.st("iffalsed", [p.st("neneqd", [n0], "( K e. _om -> -. suc K = (/) )")], "( K e. _om -> if ( suc K = (/) , %s , %s ) = %s )" % (X5g, alt, alt))
    a = p.st("eqtrd", [e2, i], "( K e. _om -> ( ( KPl ` %s ) ` suc K ) = %s )" % (X5g, alt))
    u = p.st("kuunisuc", [], "( K e. _om -> U. suc K = K )")
    b, t = eq_sub(p, c, u, "U. suc K", "K", alt)
    p.st("eqtrd", [a, b], "( K e. _om -> ( ( KPl ` %s ) ` suc K ) = %s )" % (X5g, t))
    p.done()


# ------------------------------------------------------------------ arithmetic
def gen_arith():
    p = P("nnsucadd", "Moving a successor across a sum of natural numbers.")
    c = Ctx(p, ("N e. _om", "V e. _om"))
    sN, sV = c.get("N e. _om"), c.get("V e. _om")
    sn = c.st("syl", [sN, p.st("peano2", [], "( N e. _om -> suc N e. _om )")], "suc N e. _om")
    a = c.st("syl2anc", [sn, sV, p.st("nnacom", [], "( ( suc N e. _om /\\ V e. _om ) -> ( suc N +o V ) = ( V +o suc N ) )")], "( suc N +o V ) = ( V +o suc N )")
    b = c.st("syl2anc", [sV, sN, p.st("nnasuc", [], "( ( V e. _om /\\ N e. _om ) -> ( V +o suc N ) = suc ( V +o N ) )")], "( V +o suc N ) = suc ( V +o N )")
    cc = c.st("syl2anc", [sV, sN, p.st("nnacom", [], "( ( V e. _om /\\ N e. _om ) -> ( V +o N ) = ( N +o V ) )")], "( V +o N ) = ( N +o V )")
    d = c.st("suceqd", [cc], "suc ( V +o N ) = suc ( N +o V )")
    f = c.st("syl2anc", [sN, sV, p.st("nnasuc", [], "( ( N e. _om /\\ V e. _om ) -> ( N +o suc V ) = suc ( N +o V ) )")], "( N +o suc V ) = suc ( N +o V )")
    g = c.st("eqtrd", [a, b], "( suc N +o V ) = suc ( V +o N )")
    h = c.st("eqtrd", [g, d], "( suc N +o V ) = suc ( N +o V )")
    c.st("eqtr4d", [h, f], "( suc N +o V ) = ( N +o suc V )")
    p.done()
    p = P("nnsucadd2", "A successor on the left of a sum of natural numbers.")
    c = Ctx(p, ("N e. _om", "V e. _om"))
    sN, sV = c.get("N e. _om"), c.get("V e. _om")
    a = c.st("syl2anc", [sN, sV, p.st("nnsucadd", [], "( ( N e. _om /\\ V e. _om ) -> ( suc N +o V ) = ( N +o suc V ) )")], "( suc N +o V ) = ( N +o suc V )")
    b = c.st("syl2anc", [sN, sV, p.st("nnasuc", [], "( ( N e. _om /\\ V e. _om ) -> ( N +o suc V ) = suc ( N +o V ) )")], "( N +o suc V ) = suc ( N +o V )")
    c.st("eqtrd", [a, b], "( suc N +o V ) = suc ( N +o V )")
    p.done()


# ------------------------------------------------------------------ valuations
def wmem(p, c, R, Rlab):
    """( H -> <. R , T >. e. ( D2 X. D3 ) ) and ( H -> W(S,R,T) e. WD )"""
    sS, sT = c.get("S e. %s" % D1), c.get("T e. %s" % D3)
    rt = c.st("opelxpd", [Rlab, sT], "<. %s , T >. e. ( %s X. %s )" % (R, D2, D3))
    w1 = c.st("opelxpd", [sS, rt], "%s e. %s" % (W("S", R, "T"), WD))
    return rt, w1


def opg(p, c, which, A_, B_, la, lb, A_dom, B_dom):
    rule = "op1stg" if which == 1 else "op2ndg"
    v = A_ if which == 1 else B_
    f = "1st" if which == 1 else "2nd"
    st = p.st(rule, [], "( ( %s e. %s /\\ %s e. %s ) -> ( %s ` <. %s , %s >. ) = %s )" % (A_, A_dom, B_, B_dom, f, A_, B_, v))
    return c.st("syl2anc", [la, lb, st], "( %s ` <. %s , %s >. ) = %s" % (f, A_, B_, v))


def wrules(p, c, R, Rlab, F=None, Flab=None):
    """projection rewrite rules for W(S,R,T) (and <. F , W >. if F given)"""
    sS, sT = c.get("S e. %s" % D1), c.get("T e. %s" % D3)
    rt, w1 = wmem(p, c, R, Rlab)
    RT_ = "<. %s , T >." % R
    WW = W("S", R, "T")
    rules = []
    if F is not None:
        sF = Flab or c.get("%s e. %s" % (F, FD))
        X = "<. %s , %s >." % (F, WW)
        rules += [("( 1st ` %s )" % X, F, opg(p, c, 1, F, WW, sF, w1, FD, WD)),
                  ("( 2nd ` %s )" % X, WW, opg(p, c, 2, F, WW, sF, w1, FD, WD))]
    rules += [("( 2nd ` %s )" % WW, RT_, opg(p, c, 2, "S", RT_, sS, rt, D1, "( %s X. %s )" % (D2, D3))),
              ("( 1st ` %s )" % WW, "S", opg(p, c, 1, "S", RT_, sS, rt, D1, "( %s X. %s )" % (D2, D3))),
              ("( 1st ` %s )" % RT_, R, opg(p, c, 1, R, "T", Rlab, sT, D2, D3)),
              ("( 2nd ` %s )" % RT_, "T", opg(p, c, 2, R, "T", Rlab, sT, D2, D3))]
    return rules, w1


def rewrite(p, c, cur, lhs, curt, rules):
    for old, new, lab in rules:
        while old in curt:
            nxt = curt.replace(old, new)
            cg = p.st("!cong", [], "( %s = %s -> %s = %s )" % (old, new, curt, nxt))
            b = c.st("syl", [lab, cg], "%s = %s" % (curt, nxt))
            cur = c.st("eqtrd", [cur, b], "%s = %s" % (lhs, nxt))
            curt = nxt
    return cur, curt


def xt0(p, c, e, elab, R, Rlab):
    """( H -> KXt(e)(<. (/) , W >.) = { R } )"""
    rules, w1 = wrules(p, c, R, Rlab)
    WW = W("S", R, "T")
    x0 = p.st("kxt0", [], "( ( %s e. %s /\\ %s e. KEx ) -> ( ( KXt ` %s ) ` <. (/) , %s >. ) = { ( 1st ` ( 2nd ` %s ) ) } )" % (WW, WD, e, e, WW, WW))
    lx = XT(e, "(/)", R)
    xc = c.st("syl2anc", [w1, elab, x0], "%s = { ( 1st ` ( 2nd ` %s ) ) }" % (lx, WW))
    xc, xt = rewrite(p, c, xc, lx, "{ ( 1st ` ( 2nd ` %s ) ) }" % WW, rules)
    assert xt == "{ %s }" % R
    return xc


def cu0(p, c, e, elab, F, R, Rlab, Flab=None):
    """( H -> KCu(e)(<. (/) , <. F , W >. >.) = ( F ` R ) )"""
    rules, w1 = wrules(p, c, R, Rlab, F, Flab)
    X = "<. %s , %s >." % (F, W("S", R, "T"))
    xin = c.st("opelxpd", [Flab or c.get("%s e. %s" % (F, FD)), w1], "%s e. %s" % (X, CD))
    k0 = p.st("kcu0", [], "( ( %s e. %s /\\ %s e. KEx ) -> ( ( KCu ` %s ) ` <. (/) , %s >. ) = ( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) ) )" % (X, CD, e, e, X, X, X))
    lhs = CU(e, "(/)", F, R)
    cur = c.st("syl2anc", [xin, elab, k0], "%s = ( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) )" % (lhs, X, X))
    cur, curt = rewrite(p, c, cur, lhs, "( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) )" % (X, X), rules)
    assert curt == "( %s ` %s )" % (F, R), curt
    return cur


# ------------------------------------------------------------------ induction framework
class TInd:
    """Induction on ` N ` generalized over ` e e. KEx ` and ` r e. D2 ` :
    PH(N) = ( CTX -> A. e e. KEx A. r e. D2 ( ante(e,r,N) -> concl(e,r,N) ) )."""

    def __init__(self, p, ctx_t, ante_t, concl, vs=("e", "r"), ivs=("s", "t"), doms=("KEx", D2)):
        self.p, self.ctx_t, self.ante_t, self.concl = p, ctx_t, ante_t, concl
        self.CTX = tstr(ctx_t) if ctx_t is not None else None
        self.vs, self.ivs, self.doms = vs, ivs, doms

    def body(self, e, r, N):
        a = self.ante_t(e, r, N)
        if a is None:
            return self.concl(e, r, N)
        return "( %s -> %s )" % (tstr(a), self.concl(e, r, N))

    def ALL(self, N, e, r):
        return "A. %s e. %s A. %s e. %s %s" % (e, self.doms[0], r, self.doms[1], self.body(e, r, N))

    def PH(self, N, e=None, r=None):
        e, r = e or self.vs[0], r or self.vs[1]
        if self.ctx_t is None:
            return self.ALL(N, e, r)
        return "( %s -> %s )" % (self.CTX, self.ALL(N, e, r))

    def mems(self):
        (e, r), (de, dr) = self.vs, self.doms
        return ("%s e. %s" % (e, de), "%s e. %s" % (r, dr))

    def base_ctx(self):
        e, r = self.vs
        self.B0_t = (self.ctx_t, self.mems()) if self.ctx_t is not None else self.mems()
        a = self.ante_t(e, r, "(/)")
        return Ctx(self.p, (self.B0_t, a)) if a is not None else Ctx(self.p, self.B0_t)

    def base_close(self, lab):
        p = self.p
        e, r = self.vs
        H0 = tstr(self.B0_t)
        b1 = p.st("ex", [lab], "( %s -> %s )" % (H0, self.body(e, r, "(/)"))) if self.ante_t(e, r, "(/)") is not None else lab
        if self.ctx_t is None:
            return p.st("rgen2", [b1], self.ALL("(/)", e, r))
        return p.st("ralrimivva", [b1], "( %s -> %s )" % (self.CTX, self.ALL("(/)", e, r)))

    def step_ctx(self):
        e, r = self.vs
        s, t = self.ivs
        self.H0_t = (("n e. _om", self.PH("n", s, t)), self.ctx_t) if self.ctx_t is not None else ("n e. _om", self.PH("n", s, t))
        self.H1_t = (self.H0_t, self.mems())
        a = self.ante_t(e, r, "suc n")
        return Ctx(self.p, (self.H1_t, a)) if a is not None else Ctx(self.p, self.H1_t)

    def step_close(self, lab):
        p = self.p
        e, r = self.vs
        s, t = self.ivs
        sn = "suc n"
        H1, H0 = tstr(self.H1_t), tstr(self.H0_t)
        s1 = p.st("ex", [lab], "( %s -> %s )" % (H1, self.body(e, r, sn))) if self.ante_t(e, r, sn) is not None else lab
        s2 = p.st("ralrimivva", [s1], "( %s -> %s )" % (H0, self.ALL(sn, e, r)))
        if self.ctx_t is None:
            return p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (self.PH("n", s, t), self.PH(sn)))
        s3 = p.st("ex", [s2], "( ( n e. _om /\\ %s ) -> %s )" % (self.PH("n", s, t), self.PH(sn)))
        return p.st("ex", [s3], "( n e. _om -> ( %s -> %s ) )" % (self.PH("n", s, t), self.PH(sn)))

    def finish(self, b2, st4, N="N"):
        p, B, PH = self.p, self.body, self.PH
        (e, r), (s, t), (de, dr) = self.vs, self.ivs, self.doms
        f1 = p.st("!cong", [], "( m = (/) -> ( %s <-> %s ) )" % (PH("m"), PH("(/)")))
        c1 = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (e, s, B(e, r, "m"), B(s, r, "m")))
        c2 = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (r, t, B(s, r, "m"), B(s, t, "m")))
        cv = p.st("cbvral2vw", [c1, c2], "( %s <-> %s )" % (self.ALL("m", e, r), self.ALL("m", s, t)))
        cb = p.st("imbi2i", [cv], "( %s <-> %s )" % (PH("m"), PH("m", s, t))) if self.ctx_t is not None else cv
        f2a = p.st("!cong", [], "( m = n -> ( %s <-> %s ) )" % (PH("m", s, t), PH("n", s, t)))
        f2 = p.st("bitrid", [cb, f2a], "( m = n -> ( %s <-> %s ) )" % (PH("m"), PH("n", s, t)))
        f3 = p.st("!cong", [], "( m = suc n -> ( %s <-> %s ) )" % (PH("m"), PH("suc n")))
        f4 = p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (N, PH("m"), PH(N)))
        return p.st("finds", [f1, f2, f3, f4, b2, st4], "( %s e. _om -> %s )" % (N, PH(N)))


class Pi:
    """facts in a step context c that contains n e. _om, e e. KEx and KPS(e, suc n)"""

    def __init__(self, ti, c):
        p = ti.p
        self.ti, self.p, self.c = ti, p, c
        self.A1, self.B1 = "( 1st ` ( 2nd ` e ) )", "( 2nd ` ( 2nd ` e ) )"
        A1, B1 = self.A1, self.B1
        self.X5 = X5 = "<. 5o , <. %s , %s >. >." % (A1, B1)
        sN, sE = c.get("n e. _om"), c.get("e e. KEx")
        self.sN, self.sE = sN, sE
        self.nnord = p.st("nnord", [], "( n e. _om -> Ord n )")
        ordn = c.st("syl", [sN, self.nnord], "Ord n")
        z = c.st("syl", [ordn, p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
        self.kk = kk = "( 1st ` ( ( KBd ` e ) ` k ) ) = 5o"
        kz = trep(kk, "k", "(/)")
        rs = p.st("rspcv", [p.st("!cong", [], "( k = (/) -> ( %s <-> %s ) )" % (kk, kz))],
                  "( (/) e. suc n -> ( %s -> %s ) )" % (KPS("e", "suc n"), kz))
        f0 = c.st("sylc", [z, c.get(KPS("e", "suc n")), rs], kz)
        kb0 = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> ( ( KBd ` e ) ` (/) ) = e )")], "( ( KBd ` e ) ` (/) ) = e")
        f1, _ = rw(p, c, f0, kz, kb0, "( ( KBd ` e ) ` (/) )", "e")
        k5 = p.st("kex5", [], "( e e. KEx -> ( ( 1st ` e ) = 5o -> ( e = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (X5, A1, B1))
        cj = c.st("sylc", [sE, f1, k5], "( e = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (X5, A1, B1))
        self.eX = c.st("simpld", [cj], "e = %s" % X5)
        self.aK = c.st("simprld", [cj], "%s e. KEx" % A1)
        self.bK = c.st("simprrd", [cj], "%s e. KEx" % B1)
        self.vA = p.st("fvex", [], "%s e. _V" % A1)
        self.vB = p.st("fvex", [], "%s e. _V" % B1)
        self._kps = None

    def DOM(self, R):
        return "( %s i^i LW )" % KI(self.A1, W("S", R, "T"))

    def eqX(self, t_e, head=None):
        """( H -> t_e = t_e[e := X5] ), only at ( head ` e ) when head is given (t_e = ( ( head ` e ) ` arg ))"""
        p, c = self.p, self.c
        if head is None:
            t_X = trep(t_e, "e", self.X5)
            return c.st("syl", [self.eX, p.st("!cong", [], "( e = %s -> %s = %s )" % (self.X5, t_e, t_X))], "%s = %s" % (t_e, t_X)), t_X
        pre = "( ( %s ` e ) ` " % head
        assert t_e.startswith(pre) and t_e.endswith(" )"), t_e
        arg = t_e[len(pre):-2]
        t_X = "( ( %s ` %s ) ` %s )" % (head, self.X5, arg)
        a = c.st("fveq2d", [self.eX], "( %s ` e ) = ( %s ` %s )" % (head, head, self.X5))
        return c.st("fveq1d", [a], "%s = %s" % (t_e, t_X)), t_X

    def srt(self, R, Rlab):
        c = self.c
        return c.st("3jca", [c.get("S e. %s" % D1), Rlab, c.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R, D2, D3))

    def xeq(self, R, Rlab, N="n", Nlab=None):
        p, c = self.p, self.c
        Nlab = Nlab or self.sN
        SRT = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R, D2, D3)
        a = c.st("jca", [Nlab, self.srt(R, Rlab)], "( %s e. _om /\\ %s )" % (N, SRT))
        IU = "U_ y e. %s %s" % (self.DOM(R), XT(self.B1, N, "( %s KCons y )" % R))
        e0, xtX = self.eqX(XT("e", "suc %s" % N, R), "KXt")
        i = p.st("kxtsuc", [self.vA, self.vB], "( ( %s e. _om /\\ %s ) -> %s = %s )" % (N, SRT, xtX, IU))
        e1 = c.st("syl", [a, i], "%s = %s" % (xtX, IU))
        return c.st("eqtrd", [e0, e1], "%s = %s" % (XT("e", "suc %s" % N, R), IU)), IU

    def cueq(self, F, R, Rlab, Flab=None):
        p, c = self.p, self.c
        SRT = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R, D2, D3)
        a = c.st("jca", [self.sN, c.st("jca", [self.srt(R, Rlab), Flab or c.get("%s e. %s" % (F, FD))], "( %s /\\ %s e. %s )" % (SRT, F, FD))],
                 "( n e. _om /\\ ( %s /\\ %s e. %s ) )" % (SRT, F, FD))
        LAM = "LamL y e. %s %s" % (self.DOM(R), CU(self.B1, "n", F, "( %s KCons y )" % R))
        e0, cuX = self.eqX(CU("e", "suc n", F, R), "KCu")
        i = p.st("kcusuc", [self.vA, self.vB], "( ( n e. _om /\\ ( %s /\\ %s e. %s ) ) -> %s = %s )" % (SRT, F, FD, cuX, LAM))
        e1 = c.st("syl", [a, i], "%s = %s" % (cuX, LAM))
        return c.st("eqtrd", [e0, e1], "%s = %s" % (CU("e", "suc n", F, R), LAM)), LAM

    def kieq(self, R, Rlab):
        p, c = self.p, self.c
        SRT = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R, D2, D3)
        WW = W("S", R, "T")
        PI = "PiL y e. %s %s" % (self.DOM(R), KI(self.B1, W("S", "( %s KCons y )" % R, "T")))
        e0, kiX = self.eqX(KI("e", WW), "KI")
        i = p.st("kift", [self.vA, self.vB], "( %s -> %s = %s )" % (SRT, kiX, PI))
        e1 = c.st("syl", [self.srt(R, Rlab), i], "%s = %s" % (kiX, PI))
        return c.st("eqtrd", [e0, e1], "%s = %s" % (KI("e", WW), PI)), PI

    def krceq(self, X, Xlab):
        """KRc(e)(<. suc n , X >.) = <. 5o , <. A1 , KRc(B1)(<. n , X >.) >. >."""
        p, c = self.p, self.c
        lhs = "( ( KRc ` e ) ` <. suc n , %s >. )" % X
        rhs = "<. 5o , <. %s , ( ( KRc ` %s ) ` <. n , %s >. ) >. >." % (self.A1, self.B1, X)
        e0, rX = self.eqX(lhs, "KRc")
        i = p.st("krcsuc", [self.vA, self.vB], "( ( n e. _om /\\ %s e. LW ) -> %s = %s )" % (X, rX, rhs))
        e1 = c.st("syl2anc", [self.sN, Xlab, i], "%s = %s" % (rX, rhs))
        return c.st("eqtrd", [e0, e1], "%s = %s" % (lhs, rhs)), rhs

    def kbe(self):
        p, c = self.p, self.c
        bde, bdB = "( ( KBd ` e ) ` suc n )", "( ( KBd ` %s ) ` n )" % self.B1
        e0, bdX = self.eqX(bde, "KBd")
        e1 = c.st("syl", [self.sN, p.st("kbdsuc", [self.vA, self.vB], "( n e. _om -> %s = %s )" % (bdX, bdB))], "%s = %s" % (bdX, bdB))
        return c.st("eqtrd", [e0, e1], "%s = %s" % (bde, bdB))

    def kps_tail(self):
        """( H -> KPS(B1, n) ), through a fresh binder j"""
        if self._kps:
            return self._kps
        p, c = self.p, self.c
        B1, X5, kk = self.B1, self.X5, self.kk
        cJ = Ctx(p, (c.t, "j e. n"))
        jn, nO = cJ.get("j e. n"), cJ.get("n e. _om")
        jom = cJ.st("syl2anc", [jn, nO, p.st("elnn", [], "( ( j e. n /\\ n e. _om ) -> j e. _om )")], "j e. _om")
        ordn2 = cJ.st("syl", [nO, self.nnord], "Ord n")
        sj = cJ.st("mpbid", [jn, cJ.st("syl", [ordn2, p.st("ordsucelsuc", [], "( Ord n -> ( j e. n <-> suc j e. suc n ) )")],
                                        "( j e. n <-> suc j e. suc n )")], "suc j e. suc n")
        ksj = trep(kk, "k", "suc j")
        rs = p.st("rspcv", [p.st("!cong", [], "( k = suc j -> ( %s <-> %s ) )" % (kk, ksj))],
                  "( suc j e. suc n -> ( %s -> %s ) )" % (KPS("e", "suc n"), ksj))
        g0 = cJ.st("sylc", [sj, cJ.get(KPS("e", "suc n")), rs], ksj)
        g1, ph1 = rw(p, cJ, g0, ksj, up(p, self.eX, "e = %s" % X5, [c.H, cJ.H]), "e", X5)
        bdXj, bdBj = "( ( KBd ` %s ) ` suc j )" % X5, "( ( KBd ` %s ) ` j )" % B1
        kbs = cJ.st("syl", [jom, p.st("kbdsuc", [self.vA, self.vB], "( j e. _om -> %s = %s )" % (bdXj, bdBj))], "%s = %s" % (bdXj, bdBj))
        g2, ph2 = rw(p, cJ, g1, ph1, kbs, bdXj, bdBj)
        ralj = p.st("ralrimiva", [g2], "( %s -> A. j e. n %s )" % (c.H, ph2))
        pk = trep(ph2, "j", "k")
        cbj = p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( %s <-> %s ) )" % (ph2, pk))],
                   "( A. j e. n %s <-> %s )" % (ph2, KPS(B1, "n")))
        self._kps = c.st("sylib", [ralj, cbj], KPS(B1, "n"))
        return self._kps

    def rkcons(self, c2, chain, R, Rlab, ylab_dom):
        """in c2: ( R KCons y ) e. D2 from y e. DOM(R)"""
        p = self.p
        DOM = self.DOM(R)
        yL = c2.st("syl", [ylab_dom, p.st("elinel2", [], "( y e. %s -> y e. LW )" % DOM)], "y e. LW")
        return c2.st("syl2anc", [Rlab, yL, p.st("kconscl", [], "( ( %s e. %s /\\ y e. LW ) -> ( %s KCons y ) e. %s )" % (R, D2, R, D2))],
                     "( %s KCons y ) e. %s" % (R, D2)), yL

    def ih(self, c2, chain, r2, r2lab, antelabs):
        """in c2 (deeper than c along chain): concl(B1, r2, n), given labels in c2 of the antecedents
        other than KPS(B1, n) (antelabs: list, in order of ante_t after its KPS component)"""
        p, ti, B1 = self.p, self.ti, self.B1
        ALLst = "A. s e. KEx A. t e. %s %s" % (ti.doms[1], ti.body("s", "t", "n"))
        ihl = c2.st("mpd", [c2.get(ti.CTX), c2.get(ti.PH("n", "s", "t"))], ALLst) if ti.ctx_t is not None else c2.get(ti.PH("n", "s", "t"))
        RD = ti.doms[1]
        ALLst = "A. s e. KEx A. t e. %s %s" % (RD, ti.body("s", "t", "n"))
        r2s = p.st("rspc2v", [p.st("!cong", [], "( s = %s -> ( %s <-> %s ) )" % (B1, ti.body("s", "t", "n"), ti.body(B1, "t", "n"))),
                              p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (r2, ti.body(B1, "t", "n"), ti.body(B1, r2, "n")))],
                   "( ( %s e. KEx /\\ %s e. %s ) -> ( %s -> %s ) )" % (B1, r2, RD, ALLst, ti.body(B1, r2, "n")))
        bd = c2.st("sylc", [c2.st("jca", [up(p, self.bK, "%s e. KEx" % B1, chain), r2lab], "( %s e. KEx /\\ %s e. %s )" % (B1, r2, RD)), ihl, r2s],
                   ti.body(B1, r2, "n"))
        ante_t = ti.ante_t(B1, r2, "n")
        kps = up(p, self.kps_tail(), KPS(B1, "n"), chain)
        if isinstance(ante_t, str):
            al = kps
        else:
            labs = [kps] + list(antelabs)
            al = conj_build(p, c2, ante_t, labs)
        return c2.st("mpd", [al, bd], ti.concl(B1, r2, "n"))


def conj_build(p, c, t, labs):
    """labels for the leaves of tuple t in order -> label of ( H -> tstr(t) )"""
    it = iter(labs)

    def go(x):
        if isinstance(x, str):
            return next(it)
        ls = [go(y) for y in x]
        return c.st("jca" if len(x) == 2 else "3jca", ls, tstr(x))
    return go(t)


def ral_intro(p, c, var, fresh, dom, body_fn, prove):
    """prove ( c.H -> A. var e. dom body_fn(var) ) through a fresh variable:
    prove(c2) gives ( c2.H -> body_fn(fresh) ) with c2 = c extended by fresh e. dom"""
    c2 = Ctx(p, (c.t, "%s e. %s" % (fresh, dom)))
    lab = prove(c2)
    ral = p.st("ralrimiva", [lab], "( %s -> A. %s e. %s %s )" % (c.H, fresh, dom, body_fn(fresh)))
    if fresh == var:
        return ral
    cb = p.st("cbvralvw", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (fresh, var, body_fn(fresh), body_fn(var)))],
              "( A. %s e. %s %s <-> A. %s e. %s %s )" % (fresh, dom, body_fn(fresh), var, dom, body_fn(var)))
    return c.st("sylib", [ral, cb], "A. %s e. %s %s" % (var, dom, body_fn(var)))


def rsp_at(p, c, var, val, dom, body_fn, lab_all, lab_in):
    """from ( H -> A. var e. dom body(var) ) and ( H -> val e. dom ) get ( H -> body(val) )"""
    rs = p.st("rspcv", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (var, val, body_fn(var), body_fn(val)))],
              "( %s e. %s -> ( A. %s e. %s %s -> %s ) )" % (val, dom, var, dom, body_fn(var), body_fn(val)))
    return c.st("sylc", [lab_in, lab_all, rs], body_fn(val))


def step_pick(pi, c, R, Rlab, u, ulab_xs, prove):
    """Rlab: label of ( pi.c.H -> R e. D2 ) in the outer step context"""
    """u e. XT(e, suc n, R): pick y e. DOM(R) with u e. XT(B1, n, R KCons y);
    prove(c6, chain6, yDlab, uXlab) gives ( c6.H -> G ) with G free of y; returns ( c.H -> G )
    (c must already contain u e. XT(e, suc n, R))"""
    p = pi.p
    xeq, IU = pi.xeq(R, Rlab)
    XB = XT(pi.B1, "n", "( %s KCons y )" % R)
    DOM = pi.DOM(R)
    u1 = c.st("eleqtrd", [ulab_xs, up(p, xeq, "%s = %s" % (XT("e", "suc n", R), IU), pi.chain_to(c))], "%s e. %s" % (u, IU))
    u2 = c.st("sylib", [u1, p.st("eliun", [], "( %s e. %s <-> E. y e. %s %s e. %s )" % (u, IU, DOM, u, XB))], "E. y e. %s %s e. %s" % (DOM, u, XB))
    c5 = Ctx(p, (c.t, "y e. %s" % DOM))
    c6 = Ctx(p, (c5.t, "%s e. %s" % (u, XB)))
    G, lab = prove(c6, pi.chain_to(c) + [c5.H, c6.H], c6.get("y e. %s" % DOM), c6.get("%s e. %s" % (u, XB)))
    imp = p.st("ex", [lab], "( %s -> ( %s e. %s -> %s ) )" % (c5.H, u, XB, G))
    rl = p.st("rexlimdva", [imp], "( %s -> ( E. y e. %s %s e. %s -> %s ) )" % (c.H, DOM, u, XB, G))
    return c.st("mpd", [u2, rl], G), G


def at_n(pi, c6, chain, R, ylab, uXlab, u):
    """in c6: ( u ` n ) = y, from u e. XT(B1, n, R KCons y) by kxtsh"""
    p = pi.p
    RK = "( %s KCons y )" % R
    rk, yL = pi.rkcons(c6, chain, R, up(p, pi.Rlabs[R], "%s e. %s" % (R, D2), chain), ylab)
    sh = kxtsh_inst(p, c6, pi.B1, up(p, pi.bK, "%s e. KEx" % pi.B1, chain), RK, rk, "n", up(p, pi.sN, "n e. _om", chain),
                    up(p, pi.kps_tail(), KPS(pi.B1, "n"), chain), u, uXlab)
    # sh: ( u e. D2 /\ A. v e. _om ( u ` ( n +o v ) ) = ( RK ` v ) )
    allv = c6.st("simprd", [sh], "A. v e. _om ( %s ` ( n +o v ) ) = ( %s ` v )" % (u, RK))
    z = c6.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    a = rsp_at(p, c6, "v", "(/)", "_om", lambda v: "( %s ` ( n +o %s ) ) = ( %s ` %s )" % (u, v, RK, v), allv, z)
    n0 = c6.st("syl", [up(p, pi.sN, "n e. _om", chain), p.st("nna0", [], "( n e. _om -> ( n +o (/) ) = n )")], "( n +o (/) ) = n")
    b = c6.st("fveq2d", [n0], "( %s ` ( n +o (/) ) ) = ( %s ` n )" % (u, u))
    k0 = p.st("kconsv0", [], "( ( %s e. _V /\\ y e. _V ) -> ( %s ` (/) ) = y )" % (R, RK))
    k1 = c6.st("a1i", [p.st("mp2an", [vexl(p, R) if R in "rstu" else R + "?", vexl(p, "y"), k0], "( %s ` (/) ) = y" % RK)], "( %s ` (/) ) = y" % RK)
    d = c6.st("eqtr3d", [b, a], "( %s ` n ) = ( %s ` (/) )" % (u, RK))
    return c6.st("eqtrd", [d, k1], "( %s ` n ) = y" % u), rk, sh


def kxtsh_inst(p, c, E, Elab, R, Rlab, N, Nlab, kpslab, u, ulab):
    """( H -> ( u e. D2 /\\ A. v e. _om ( u ` ( N +o v ) ) = ( R ` v ) ) ) from kxtsh (bound names a, b)"""
    CTXs = "( S e. %s /\\ T e. %s )" % (D1, D3)
    concl = lambda e, r: "A. q e. %s ( q e. %s /\\ A. v e. _om ( q ` ( %s +o v ) ) = ( %s ` v ) )" % (XT(e, N, r), D2, N, r)
    body = lambda e, r: "( %s -> %s )" % (KPS(e, N), concl(e, r))
    full = "( %s e. _om -> ( %s -> A. a e. KEx A. b e. %s %s ) )" % (N, CTXs, D2, body("a", "b"))
    k = p.st("kxtsh", [], full)
    ctx = c.st("jca", [c.get("S e. %s" % D1), c.get("T e. %s" % D3)], CTXs)
    allr = c.st("sylc", [Nlab, ctx, k], "A. a e. KEx A. b e. %s %s" % (D2, body("a", "b")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (E, body("a", "b"), body(E, "b"))),
                          p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (R, body(E, "b"), body(E, R)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. a e. KEx A. b e. %s %s -> %s ) )" % (E, R, D2, D2, body("a", "b"), body(E, R)))
    b = c.st("sylc", [c.st("jca", [Elab, Rlab], "( %s e. KEx /\\ %s e. %s )" % (E, R, D2)), allr, r2s], body(E, R))
    cc = c.st("mpd", [kpslab, b], concl(E, R))
    return rsp_at(p, c, "q", u, XT(E, N, R), lambda q: "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (q, D2, q, N, R), cc, ulab)


# ------------------------------------------------------------------ kxtsh
def gen_kxtsh():
    p = P("kxtsh", "A valuation reached through ` N ` binders is the starting valuation shifted by ` N ` , below the new values.")
    ctx_t = ("S e. %s" % D1, "T e. %s" % D3)
    g = lambda q, N, r: "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (q, D2, q, N, r)
    concl = lambda e, r, N: "A. q e. %s %s" % (XT(e, N, r), g("q", N, r))
    ti = TInd(p, ctx_t, lambda e, r, N: KPS(e, N), concl)
    # base
    c = ti.base_ctx()
    sE, sR = c.get("e e. KEx"), c.get("r e. %s" % D2)
    xc = xt0(p, c, "e", sE, "r", sR)
    allv = ral_intro(p, c, "v", "v", "_om", lambda v: "( r ` ( (/) +o %s ) ) = ( r ` %s )" % (v, v),
                     lambda c2: c2.st("fveq2d", [c2.st("syl", [c2.get("v e. _om"), p.st("nna0r", [], "( v e. _om -> ( (/) +o v ) = v )")], "( (/) +o v ) = v")],
                                      "( r ` ( (/) +o v ) ) = ( r ` v )"))
    gr = c.st("jca", [sR, allv], g("r", "(/)", "r"))
    rs = p.st("ralsn", [vexl(p, "r"), p.st("!cong", [], "( q = r -> ( %s <-> %s ) )" % (g("q", "(/)", "r"), g("r", "(/)", "r")))],
              "( A. q e. { r } %s <-> %s )" % (g("q", "(/)", "r"), g("r", "(/)", "r")))
    s1 = c.st("sylibr", [gr, rs], "A. q e. { r } %s" % g("q", "(/)", "r"))
    s2, _ = rw(p, c, s1, "A. q e. { r } %s" % g("q", "(/)", "r"), c.st("eqcomd", [xc], "{ r } = %s" % XT("e", "(/)", "r")), "{ r }", XT("e", "(/)", "r"))
    b2 = ti.base_close(s2)
    # step
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sR = c.get("r e. %s" % D2)
    pi.Rlabs = {"r": sR}
    pi.chain_to = lambda cc: [c.H] if cc is c else [c.H, cc.H]
    XS = XT("e", "suc n", "r")

    def per_u(c4):
        def prove(c6, chain, yD, uX):
            rk, yL = pi.rkcons(c6, chain, "r", up(p, sR, "r e. %s" % D2, chain), yD)
            RK = "( r KCons y )"
            sh = pi.ih(c6, chain, RK, rk, [])
            # sh: A. q e. XT(B1, n, RK) g(q, n, RK)
            gu = rsp_at(p, c6, "q", "u", XT(pi.B1, "n", RK), lambda q: g(q, "n", RK), sh, uX)
            uD = c6.st("simpld", [gu], "u e. %s" % D2)
            uall = c6.st("simprd", [gu], "A. v e. _om ( u ` ( n +o v ) ) = ( %s ` v )" % RK)

            def pw(c7):
                ch7 = chain + [c7.H]
                wo = c7.get("w e. _om")
                sw = c7.st("syl", [wo, p.st("peano2", [], "( w e. _om -> suc w e. _om )")], "suc w e. _om")
                i1 = rsp_at(p, c7, "v", "suc w", "_om", lambda v: "( u ` ( n +o %s ) ) = ( %s ` %s )" % (v, RK, v),
                            up(p, uall, "A. v e. _om ( u ` ( n +o v ) ) = ( %s ` v )" % RK, [c6.H, c7.H]), sw)
                a1 = c7.st("syl2anc", [up(p, pi.sN, "n e. _om", ch7), wo, p.st("nnsucadd", [], "( ( n e. _om /\\ w e. _om ) -> ( suc n +o w ) = ( n +o suc w ) )")],
                           "( suc n +o w ) = ( n +o suc w )")
                a2 = c7.st("fveq2d", [a1], "( u ` ( suc n +o w ) ) = ( u ` ( n +o suc w ) )")
                k1 = p.st("kconsvs", [], "( ( r e. _V /\\ y e. _V /\\ w e. _om ) -> ( %s ` suc w ) = ( r ` w ) )" % RK)
                k2 = c7.st("syl3anc", [c7.st("a1i", [vexl(p, "r")], "r e. _V"), c7.st("a1i", [vexl(p, "y")], "y e. _V"), wo, k1], "( %s ` suc w ) = ( r ` w )" % RK)
                b = c7.st("eqtrd", [a2, i1], "( u ` ( suc n +o w ) ) = ( %s ` suc w )" % RK)
                return c7.st("eqtrd", [b, k2], "( u ` ( suc n +o w ) ) = ( r ` w )")
            allw = ral_intro(p, c6, "v", "w", "_om", lambda v: "( u ` ( suc n +o %s ) ) = ( r ` %s )" % (v, v), pw)
            return g("u", "suc n", "r"), c6.st("jca", [uD, allw], g("u", "suc n", "r"))
        return step_pick(pi, c4, "r", sR, "u", c4.get("u e. %s" % XS), prove)[0]
    res = ral_intro(p, c, "q", "u", XS, lambda q: g(q, "suc n", "r"), per_u)
    st4 = ti.step_close(res)
    ti.finish(b2, st4)
    p.done()

# ------------------------------------------------------------------ composition of KXt
def gen_kxtcmp():
    p = P("kxtcmp", "The valuations reached through ` N + K ` binders are those reached through ` K ` binders of the body after ` N ` , from a valuation reached through ` N ` .")
    ctx_t = (("S e. %s" % D1, "T e. %s" % D3), "K e. _om")
    Y = lambda e, N, g: "( ( KXt ` ( ( KBd ` %s ) ` %s ) ) ` <. K , %s >. )" % (e, N, W("S", g, "T"))
    concl = lambda e, r, N: "%s = U_ g e. %s %s" % (XT(e, "( %s +o K )" % N, r), XT(e, N, r), Y(e, N, "g"))
    ti = TInd(p, ctx_t, lambda e, r, N: KPS(e, N), concl)
    # base
    c = ti.base_ctx()
    sE, sR, sK = c.get("e e. KEx"), c.get("r e. %s" % D2), c.get("K e. _om")
    a = c.st("syl", [sK, p.st("nna0r", [], "( K e. _om -> ( (/) +o K ) = K )")], "( (/) +o K ) = K")
    l1, lt = eq_sub(p, c, a, "( (/) +o K )", "K", XT("e", "( (/) +o K )", "r"))
    xc = xt0(p, c, "e", sE, "r", sR)
    iu0 = "U_ g e. %s %s" % (XT("e", "(/)", "r"), Y("e", "(/)", "g"))
    r1, rt = eq_sub(p, c, xc, XT("e", "(/)", "r"), "{ r }", iu0)
    r2 = c.st("a1i", [p.st("iunxsng", [p.st("!cong", [], "( g = r -> %s = %s )" % (Y("e", "(/)", "g"), Y("e", "(/)", "r")))],
                           "( r e. _V -> %s = %s )" % (rt, Y("e", "(/)", "r")))], "( r e. _V -> %s = %s )" % (rt, Y("e", "(/)", "r")))
    r3 = c.st("mpi", [r2, vexl(p, "r")], "%s = %s" % (rt, Y("e", "(/)", "r")))
    kb0 = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> ( ( KBd ` e ) ` (/) ) = e )")], "( ( KBd ` e ) ` (/) ) = e")
    r4, r4t = eq_sub(p, c, kb0, "( ( KBd ` e ) ` (/) )", "e", Y("e", "(/)", "r"))
    assert r4t == lt
    rr = c.st("eqtrd", [c.st("eqtrd", [r1, r3], "%s = %s" % (iu0, Y("e", "(/)", "r"))), r4], "%s = %s" % (iu0, lt))
    b2 = ti.base_close(c.st("eqtr4d", [l1, rr], concl("e", "r", "(/)")))
    # step
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sR, sK, sN = c.get("r e. %s" % D2), c.get("K e. _om"), pi.sN
    nK = c.st("syl2anc", [sN, sK, p.st("nnacl", [], "( ( n e. _om /\\ K e. _om ) -> ( n +o K ) e. _om )")], "( n +o K ) e. _om")
    a = c.st("syl2anc", [sN, sK, p.st("nnsucadd2", [], "( ( n e. _om /\\ K e. _om ) -> ( suc n +o K ) = suc ( n +o K ) )")], "( suc n +o K ) = suc ( n +o K )")
    l1, lt = eq_sub(p, c, a, "( suc n +o K )", "suc ( n +o K )", XT("e", "( suc n +o K )", "r"))
    x1, IU1 = pi.xeq("r", sR, "( n +o K )", nK)
    RK = "( r KCons y )"
    DOM = pi.DOM("r")
    IN = "U_ g e. %s %s" % (XT(pi.B1, "n", RK), Y(pi.B1, "n", "g"))
    c2 = Ctx(p, (c.t, "y e. %s" % DOM))
    ch2 = [c.H, c2.H]
    rk, yL = pi.rkcons(c2, ch2, "r", up(p, sR, "r e. %s" % D2, ch2), c2.get("y e. %s" % DOM))
    ihl = pi.ih(c2, ch2, RK, rk, [])
    x2 = p.st("iuneq2dv", [ihl], "( %s -> %s = U_ y e. %s %s )" % (c.H, IU1, DOM, IN))
    x3 = c.st("a1i", [p.st("iunxiun", [], "U_ g e. U_ y e. %s %s %s = U_ y e. %s %s" % (DOM, XT(pi.B1, "n", RK), Y(pi.B1, "n", "g"), DOM, IN))],
              "U_ g e. U_ y e. %s %s %s = U_ y e. %s %s" % (DOM, XT(pi.B1, "n", RK), Y(pi.B1, "n", "g"), DOM, IN))
    xe, IUn = pi.xeq("r", sR)
    x4 = c.st("iuneq1d", [xe], "U_ g e. %s %s = U_ g e. %s %s" % (XT("e", "suc n", "r"), Y(pi.B1, "n", "g"), IUn, Y(pi.B1, "n", "g")))
    kbe = pi.kbe()
    x5, _ = eq_sub(p, c, c.st("eqcomd", [kbe], "( ( KBd ` %s ) ` n ) = ( ( KBd ` e ) ` suc n )" % pi.B1), "( ( KBd ` %s ) ` n )" % pi.B1,
                   "( ( KBd ` e ) ` suc n )", "U_ g e. %s %s" % (XT("e", "suc n", "r"), Y(pi.B1, "n", "g")))
    t1 = c.st("eqtrd", [l1, x1], "%s = %s" % (XT("e", "( suc n +o K )", "r"), IU1))
    t2 = c.st("eqtrd", [t1, x2], "%s = U_ y e. %s %s" % (XT("e", "( suc n +o K )", "r"), DOM, IN))
    t3 = c.st("eqtr4d", [t2, x3], "%s = U_ g e. U_ y e. %s %s %s" % (XT("e", "( suc n +o K )", "r"), DOM, XT(pi.B1, "n", RK), Y(pi.B1, "n", "g")))
    t4 = c.st("eqtr4d", [t3, x4], "%s = U_ g e. %s %s" % (XT("e", "( suc n +o K )", "r"), XT("e", "suc n", "r"), Y(pi.B1, "n", "g")))
    t5 = c.st("eqtrd", [t4, x5], concl("e", "r", "suc n"))
    ti.finish(b2, ti.step_close(t5))
    p.done()


# ------------------------------------------------------------------ iterated application
SHv = lambda R: "( v e. _om |-> ( %s ` suc v ) )" % R
FST = "( g e. _V |-> ( r e. %s |-> ( ( g ` %s ) \" { ( r ` (/) ) } ) ) )" % (D2, SHv("r"))
REC = lambda V: "rec ( %s , ( r e. %s |-> %s ) )" % (FST, D2, V)
KAWDEF = """$c KAw $.
$( Extend class notation with iterated application in the model. $)
ckaw $a class KAw $.
${
  $d g r v x $.
  $( Define ` ( KAw ` <. a , <. n , r >. >. ) ` , the value ` a ` applied to
     ` ( r ` ( n - 1 ) ) ` , ... , ` ( r ` 0 ) ` in this order, with the
     application ` " { b } ` of the model. $)
  df-kaw $a |- KAw = ( x e. _V |-> ( ( %s ` ( 1st ` ( 2nd ` x ) ) ) ` ( 2nd ` ( 2nd ` x ) ) ) ) $.
$}
""" % REC("( 1st ` x )")


def gen_kaw():
    kh.L.extend(KAWDEF.split("\n"))
    # kawval
    p = P("kawval", "The value of ` KAw ` at a triple.")
    H_t = ("V e. _V", "N e. _om", "R e. _V")
    c = Ctx(p, H_t)
    X = "<. V , <. N , R >. >."
    body = lambda x: "( ( %s ` ( 1st ` ( 2nd ` %s ) ) ) ` ( 2nd ` ( 2nd ` %s ) ) )" % (REC("( 1st ` %s )" % x), x, x)
    cg = p.st("!cong", [], "( x = %s -> %s = %s )" % (X, body("x"), body(X)))
    df = p.st("df-kaw", [], "KAw = ( x e. _V |-> %s )" % body("x"))
    e = p.st("fvmpt", [cg, df, p.st("fvex", [], "%s e. _V" % body(X))], "( %s e. _V -> ( KAw ` %s ) = %s )" % (X, X, body(X)))
    e2 = c.st("a1i", [p.st("ax-mp", [p.st("opex", [], "%s e. _V" % X), e], "( KAw ` %s ) = %s" % (X, body(X)))], "( KAw ` %s ) = %s" % (X, body(X)))
    sV, sN, sR = c.get("V e. _V"), c.get("N e. _om"), c.get("R e. _V")
    nr = c.st("a1i", [p.st("opex", [], "<. N , R >. e. _V")], "<. N , R >. e. _V")
    rules = [("( 2nd ` %s )" % X, "<. N , R >.", opg(p, c, 2, "V", "<. N , R >.", sV, nr, "_V", "_V")),
             ("( 1st ` %s )" % X, "V", opg(p, c, 1, "V", "<. N , R >.", sV, nr, "_V", "_V")),
             ("( 1st ` <. N , R >. )", "N", opg(p, c, 1, "N", "R", sN, sR, "_om", "_V")),
             ("( 2nd ` <. N , R >. )", "R", opg(p, c, 2, "N", "R", sN, sR, "_om", "_V"))]
    cur, curt = rewrite(p, c, e2, "( KAw ` %s )" % X, body(X), rules)
    assert curt == "( ( %s ` N ) ` R )" % REC("V"), curt
    p.done()
    # kaw0
    p = P("kaw0", "Applying to no values.")
    c = Ctx(p, ("V e. _V", "R e. %s" % D2))
    sV, sR = c.get("V e. _V"), c.get("R e. %s" % D2)
    rV = c.st("elexd", [sR], "R e. _V")
    z = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    v0 = c.st("syl3anc", [sV, z, rV, p.st("kawval", [], "( ( V e. _V /\\ (/) e. _om /\\ R e. _V ) -> %s = ( ( %s ` (/) ) ` R ) )" % (AW("V", "(/)", "R"), REC("V")))],
              "%s = ( ( %s ` (/) ) ` R )" % (AW("V", "(/)", "R"), REC("V")))
    d2 = p.st("ovex", [], "%s e. _V" % D2)
    r0 = p.st("rdg0", [p.st("mptex", [d2], "( r e. %s |-> V ) e. _V" % D2)], "( %s ` (/) ) = ( r e. %s |-> V )" % (REC("V"), D2))
    r1 = c.st("a1i", [p.st("fveq1i", [r0], "( ( %s ` (/) ) ` R ) = ( ( r e. %s |-> V ) ` R )" % (REC("V"), D2))],
              "( ( %s ` (/) ) ` R ) = ( ( r e. %s |-> V ) ` R )" % (REC("V"), D2))
    f = p.st("fvmptg", [p.st("eqidd", [], "( r = R -> V = V )"), p.st("eqid", [], "( r e. %s |-> V ) = ( r e. %s |-> V )" % (D2, D2))],
             "( ( R e. %s /\\ V e. _V ) -> ( ( r e. %s |-> V ) ` R ) = V )" % (D2, D2))
    f2 = c.st("syl2anc", [sR, sV, f], "( ( r e. %s |-> V ) ` R ) = V" % D2)
    c.st("eqtrd", [c.st("eqtrd", [v0, r1], "%s = ( ( r e. %s |-> V ) ` R )" % (AW("V", "(/)", "R"), D2)), f2], "%s = V" % AW("V", "(/)", "R"))
    p.done()
    # kawsnoc
    p = P("kawsnoc", "Applying to ` n + 1 ` values: the last application is to ` ( R ` 0 ) ` .")
    c = Ctx(p, ("V e. _V", "N e. _om", "R e. %s" % D2))
    sV, sN, sR = c.get("V e. _V"), c.get("N e. _om"), c.get("R e. %s" % D2)
    rV = c.st("elexd", [sR], "R e. _V")
    sn = c.st("syl", [sN, p.st("peano2", [], "( N e. _om -> suc N e. _om )")], "suc N e. _om")
    v0 = c.st("syl3anc", [sV, sn, rV, p.st("kawval", [], "( ( V e. _V /\\ suc N e. _om /\\ R e. _V ) -> %s = ( ( %s ` suc N ) ` R ) )" % (AW("V", "suc N", "R"), REC("V")))],
              "%s = ( ( %s ` suc N ) ` R )" % (AW("V", "suc N", "R"), REC("V")))
    d2 = p.st("ovex", [], "%s e. _V" % D2)
    mx = p.st("mptex", [d2], "( r e. %s |-> V ) e. _V" % D2)
    G = "( %s ` N )" % REC("V")
    rs = c.st("syl", [c.st("syl", [sN, p.st("nnon", [], "( N e. _om -> N e. On )")], "N e. On"),
                      p.st("rdgsuc", [], "( N e. On -> ( %s ` suc N ) = ( %s ` %s ) )" % (REC("V"), FST, G))],
              "( %s ` suc N ) = ( %s ` %s )" % (REC("V"), FST, G))
    E = lambda z, g: "( ( %s ` %s ) \" { ( %s ` (/) ) } )" % (g, SHv(z), z)
    STEPG = lambda g: "( z e. %s |-> %s )" % (D2, E("z", g))
    FST2 = "( h e. _V |-> %s )" % STEPG("h")
    i1 = p.st("cbvmptv", [p.st("!cong", [], "( r = z -> %s = %s )" % (E("r", "g"), E("z", "g")))],
              "( r e. %s |-> %s ) = %s" % (D2, E("r", "g"), STEPG("g")))
    i2 = p.st("mpteq2i", [i1], "%s = ( g e. _V |-> %s )" % (FST, STEPG("g")))
    i3 = p.st("cbvmptv", [p.st("!cong", [], "( g = h -> %s = %s )" % (STEPG("g"), STEPG("h")))], "( g e. _V |-> %s ) = %s" % (STEPG("g"), FST2))
    i4 = p.st("eqtri", [i2, i3], "%s = %s" % (FST, FST2))
    fs = p.st("fvmpt", [p.st("!cong", [], "( h = %s -> %s = %s )" % (G, STEPG("h"), STEPG(G))), i4,
                        p.st("mptex", [d2], "%s e. _V" % STEPG(G))], "( %s e. _V -> ( %s ` %s ) = %s )" % (G, FST, G, STEPG(G)))
    fs2 = c.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % G), fs], "( %s ` %s ) = %s" % (FST, G, STEPG(G)))], "( %s ` %s ) = %s" % (FST, G, STEPG(G)))
    a1 = c.st("eqtrd", [rs, fs2], "( %s ` suc N ) = %s" % (REC("V"), STEPG(G)))
    a2 = c.st("fveq1d", [a1], "( ( %s ` suc N ) ` R ) = ( %s ` R )" % (REC("V"), STEPG(G)))
    VAL = lambda R: "( ( %s ` %s ) \" { ( %s ` (/) ) } )" % (G, SHv(R), R)
    fm = p.st("fvmptg", [p.st("!cong", [], "( z = R -> %s = %s )" % (E("z", G), VAL("R"))),
                         p.st("eqid", [], "%s = %s" % (STEPG(G), STEPG(G)))], "( ( R e. %s /\\ %s e. _V ) -> ( %s ` R ) = %s )" % (D2, VAL("R"), STEPG(G), VAL("R")))
    im = c.st("a1i", [p.st("imaexg", [], "( ( %s ` %s ) e. _V -> %s e. _V )" % (G, SHv("R"), VAL("R")))], "( ( %s ` %s ) e. _V -> %s e. _V )" % (G, SHv("R"), VAL("R")))
    im2 = c.st("mpi", [im, p.st("fvex", [], "( %s ` %s ) e. _V" % (G, SHv("R")))], "%s e. _V" % VAL("R"))
    a3 = c.st("syl2anc", [sR, im2, fm], "( %s ` R ) = %s" % (STEPG(G), VAL("R")))
    shc = c.st("syl", [sR, p.st("kushcl", [], "( R e. %s -> %s e. %s )" % (D2, SHv("R"), D2))], "%s e. %s" % (SHv("R"), D2))
    kv = c.st("syl3anc", [sV, sN, c.st("elexd", [shc], "%s e. _V" % SHv("R")),
                          p.st("kawval", [], "( ( V e. _V /\\ N e. _om /\\ %s e. _V ) -> %s = ( %s ` %s ) )" % (SHv("R"), AW("V", "N", SHv("R")), G, SHv("R")))],
              "%s = ( %s ` %s )" % (AW("V", "N", SHv("R")), G, SHv("R")))
    a4 = c.st("imaeq1d", [kv], "( %s \" { ( R ` (/) ) } ) = %s" % (AW("V", "N", SHv("R")), VAL("R")))
    t = c.st("eqtrd", [c.st("eqtrd", [v0, a2], "%s = ( %s ` R )" % (AW("V", "suc N", "R"), STEPG(G))), a3], "%s = %s" % (AW("V", "suc N", "R"), VAL("R")))
    c.st("eqtr4d", [t, a4], "%s = ( %s \" { ( R ` (/) ) } )" % (AW("V", "suc N", "R"), AW("V", "N", SHv("R"))))
    p.done()
    # kawsuc, by induction
    p = P("kawsuc", "Applying to ` n + 1 ` values: the first application is to ` ( R ` n ) ` .")
    concl = lambda a, b, N: "%s = %s" % (AW(a, "suc %s" % N, b), AW("( %s \" { ( %s ` %s ) } )" % (a, b, N), N, b))
    ti = TInd(p, None, lambda a, b, N: None, concl, vs=("a", "b"), ivs=("c", "d"), doms=("_V", D2))

    def snoc(c, V, Vlab, N, Nlab, R, Rlab):
        return c.st("syl3anc", [Vlab, Nlab, Rlab, p.st("kawsnoc", [], "( ( %s e. _V /\\ %s e. _om /\\ %s e. %s ) -> %s = ( %s \" { ( %s ` (/) ) } ) )" % (
            V, N, R, D2, AW(V, "suc %s" % N, R), AW(V, N, SHv(R)), R))], "%s = ( %s \" { ( %s ` (/) ) } )" % (AW(V, "suc %s" % N, R), AW(V, N, SHv(R)), R))

    def zero(c, V, Vlab, R, Rlab):
        return c.st("syl2anc", [Vlab, Rlab, p.st("kaw0", [], "( ( %s e. _V /\\ %s e. %s ) -> %s = %s )" % (V, R, D2, AW(V, "(/)", R), V))], "%s = %s" % (AW(V, "(/)", R), V))

    def imex(c, V, Vlab, B):
        return c.st("syl", [Vlab, p.st("imaexg", [], "( %s e. _V -> ( %s \" { %s } ) e. _V )" % (V, V, B))], "( %s \" { %s } ) e. _V" % (V, B))
    c = ti.base_ctx()
    sa, sb = c.get("a e. _V"), c.get("b e. %s" % D2)
    z = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    shc = c.st("syl", [sb, p.st("kushcl", [], "( b e. %s -> %s e. %s )" % (D2, SHv("b"), D2))], "%s e. %s" % (SHv("b"), D2))
    l1 = snoc(c, "a", sa, "(/)", z, "b", sb)
    l2 = c.st("imaeq1d", [zero(c, "a", sa, SHv("b"), shc)], "( %s \" { ( b ` (/) ) } ) = ( a \" { ( b ` (/) ) } )" % AW("a", "(/)", SHv("b")))
    l3 = c.st("eqtrd", [l1, l2], "%s = ( a \" { ( b ` (/) ) } )" % AW("a", "suc (/)", "b"))
    r1 = zero(c, "( a \" { ( b ` (/) ) } )", imex(c, "a", sa, "( b ` (/) )"), "b", sb)
    b2 = ti.base_close(c.st("eqtr4d", [l3, r1], concl("a", "b", "(/)")))
    c = ti.step_ctx()
    sa, sb, sN = c.get("a e. _V"), c.get("b e. %s" % D2), c.get("n e. _om")
    sn = c.st("syl", [sN, p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")
    shc = c.st("syl", [sb, p.st("kushcl", [], "( b e. %s -> %s e. %s )" % (D2, SHv("b"), D2))], "%s e. %s" % (SHv("b"), D2))
    l1 = snoc(c, "a", sa, "suc n", sn, "b", sb)
    allp = c.get(ti.PH("n", "c", "d"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( c = a -> ( %s <-> %s ) )" % (concl("c", "d", "n"), concl("a", "d", "n"))),
                          p.st("!cong", [], "( d = %s -> ( %s <-> %s ) )" % (SHv("b"), concl("a", "d", "n"), concl("a", SHv("b"), "n")))],
               "( ( a e. _V /\\ %s e. %s ) -> ( %s -> %s ) )" % (SHv("b"), D2, ti.PH("n", "c", "d"), concl("a", SHv("b"), "n")))
    ih = c.st("sylc", [c.st("jca", [sa, shc], "( a e. _V /\\ %s e. %s )" % (SHv("b"), D2)), allp, r2s], concl("a", SHv("b"), "n"))
    shn = p.st("fvmpt", [p.st("!cong", [], "( v = n -> ( b ` suc v ) = ( b ` suc n ) )"), p.st("eqid", [], "%s = %s" % (SHv("b"), SHv("b"))),
                         p.st("fvex", [], "( b ` suc n ) e. _V")], "( n e. _om -> ( %s ` n ) = ( b ` suc n ) )" % SHv("b"))
    shn2 = c.st("syl", [sN, shn], "( %s ` n ) = ( b ` suc n )" % SHv("b"))
    ih2, ih2t = rw(p, c, ih, concl("a", SHv("b"), "n"), shn2, "( %s ` n )" % SHv("b"), "( b ` suc n )")
    l2 = c.st("imaeq1d", [ih2], "( %s \" { ( b ` (/) ) } ) = ( %s \" { ( b ` (/) ) } )" % (AW("a", "suc n", SHv("b")), AW("( a \" { ( b ` suc n ) } )", "n", SHv("b"))))
    r1 = snoc(c, "( a \" { ( b ` suc n ) } )", imex(c, "a", sa, "( b ` suc n )"), "n", sN, "b", sb)
    t = c.st("eqtrd", [l1, l2], "%s = ( %s \" { ( b ` (/) ) } )" % (AW("a", "suc suc n", "b"), AW("( a \" { ( b ` suc n ) } )", "n", SHv("b"))))
    st = c.st("eqtr4d", [t, r1], concl("a", "b", "suc n"))
    fin = ti.finish(b2, ti.step_close(st))
    c = Ctx(p, ("V e. _V", "N e. _om", "R e. %s" % D2))
    al = c.st("syl", [c.get("N e. _om"), fin], ti.PH("N"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = V -> ( %s <-> %s ) )" % (concl("a", "b", "N"), concl("V", "b", "N"))),
                          p.st("!cong", [], "( b = R -> ( %s <-> %s ) )" % (concl("V", "b", "N"), concl("V", "R", "N")))],
               "( ( V e. _V /\\ R e. %s ) -> ( %s -> %s ) )" % (D2, ti.PH("N"), concl("V", "R", "N")))
    c.st("sylc", [c.st("jca", [c.get("V e. _V"), c.get("R e. %s" % D2)], "( V e. _V /\\ R e. %s )" % D2), al, r2s], concl("V", "R", "N"))
    p.done()

SHw = lambda R, I: "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (R, I)


def gen_kshncl():
    p = P("kshncl", "A valuation shifted by a natural number is a valuation.")
    c = Ctx(p, ("R e. %s" % D2, "I e. _om"))
    sR, sI = c.get("R e. %s" % D2), c.get("I e. _om")
    c2 = Ctx(p, (c.t, "w e. _om"))
    fr = c2.st("syl", [c2.get("R e. %s" % D2), p.st("elmapi", [], "( R e. %s -> R : _om --> LW )" % D2)], "R : _om --> LW")
    iw = c2.st("syl2anc", [c2.get("I e. _om"), c2.get("w e. _om"), p.st("nnacl", [], "( ( I e. _om /\\ w e. _om ) -> ( I +o w ) e. _om )")], "( I +o w ) e. _om")
    v = c2.st("ffvelcdmd", [fr, iw], "( R ` ( I +o w ) ) e. LW")
    f = p.st("fmptd", [v, p.st("eqid", [], "%s = %s" % (SHw("R", "I"), SHw("R", "I")))], "( %s -> %s : _om --> LW )" % (c.H, SHw("R", "I")))
    m = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (SHw("R", "I"), D2, SHw("R", "I")))],
             "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (SHw("R", "I"), D2, SHw("R", "I")))
    m2 = c.st("mp2ani", [m, p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V")], "( %s e. %s <-> %s : _om --> LW )" % (SHw("R", "I"), D2, SHw("R", "I")))
    c.st("mpbird", [f, m2], "%s e. %s" % (SHw("R", "I"), D2))
    p.done()


def ralsn_base(p, c, var, val, setlab, eq_lab, X, body_fn, lab_val):
    """from ( H -> body(val) ) and ( H -> X = { val } ) get ( H -> A. var e. X body(var) )"""
    rs = p.st("ralsn", [setlab, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (var, val, body_fn(var), body_fn(val)))],
              "( A. %s e. { %s } %s <-> %s )" % (var, val, body_fn(var), body_fn(val)))
    s1 = c.st("sylibr", [lab_val, rs], "A. %s e. { %s } %s" % (var, val, body_fn(var)))
    s2, _ = rw(p, c, s1, "A. %s e. { %s } %s" % (var, val, body_fn(var)), c.st("eqcomd", [eq_lab], "{ %s } = %s" % (val, X)), "{ %s }" % val, X)
    return s2


def gen_kcuapp():
    p = P("kcuapp", "The iterated lambda over ` N ` binders applied to the values of a reached valuation is the body at that valuation.")
    ctx_t = (("S e. %s" % D1, "T e. %s" % D3), "F e. %s" % FD)
    g = lambda e, r, N, q: "%s = ( F ` %s )" % (AW(CU(e, N, "F", r), N, q), q)
    concl = lambda e, r, N: "A. q e. %s %s" % (XT(e, N, r), g(e, r, N, "q"))
    ti = TInd(p, ctx_t, lambda e, r, N: KPS(e, N), concl)
    c = ti.base_ctx()
    sE, sR = c.get("e e. KEx"), c.get("r e. %s" % D2)
    xc = xt0(p, c, "e", sE, "r", sR)
    cu = cu0(p, c, "e", sE, "F", "r", sR)
    k0 = c.st("syl2anc", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % CU("e", "(/)", "F", "r"))], "%s e. _V" % CU("e", "(/)", "F", "r")), sR,
                          p.st("kaw0", [], "( ( %s e. _V /\\ r e. %s ) -> %s = %s )" % (CU("e", "(/)", "F", "r"), D2, AW(CU("e", "(/)", "F", "r"), "(/)", "r"), CU("e", "(/)", "F", "r")))],
              "%s = %s" % (AW(CU("e", "(/)", "F", "r"), "(/)", "r"), CU("e", "(/)", "F", "r")))
    v = c.st("eqtrd", [k0, cu], g("e", "r", "(/)", "r"))
    b2 = ti.base_close(ralsn_base(p, c, "q", "r", vexl(p, "r"), xc, XT("e", "(/)", "r"), lambda q: g("e", "r", "(/)", q), v))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sR = c.get("r e. %s" % D2)
    pi.Rlabs = {"r": sR}
    pi.chain_to = lambda cc: [c.H] if cc is c else [c.H, cc.H]
    XS = XT("e", "suc n", "r")
    cueq, LAM = pi.cueq("F", "r", sR)
    RK = "( r KCons y )"
    DOM = pi.DOM("r")

    def per_u(c4):
        def prove(c6, chain, yD, uX):
            un, rk, sh = at_n(pi, c6, chain, "r", yD, uX, "u")
            uD = c6.st("simpld", [sh], "u e. %s" % D2)
            CUs = CU("e", "suc n", "F", "r")
            a1 = c6.st("syl3anc", [c6.st("a1i", [p.st("fvex", [], "%s e. _V" % CUs)], "%s e. _V" % CUs), up(p, pi.sN, "n e. _om", chain), uD,
                                   p.st("kawsuc", [], "( ( %s e. _V /\\ n e. _om /\\ u e. %s ) -> %s = %s )" % (CUs, D2, AW(CUs, "suc n", "u"), AW("( %s \" { ( u ` n ) } )" % CUs, "n", "u")))],
                       "%s = %s" % (AW(CUs, "suc n", "u"), AW("( %s \" { ( u ` n ) } )" % CUs, "n", "u")))
            a2 = c6.st("imaeq1d", [up(p, cueq, "%s = %s" % (CUs, LAM), chain)], "( %s \" { ( u ` n ) } ) = ( %s \" { ( u ` n ) } )" % (CUs, LAM))
            unD = c6.st("eqeltrd", [un, yD], "( u ` n ) e. %s" % DOM)
            CUy = lambda y: CU(pi.B1, "n", "F", "( r KCons %s )" % y)
            a3 = c6.st("syl", [unD, p.st("lamlbeta", [p.st("!cong", [], "( y = ( u ` n ) -> %s = %s )" % (CUy("y"), CUy("( u ` n )")))],
                                         "( ( u ` n ) e. %s -> ( %s \" { ( u ` n ) } ) = %s )" % (DOM, LAM, CUy("( u ` n )")))],
                       "( %s \" { ( u ` n ) } ) = %s" % (LAM, CUy("( u ` n )")))
            a4, _ = eq_sub(p, c6, un, "( u ` n )", "y", CUy("( u ` n )"))
            a5 = c6.st("eqtrd", [c6.st("eqtrd", [a2, a3], "( %s \" { ( u ` n ) } ) = %s" % (CUs, CUy("( u ` n )"))), a4],
                       "( %s \" { ( u ` n ) } ) = %s" % (CUs, CUy("y")))
            a6, _ = eq_sub(p, c6, a5, "( %s \" { ( u ` n ) } )" % CUs, CUy("y"), AW("( %s \" { ( u ` n ) } )" % CUs, "n", "u"))
            ihl = pi.ih(c6, chain, RK, rk, [])
            a7 = rsp_at(p, c6, "q", "u", XT(pi.B1, "n", RK), lambda q: g(pi.B1, RK, "n", q), ihl, uX)
            t = c6.st("eqtrd", [c6.st("eqtrd", [a1, a6], "%s = %s" % (AW(CUs, "suc n", "u"), AW(CUy("y"), "n", "u"))), a7], g("e", "r", "suc n", "u"))
            return g("e", "r", "suc n", "u"), t
        return step_pick(pi, c4, "r", sR, "u", c4.get("u e. %s" % XS), prove)[0]
    res = ral_intro(p, c, "q", "u", XS, lambda q: g("e", "r", "suc n", q), per_u)
    ti.finish(b2, ti.step_close(res))
    p.done()


def gen_kiba():
    p = P("kiba", "The value of an application to a run of bound variables is the iterated application to their values.", hyps=["kiba.1 |- H e. _V"])
    ctx_t = ("S e. %s" % D1, "T e. %s" % D3)
    KIH = lambda r: KI("H", W("S", r, "T"))
    concl = lambda i, r, C: "%s = %s" % (KI("( ( KBa ` <. H , %s >. ) ` %s )" % (C, i), W("S", r, "T")), AW(KIH(r), C, SHw(r, i)))
    ti = TInd(p, ctx_t, lambda i, r, C: None, concl, vs=("i", "r"), ivs=("j", "t"), doms=("_om", D2))
    c = ti.base_ctx()
    si, sR = c.get("i e. _om"), c.get("r e. %s" % D2)
    sh = c.st("syl2anc", [sR, si, p.st("kshncl", [], "( ( r e. %s /\\ i e. _om ) -> %s e. %s )" % (D2, SHw("r", "i"), D2))], "%s e. %s" % (SHw("r", "i"), D2))
    k0 = c.st("syl", [si, p.st("kba0", ["kiba.1"], "( i e. _om -> ( ( KBa ` <. H , (/) >. ) ` i ) = H )")], "( ( KBa ` <. H , (/) >. ) ` i ) = H")
    l, lt = eq_sub(p, c, k0, "( ( KBa ` <. H , (/) >. ) ` i )", "H", KI("( ( KBa ` <. H , (/) >. ) ` i )", W("S", "r", "T")))
    r0 = c.st("syl2anc", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KIH("r"))], "%s e. _V" % KIH("r")), sh,
                          p.st("kaw0", [], "( ( %s e. _V /\\ %s e. %s ) -> %s = %s )" % (KIH("r"), SHw("r", "i"), D2, AW(KIH("r"), "(/)", SHw("r", "i")), KIH("r")))],
              "%s = %s" % (AW(KIH("r"), "(/)", SHw("r", "i")), KIH("r")))
    b2 = ti.base_close(c.st("eqtr4d", [l, r0], concl("i", "r", "(/)")))
    c = ti.step_ctx()
    si, sR, sN = c.get("i e. _om"), c.get("r e. %s" % D2), c.get("n e. _om")
    sS, sT = c.get("S e. %s" % D1), c.get("T e. %s" % D3)
    srt = c.st("3jca", [sS, sR, sT], "( S e. %s /\\ r e. %s /\\ T e. %s )" % (D1, D2, D3))
    ssi = c.st("syl", [si, p.st("peano2", [], "( i e. _om -> suc i e. _om )")], "suc i e. _om")
    BA = lambda C, i: "( ( KBa ` <. H , %s >. ) ` %s )" % (C, i)
    APP = "<. 3o , <. %s , <. (/) , i >. >. >." % BA("n", "suc i")
    k1 = c.st("syl2anc", [sN, si, p.st("kbas", ["kiba.1"], "( ( n e. _om /\\ i e. _om ) -> %s = %s )" % (BA("suc n", "i"), APP))], "%s = %s" % (BA("suc n", "i"), APP))
    WW = W("S", "r", "T")
    l1, _ = eq_sub(p, c, k1, BA("suc n", "i"), APP, KI(BA("suc n", "i"), WW))
    ia = c.st("syl", [srt, p.st("kiat", [p.st("fvex", [], "%s e. _V" % BA("n", "suc i")), p.st("opex", [], "<. (/) , i >. e. _V")],
                                "( ( S e. %s /\\ r e. %s /\\ T e. %s ) -> %s = ( %s \" { %s } ) )" % (D1, D2, D3, KI(APP, WW), KI(BA("n", "suc i"), WW), KI("<. (/) , i >.", WW)))],
              "%s = ( %s \" { %s } )" % (KI(APP, WW), KI(BA("n", "suc i"), WW), KI("<. (/) , i >.", WW)))
    ib = c.st("syl", [srt, p.st("kibt", [vexl(p, "i")], "( ( S e. %s /\\ r e. %s /\\ T e. %s ) -> %s = ( r ` i ) )" % (D1, D2, D3, KI("<. (/) , i >.", WW)))],
              "%s = ( r ` i )" % KI("<. (/) , i >.", WW))
    ia2, _ = rw(p, c, ia, "%s = ( %s \" { %s } )" % (KI(APP, WW), KI(BA("n", "suc i"), WW), KI("<. (/) , i >.", WW)), ib, KI("<. (/) , i >.", WW), "( r ` i )")
    # IH at ( suc i , r )
    allp = c.get(ti.PH("n", "j", "t"))
    ALLb = ti.ALL("n", "j", "t")
    allp2 = c.st("mpd", [c.get(ti.CTX), allp], ALLb)
    r2s = p.st("rspc2v", [p.st("!cong", [], "( j = suc i -> ( %s <-> %s ) )" % (concl("j", "t", "n"), concl("suc i", "t", "n"))),
                          p.st("!cong", [], "( t = r -> ( %s <-> %s ) )" % (concl("suc i", "t", "n"), concl("suc i", "r", "n")))],
               "( ( suc i e. _om /\\ r e. %s ) -> ( %s -> %s ) )" % (D2, ALLb, concl("suc i", "r", "n")))
    ih = c.st("sylc", [c.st("jca", [ssi, sR], "( suc i e. _om /\\ r e. %s )" % D2), allp2, r2s], concl("suc i", "r", "n"))
    l2 = c.st("imaeq1d", [ih], "( %s \" { ( r ` i ) } ) = ( %s \" { ( r ` i ) } )" % (KI(BA("n", "suc i"), WW), AW(KIH("r"), "n", SHw("r", "suc i"))))
    L = c.st("eqtrd", [c.st("eqtrd", [l1, ia2], "%s = ( %s \" { ( r ` i ) } )" % (KI(BA("suc n", "i"), WW), KI(BA("n", "suc i"), WW))), l2],
             "%s = ( %s \" { ( r ` i ) } )" % (KI(BA("suc n", "i"), WW), AW(KIH("r"), "n", SHw("r", "suc i"))))
    # right side
    sh = c.st("syl2anc", [sR, si, p.st("kshncl", [], "( ( r e. %s /\\ i e. _om ) -> %s e. %s )" % (D2, SHw("r", "i"), D2))], "%s e. %s" % (SHw("r", "i"), D2))
    SHi = SHw("r", "i")
    kv = c.st("syl3anc", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KIH("r"))], "%s e. _V" % KIH("r")), sN, sh,
                          p.st("kawsnoc", [], "( ( %s e. _V /\\ n e. _om /\\ %s e. %s ) -> %s = ( %s \" { ( %s ` (/) ) } ) )" % (KIH("r"), SHi, D2, AW(KIH("r"), "suc n", SHi), AW(KIH("r"), "n", SHv(SHi)), SHi))],
              "%s = ( %s \" { ( %s ` (/) ) } )" % (AW(KIH("r"), "suc n", SHi), AW(KIH("r"), "n", SHv(SHi)), SHi))
    # SHv(SHi) = SHw(r, suc i)
    c7 = Ctx(p, (c.t, "v e. _om"))
    ch7 = [c.H, c7.H]
    vo = c7.get("v e. _om")
    svo = c7.st("syl", [vo, p.st("peano2", [], "( v e. _om -> suc v e. _om )")], "suc v e. _om")
    f1 = c7.st("syl", [svo, p.st("fvmpt", [p.st("!cong", [], "( w = suc v -> ( r ` ( i +o w ) ) = ( r ` ( i +o suc v ) ) )"),
                                         p.st("eqid", [], "%s = %s" % (SHi, SHi)), p.st("fvex", [], "( r ` ( i +o suc v ) ) e. _V")],
                                  "( suc v e. _om -> ( %s ` suc v ) = ( r ` ( i +o suc v ) ) )" % SHi)], "( %s ` suc v ) = ( r ` ( i +o suc v ) )" % SHi)
    f2 = c7.st("syl2anc", [up(p, si, "i e. _om", ch7), vo, p.st("nnsucadd", [], "( ( i e. _om /\\ v e. _om ) -> ( suc i +o v ) = ( i +o suc v ) )")],
               "( suc i +o v ) = ( i +o suc v )")
    f3 = c7.st("eqtr4d", [f1, c7.st("fveq2d", [f2], "( r ` ( suc i +o v ) ) = ( r ` ( i +o suc v ) )")], "( %s ` suc v ) = ( r ` ( suc i +o v ) )" % SHi)
    m1 = p.st("mpteq2dva", [f3], "( %s -> %s = ( v e. _om |-> ( r ` ( suc i +o v ) ) ) )" % (c.H, SHv(SHi)))
    m2 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = w -> ( r ` ( suc i +o v ) ) = ( r ` ( suc i +o w ) ) )")],
                           "( v e. _om |-> ( r ` ( suc i +o v ) ) ) = %s" % SHw("r", "suc i"))], "( v e. _om |-> ( r ` ( suc i +o v ) ) ) = %s" % SHw("r", "suc i"))
    m3 = c.st("eqtrd", [m1, m2], "%s = %s" % (SHv(SHi), SHw("r", "suc i")))
    z1 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    z2 = c.st("syl", [z1, p.st("fvmpt", [p.st("!cong", [], "( w = (/) -> ( r ` ( i +o w ) ) = ( r ` ( i +o (/) ) ) )"),
                                         p.st("eqid", [], "%s = %s" % (SHi, SHi)), p.st("fvex", [], "( r ` ( i +o (/) ) ) e. _V")],
                                  "( (/) e. _om -> ( %s ` (/) ) = ( r ` ( i +o (/) ) ) )" % SHi)], "( %s ` (/) ) = ( r ` ( i +o (/) ) )" % SHi)
    z3 = c.st("fveq2d", [c.st("syl", [si, p.st("nna0", [], "( i e. _om -> ( i +o (/) ) = i )")], "( i +o (/) ) = i")], "( r ` ( i +o (/) ) ) = ( r ` i )")
    z4 = c.st("eqtrd", [z2, z3], "( %s ` (/) ) = ( r ` i )" % SHi)
    R1, R1t = eq_sub(p, c, m3, SHv(SHi), SHw("r", "suc i"), "( %s \" { ( %s ` (/) ) } )" % (AW(KIH("r"), "n", SHv(SHi)), SHi))
    R2, R2t = eq_sub(p, c, z4, "( %s ` (/) )" % SHi, "( r ` i )", R1t)
    R = c.st("eqtrd", [c.st("eqtrd", [kv, R1], "%s = %s" % (AW(KIH("r"), "suc n", SHi), R1t)), R2], "%s = %s" % (AW(KIH("r"), "suc n", SHi), R2t))
    st = c.st("eqtr4d", [L, R], concl("i", "r", "suc n"))
    ti.finish(b2, ti.step_close(st), "C")
    p.done()

# ------------------------------------------------------------------ tuples of the last n values
GT = lambda R: "( k e. _om , t e. _V |-> <. ( %s ` k ) , t >. )" % R
SQ = lambda R: "seqom ( %s , (/) )" % GT(R)
KTUDEF = """$c KTu $.
$( Extend class notation with the tuple of the last values of a valuation. $)
cktu $a class KTu $.
${
  $d k n r t $.
  $( Define ` ( r KTu n ) ` , the nested pairs
     ` <. ( r ` ( n - 1 ) ) , <. ... , <. ( r ` 0 ) , (/) >. ... >. >. ` . $)
  df-ktu $a |- KTu = ( r e. _V , n e. _om |-> ( %s ` n ) ) $.
$}
""" % SQ("r")


def gen_ktu():
    kh.L.extend(KTUDEF.split("\n"))
    p = P("ktuval", "The value of ` KTu ` .")
    m1 = p.st("!cong", [], "( r = R -> %s = %s )" % (GT("r"), GT("R")))
    m3 = p.st("jca", [m1, p.st("eqidd", [], "( r = R -> (/) = (/) )")], "( r = R -> ( %s = %s /\\ (/) = (/) ) )" % (GT("r"), GT("R")))
    m4 = p.st("syl", [m3, p.st("seqomeq12", [], "( ( %s = %s /\\ (/) = (/) ) -> %s = %s )" % (GT("r"), GT("R"), SQ("r"), SQ("R")))], "( r = R -> %s = %s )" % (SQ("r"), SQ("R")))
    m5 = p.st("fveq1d", [m4], "( r = R -> ( %s ` n ) = ( %s ` n ) )" % (SQ("r"), SQ("R")))
    m6 = p.st("fveq2", [], "( n = N -> ( %s ` n ) = ( %s ` N ) )" % (SQ("R"), SQ("R")))
    df = p.st("df-ktu", [], "KTu = ( r e. _V , n e. _om |-> ( %s ` n ) )" % SQ("r"))
    p.st("ovmpo", [m5, m6, df, p.st("fvex", [], "( %s ` N ) e. _V" % SQ("R"))], "( ( R e. _V /\\ N e. _om ) -> ( R KTu N ) = ( %s ` N ) )" % SQ("R"))
    p.done()
    p = P("ktu0", "The tuple of no values.")
    a = p.st("mpan2", [p.st("peano1", [], "(/) e. _om"), p.st("ktuval", [], "( ( R e. _V /\\ (/) e. _om ) -> ( R KTu (/) ) = ( %s ` (/) ) )" % SQ("R"))],
             "( R e. _V -> ( R KTu (/) ) = ( %s ` (/) ) )" % SQ("R"))
    b = p.st("ax-mp", [p.st("0ex", [], "(/) e. _V"), p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SQ("R"), SQ("R")))], "( (/) e. _V -> ( %s ` (/) ) = (/) )" % SQ("R"))],
             "( %s ` (/) ) = (/)" % SQ("R"))
    p.st("eqtrdi", [a, b], "( R e. _V -> ( R KTu (/) ) = (/) )")
    p.done()
    p = P("ktusuc", "The tuple of ` n + 1 ` values.")
    c = Ctx(p, ("R e. _V", "N e. _om"))
    sR, sN = c.get("R e. _V"), c.get("N e. _om")
    sn = c.st("syl", [sN, p.st("peano2", [], "( N e. _om -> suc N e. _om )")], "suc N e. _om")
    a = c.st("syl2anc", [sR, sn, p.st("ktuval", [], "( ( R e. _V /\\ suc N e. _om ) -> ( R KTu suc N ) = ( %s ` suc N ) )" % SQ("R"))], "( R KTu suc N ) = ( %s ` suc N )" % SQ("R"))
    b = c.st("syl", [sN, p.st("seqomsuc", [p.st("eqid", [], "%s = %s" % (SQ("R"), SQ("R")))], "( N e. _om -> ( %s ` suc N ) = ( N %s ( %s ` N ) ) )" % (SQ("R"), GT("R"), SQ("R")))],
             "( %s ` suc N ) = ( N %s ( %s ` N ) )" % (SQ("R"), GT("R"), SQ("R")))
    X = "( %s ` N )" % SQ("R")
    GTab = "( a e. _om , b e. _V |-> <. ( R ` a ) , b >. )"
    cb = p.st("cbvmpov", [p.st("!cong", [], "( k = a -> <. ( R ` k ) , t >. = <. ( R ` a ) , t >. )"), p.st("!cong", [], "( t = b -> <. ( R ` a ) , t >. = <. ( R ` a ) , b >. )")],
              "%s = %s" % (GT("R"), GTab))
    o = p.st("ovmpo", [p.st("!cong", [], "( a = N -> <. ( R ` a ) , b >. = <. ( R ` N ) , b >. )"), p.st("!cong", [], "( b = %s -> <. ( R ` N ) , b >. = <. ( R ` N ) , %s >. )" % (X, X)),
                       cb, p.st("opex", [], "<. ( R ` N ) , %s >. e. _V" % X)],
             "( ( N e. _om /\\ %s e. _V ) -> ( N %s %s ) = <. ( R ` N ) , %s >. )" % (X, GT("R"), X, X))
    o2 = c.st("syl2anc", [sN, c.st("a1i", [p.st("fvex", [], "%s e. _V" % X)], "%s e. _V" % X), o], "( N %s %s ) = <. ( R ` N ) , %s >." % (GT("R"), X, X))
    v = c.st("syl2anc", [sR, sN, p.st("ktuval", [], "( ( R e. _V /\\ N e. _om ) -> ( R KTu N ) = %s )" % X)], "( R KTu N ) = %s" % X)
    o3 = c.st("opeq2d", [v], "<. ( R ` N ) , ( R KTu N ) >. = <. ( R ` N ) , %s >." % X)
    t = c.st("eqtrd", [c.st("eqtrd", [a, b], "( R KTu suc N ) = ( N %s %s )" % (GT("R"), X)), o2], "( R KTu suc N ) = <. ( R ` N ) , %s >." % X)
    c.st("eqtr4d", [t, o3], "( R KTu suc N ) = <. ( R ` N ) , ( R KTu N ) >.")
    p.done()


def gen_opellaml():
    p = P("opellaml", "A pair of an argument and an element of the body at it belongs to the lambda of the model.", hyps=["opellaml.1 |- ( x = Y -> B = C )"])
    c = Ctx(p, ("Y e. A", "Z e. C"))
    sY, sZ = c.get("Y e. A"), c.get("Z e. C")
    a = c.st("syl", [sY, p.st("snidg", [], "( Y e. A -> Y e. { Y } )")], "Y e. { Y }")
    b = c.st("syl2anc", [a, sZ, p.st("opelxpi", [], "( ( Y e. { Y } /\\ Z e. C ) -> <. Y , Z >. e. ( { Y } X. C ) )")], "<. Y , Z >. e. ( { Y } X. C )")
    x2 = p.st("xpeq12d", [p.st("sneq", [], "( x = Y -> { x } = { Y } )"), "opellaml.1"], "( x = Y -> ( { x } X. B ) = ( { Y } X. C ) )")
    x3 = p.st("eleq2d", [x2], "( x = Y -> ( <. Y , Z >. e. ( { x } X. B ) <-> <. Y , Z >. e. ( { Y } X. C ) ) )")
    r = p.st("rspcev", [x3], "( ( Y e. A /\\ <. Y , Z >. e. ( { Y } X. C ) ) -> E. x e. A <. Y , Z >. e. ( { x } X. B ) )")
    e = c.st("syl2anc", [sY, b, r], "E. x e. A <. Y , Z >. e. ( { x } X. B )")
    f = c.st("sylibr", [e, p.st("eliun", [], "( <. Y , Z >. e. U_ x e. A ( { x } X. B ) <-> E. x e. A <. Y , Z >. e. ( { x } X. B ) )")], "<. Y , Z >. e. U_ x e. A ( { x } X. B )")
    c.st("eleqtrrd", [f, c.st("a1i", [p.st("df-laml", [], "LamL x e. A B = U_ x e. A ( { x } X. B )")], "LamL x e. A B = U_ x e. A ( { x } X. B )")], "<. Y , Z >. e. LamL x e. A B")
    p.done()


def gen_kcutu():
    p = P("kcutu", "The tuple of the values of a reached valuation, ended by ` (/) ` in the body, belongs to the iterated lambda.")
    ctx_t = (("S e. %s" % D1, "T e. %s" % D3), "F e. %s" % FD)
    g = lambda e, r, N, q: "( (/) e. ( F ` %s ) -> ( %s KTu %s ) e. %s )" % (q, q, N, CU(e, N, "F", r))
    concl = lambda e, r, N: "A. q e. %s %s" % (XT(e, N, r), g(e, r, N, "q"))
    ti = TInd(p, ctx_t, lambda e, r, N: KPS(e, N), concl)
    c = ti.base_ctx()
    sE, sR = c.get("e e. KEx"), c.get("r e. %s" % D2)
    xc = xt0(p, c, "e", sE, "r", sR)
    cu = cu0(p, c, "e", sE, "F", "r", sR)
    k0 = c.st("a1i", [p.st("ax-mp", [vexl(p, "r"), p.st("ktu0", [], "( r e. _V -> ( r KTu (/) ) = (/) )")], "( r KTu (/) ) = (/)")], "( r KTu (/) ) = (/)")
    q = c.st("eleq12d", [k0, cu], "( ( r KTu (/) ) e. %s <-> (/) e. ( F ` r ) )" % CU("e", "(/)", "F", "r"))
    v = c.st("biimprd", [q], g("e", "r", "(/)", "r"))
    b2 = ti.base_close(ralsn_base(p, c, "q", "r", vexl(p, "r"), xc, XT("e", "(/)", "r"), lambda q: g("e", "r", "(/)", q), v))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sR = c.get("r e. %s" % D2)
    pi.Rlabs = {"r": sR}
    pi.chain_to = lambda cc: [c.H] if cc is c else [c.H, cc.H]
    XS = XT("e", "suc n", "r")
    cueq, LAM = pi.cueq("F", "r", sR)
    RK = "( r KCons y )"
    DOM = pi.DOM("r")

    def per_u(c4):
        def prove(c6, chain, yD, uX):
            un, rk, sh = at_n(pi, c6, chain, "r", yD, uX, "u")
            ihl = pi.ih(c6, chain, RK, rk, [])
            iu = rsp_at(p, c6, "q", "u", XT(pi.B1, "n", RK), lambda q: g(pi.B1, RK, "n", q), ihl, uX)
            c8 = Ctx(p, (c6.t, "(/) e. ( F ` u )"))
            ch8 = chain + [c8.H]
            m1 = c8.st("mpd", [c8.get("(/) e. ( F ` u )"), up(p, iu, g(pi.B1, RK, "n", "u"), [c6.H, c8.H])], "( u KTu n ) e. %s" % CU(pi.B1, "n", "F", RK))
            m2, m2t = rw(p, c8, m1, "( u KTu n ) e. %s" % CU(pi.B1, "n", "F", RK), up(p, c6.st("eqcomd", [un], "y = ( u ` n )"), "y = ( u ` n )", [c6.H, c8.H]), "y", "( u ` n )")
            unD = up(p, c6.st("eqeltrd", [un, yD], "( u ` n ) e. %s" % DOM), "( u ` n ) e. %s" % DOM, [c6.H, c8.H])
            CUy = lambda y: CU(pi.B1, "n", "F", "( r KCons %s )" % y)
            m4 = c8.st("syl2anc", [unD, m2, p.st("opellaml", [p.st("!cong", [], "( y = ( u ` n ) -> %s = %s )" % (CUy("y"), CUy("( u ` n )")))],
                                                 "( ( ( u ` n ) e. %s /\\ ( u KTu n ) e. %s ) -> <. ( u ` n ) , ( u KTu n ) >. e. %s )" % (DOM, CUy("( u ` n )"), LAM))],
                       "<. ( u ` n ) , ( u KTu n ) >. e. %s" % LAM)
            m5 = c8.st("syl2anc", [c8.st("a1i", [vexl(p, "u")], "u e. _V"), up(p, pi.sN, "n e. _om", ch8), p.st("ktusuc", [], "( ( u e. _V /\\ n e. _om ) -> ( u KTu suc n ) = <. ( u ` n ) , ( u KTu n ) >. )")],
                       "( u KTu suc n ) = <. ( u ` n ) , ( u KTu n ) >.")
            m6 = c8.st("eqeltrd", [m5, m4], "( u KTu suc n ) e. %s" % LAM)
            m7 = c8.st("eleqtrrd", [m6, up(p, cueq, "%s = %s" % (CU("e", "suc n", "F", "r"), LAM), ch8)], "( u KTu suc n ) e. %s" % CU("e", "suc n", "F", "r"))
            G = g("e", "r", "suc n", "u")
            return G, p.st("ex", [m7], "( %s -> %s )" % (c6.H, G))
        return step_pick(pi, c4, "r", sR, "u", c4.get("u e. %s" % XS), prove)[0]
    res = ral_intro(p, c, "q", "u", XS, lambda q: g("e", "r", "suc n", q), per_u)
    ti.finish(b2, ti.step_close(res))
    p.done()


# ------------------------------------------------------------------ application to a tuple
STP = "( z e. _V |-> <. ( ( 1st ` z ) \" { ( 1st ` ( 2nd ` z ) ) } ) , ( 2nd ` ( 2nd ` z ) ) >. )"
RT_ = lambda V, U: "rec ( %s , <. %s , %s >. )" % (STP, V, U)
KATDEF = """$c KAt $.
$( Extend class notation with application to the components of a tuple. $)
ckat $a class KAt $.
${
  $d x z $.
  $( Define ` ( KAt ` <. a , <. n , t >. >. ) ` , the value ` a ` applied
     to the first ` n ` components of the nested pairs ` t ` in order. $)
  df-kat $a |- KAt = ( x e. _V |-> ( 1st ` ( %s ` ( 1st ` ( 2nd ` x ) ) ) ) ) $.
$}
""" % RT_("( 1st ` x )", "( 2nd ` ( 2nd ` x ) )")


def AT(V, N, U):
    return "( KAt ` <. %s , <. %s , %s >. >. )" % (V, N, U)


def gen_kat():
    kh.L.extend(KATDEF.split("\n"))
    # a recursion started one step later
    p = P("rdgsucsh", "A value of a recursion after ` n + 1 ` steps is the value after ` n ` steps of the recursion started at the next value.", hyps=["rdgsucsh.1 |- A e. _V"])
    PHm = lambda m: "( rec ( F , A ) ` suc %s ) = ( rec ( F , ( F ` A ) ) ` %s )" % (m, m)
    f1 = p.st("!cong", [], "( m = (/) -> ( %s <-> %s ) )" % (PHm("m"), PHm("(/)")))
    f2 = p.st("!cong", [], "( m = n -> ( %s <-> %s ) )" % (PHm("m"), PHm("n")))
    f3 = p.st("!cong", [], "( m = suc n -> ( %s <-> %s ) )" % (PHm("m"), PHm("suc n")))
    f4 = p.st("!cong", [], "( m = N -> ( %s <-> %s ) )" % (PHm("m"), PHm("N")))
    a = p.st("ax-mp", [p.st("0elon", [], "(/) e. On"), p.st("rdgsuc", [], "( (/) e. On -> ( rec ( F , A ) ` suc (/) ) = ( F ` ( rec ( F , A ) ` (/) ) ) )")],
             "( rec ( F , A ) ` suc (/) ) = ( F ` ( rec ( F , A ) ` (/) ) )")
    b = p.st("fveq2i", [p.st("rdg0", ["rdgsucsh.1"], "( rec ( F , A ) ` (/) ) = A")], "( F ` ( rec ( F , A ) ` (/) ) ) = ( F ` A )")
    cc = p.st("rdg0", [p.st("fvex", [], "( F ` A ) e. _V")], "( rec ( F , ( F ` A ) ) ` (/) ) = ( F ` A )")
    base = p.st("eqtr4i", [p.st("eqtri", [a, b], "( rec ( F , A ) ` suc (/) ) = ( F ` A )"), cc], PHm("(/)"))
    c = Ctx(p, ("n e. _om", PHm("n")))
    sN = c.get("n e. _om")
    sno = c.st("syl", [c.st("syl", [sN, p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om"), p.st("nnon", [], "( suc n e. _om -> suc n e. On )")], "suc n e. On")
    no = c.st("syl", [sN, p.st("nnon", [], "( n e. _om -> n e. On )")], "n e. On")
    l = c.st("syl", [sno, p.st("rdgsuc", [], "( suc n e. On -> ( rec ( F , A ) ` suc suc n ) = ( F ` ( rec ( F , A ) ` suc n ) ) )")],
             "( rec ( F , A ) ` suc suc n ) = ( F ` ( rec ( F , A ) ` suc n ) )")
    m = c.st("fveq2d", [c.get(PHm("n"))], "( F ` ( rec ( F , A ) ` suc n ) ) = ( F ` ( rec ( F , ( F ` A ) ) ` n ) )")
    r = c.st("syl", [no, p.st("rdgsuc", [], "( n e. On -> ( rec ( F , ( F ` A ) ) ` suc n ) = ( F ` ( rec ( F , ( F ` A ) ) ` n ) ) )")],
             "( rec ( F , ( F ` A ) ) ` suc n ) = ( F ` ( rec ( F , ( F ` A ) ) ` n ) )")
    st = c.st("eqtr4d", [c.st("eqtrd", [l, m], "( rec ( F , A ) ` suc suc n ) = ( F ` ( rec ( F , ( F ` A ) ) ` n ) )"), r], PHm("suc n"))
    p.st("finds", [f1, f2, f3, f4, base, p.st("ex", [st], "( n e. _om -> ( %s -> %s ) )" % (PHm("n"), PHm("suc n")))], "( N e. _om -> %s )" % PHm("N"))
    p.done()
    # katval
    p = P("katval", "The value of ` KAt ` at a triple.")
    c = Ctx(p, ("V e. _V", "N e. _om", "U e. _V"))
    X = "<. V , <. N , U >. >."
    body = lambda x: "( 1st ` ( %s ` ( 1st ` ( 2nd ` %s ) ) ) )" % (RT_("( 1st ` %s )" % x, "( 2nd ` ( 2nd ` %s ) )" % x), x)
    cg = p.st("!cong", [], "( x = %s -> %s = %s )" % (X, body("x"), body(X)))
    df = p.st("df-kat", [], "KAt = ( x e. _V |-> %s )" % body("x"))
    e = p.st("fvmpt", [cg, df, p.st("fvex", [], "%s e. _V" % body(X))], "( %s e. _V -> ( KAt ` %s ) = %s )" % (X, X, body(X)))
    e2 = c.st("a1i", [p.st("ax-mp", [p.st("opex", [], "%s e. _V" % X), e], "( KAt ` %s ) = %s" % (X, body(X)))], "( KAt ` %s ) = %s" % (X, body(X)))
    sV, sN, sU = c.get("V e. _V"), c.get("N e. _om"), c.get("U e. _V")
    nr = c.st("a1i", [p.st("opex", [], "<. N , U >. e. _V")], "<. N , U >. e. _V")
    rules = [("( 2nd ` %s )" % X, "<. N , U >.", opg(p, c, 2, "V", "<. N , U >.", sV, nr, "_V", "_V")),
             ("( 1st ` %s )" % X, "V", opg(p, c, 1, "V", "<. N , U >.", sV, nr, "_V", "_V")),
             ("( 1st ` <. N , U >. )", "N", opg(p, c, 1, "N", "U", sN, sU, "_om", "_V")),
             ("( 2nd ` <. N , U >. )", "U", opg(p, c, 2, "N", "U", sN, sU, "_om", "_V"))]
    cur, curt = rewrite(p, c, e2, "( KAt ` %s )" % X, body(X), rules)
    assert curt == "( 1st ` ( %s ` N ) )" % RT_("V", "U"), curt
    p.done()
    # kat0
    p = P("kat0", "Applying to no components.")
    c = Ctx(p, ("V e. _V", "U e. _V"))
    sV, sU = c.get("V e. _V"), c.get("U e. _V")
    z = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    a = c.st("syl3anc", [sV, z, sU, p.st("katval", [], "( ( V e. _V /\\ (/) e. _om /\\ U e. _V ) -> %s = ( 1st ` ( %s ` (/) ) ) )" % (AT("V", "(/)", "U"), RT_("V", "U")))],
             "%s = ( 1st ` ( %s ` (/) ) )" % (AT("V", "(/)", "U"), RT_("V", "U")))
    b = c.st("a1i", [p.st("fveq2i", [p.st("rdg0", [p.st("opex", [], "<. V , U >. e. _V")], "( %s ` (/) ) = <. V , U >." % RT_("V", "U"))],
                          "( 1st ` ( %s ` (/) ) ) = ( 1st ` <. V , U >. )" % RT_("V", "U"))], "( 1st ` ( %s ` (/) ) ) = ( 1st ` <. V , U >. )" % RT_("V", "U"))
    o = opg(p, c, 1, "V", "U", sV, sU, "_V", "_V")
    c.st("eqtrd", [c.st("eqtrd", [a, b], "%s = ( 1st ` <. V , U >. )" % AT("V", "(/)", "U")), o], "%s = V" % AT("V", "(/)", "U"))
    p.done()
    # katsuc
    p = P("katsuc", "Applying to ` n + 1 ` components: the first application is to the first component.")
    c = Ctx(p, ("V e. _V", "N e. _om", "U e. _V"))
    sV, sN, sU = c.get("V e. _V"), c.get("N e. _om"), c.get("U e. _V")
    sn = c.st("syl", [sN, p.st("peano2", [], "( N e. _om -> suc N e. _om )")], "suc N e. _om")
    a = c.st("syl3anc", [sV, sn, sU, p.st("katval", [], "( ( V e. _V /\\ suc N e. _om /\\ U e. _V ) -> %s = ( 1st ` ( %s ` suc N ) ) )" % (AT("V", "suc N", "U"), RT_("V", "U")))],
             "%s = ( 1st ` ( %s ` suc N ) )" % (AT("V", "suc N", "U"), RT_("V", "U")))
    sh = c.st("syl", [sN, p.st("rdgsucsh", [p.st("opex", [], "<. V , U >. e. _V")], "( N e. _om -> ( %s ` suc N ) = ( rec ( %s , ( %s ` <. V , U >. ) ) ` N ) )" % (RT_("V", "U"), STP, STP))],
              "( %s ` suc N ) = ( rec ( %s , ( %s ` <. V , U >. ) ) ` N )" % (RT_("V", "U"), STP, STP))
    VAL = lambda z: "<. ( ( 1st ` %s ) \" { ( 1st ` ( 2nd ` %s ) ) } ) , ( 2nd ` ( 2nd ` %s ) ) >." % (z, z, z)
    fz = p.st("fvmpt", [p.st("!cong", [], "( z = <. V , U >. -> %s = %s )" % (VAL("z"), VAL("<. V , U >."))), p.st("eqid", [], "%s = %s" % (STP, STP)),
                        p.st("opex", [], "%s e. _V" % VAL("<. V , U >."))], "( <. V , U >. e. _V -> ( %s ` <. V , U >. ) = %s )" % (STP, VAL("<. V , U >.")))
    fz2 = c.st("a1i", [p.st("ax-mp", [p.st("opex", [], "<. V , U >. e. _V"), fz], "( %s ` <. V , U >. ) = %s" % (STP, VAL("<. V , U >.")))], "( %s ` <. V , U >. ) = %s" % (STP, VAL("<. V , U >.")))
    rules = [("( 1st ` <. V , U >. )", "V", opg(p, c, 1, "V", "U", sV, sU, "_V", "_V")), ("( 2nd ` <. V , U >. )", "U", opg(p, c, 2, "V", "U", sV, sU, "_V", "_V"))]
    fz3, fzt = rewrite(p, c, fz2, "( %s ` <. V , U >. )" % STP, VAL("<. V , U >."), rules)
    NV, NU = "( V \" { ( 1st ` U ) } )", "( 2nd ` U )"
    assert fzt == "<. %s , %s >." % (NV, NU), fzt
    b, bt = eq_sub(p, c, fz3, "( %s ` <. V , U >. )" % STP, fzt, "( 1st ` ( rec ( %s , ( %s ` <. V , U >. ) ) ` N ) )" % (STP, STP))
    assert bt == "( 1st ` ( %s ` N ) )" % RT_(NV, NU), bt
    nv = c.st("syl", [sV, p.st("imaexg", [], "( V e. _V -> %s e. _V )" % NV)], "%s e. _V" % NV)
    k = c.st("syl3anc", [nv, sN, c.st("a1i", [p.st("fvex", [], "%s e. _V" % NU)], "%s e. _V" % NU),
                         p.st("katval", [], "( ( %s e. _V /\\ N e. _om /\\ %s e. _V ) -> %s = %s )" % (NV, NU, AT(NV, "N", NU), bt))], "%s = %s" % (AT(NV, "N", NU), bt))
    sh2 = c.st("fveq2d", [sh], "( 1st ` ( %s ` suc N ) ) = ( 1st ` ( rec ( %s , ( %s ` <. V , U >. ) ) ` N ) )" % (RT_("V", "U"), STP, STP))
    t = c.st("eqtrd", [c.st("eqtrd", [a, sh2], "%s = ( 1st ` ( rec ( %s , ( %s ` <. V , U >. ) ) ` N ) )" % (AT("V", "suc N", "U"), STP, STP)), b], "%s = %s" % (AT("V", "suc N", "U"), bt))
    c.st("eqtr4d", [t, k], "%s = %s" % (AT("V", "suc N", "U"), AT(NV, "N", NU)))
    p.done()
    # kattu
    p = P("kattu", "Applying to the tuple of the last ` n ` values of a valuation is applying to those values.")
    concl = lambda a, b, N: "%s = %s" % (AT(a, N, "( %s KTu %s )" % (b, N)), AW(a, N, b))
    ti = TInd(p, None, lambda a, b, N: None, concl, vs=("a", "b"), ivs=("c", "d"), doms=("_V", D2))
    c = ti.base_ctx()
    sa, sb = c.get("a e. _V"), c.get("b e. %s" % D2)
    l = c.st("syl2anc", [sa, c.st("a1i", [p.st("ovex", [], "( b KTu (/) ) e. _V")], "( b KTu (/) ) e. _V"),
                         p.st("kat0", [], "( ( a e. _V /\\ ( b KTu (/) ) e. _V ) -> %s = a )" % AT("a", "(/)", "( b KTu (/) )"))], "%s = a" % AT("a", "(/)", "( b KTu (/) )"))
    r = c.st("syl2anc", [sa, sb, p.st("kaw0", [], "( ( a e. _V /\\ b e. %s ) -> %s = a )" % (D2, AW("a", "(/)", "b")))], "%s = a" % AW("a", "(/)", "b"))
    b2 = ti.base_close(c.st("eqtr4d", [l, r], concl("a", "b", "(/)")))
    c = ti.step_ctx()
    sa, sb, sN = c.get("a e. _V"), c.get("b e. %s" % D2), c.get("n e. _om")
    TU = "( b KTu suc n )"
    l1 = c.st("syl3anc", [sa, sN, c.st("a1i", [p.st("ovex", [], "%s e. _V" % TU)], "%s e. _V" % TU),
                          p.st("katsuc", [], "( ( a e. _V /\\ n e. _om /\\ %s e. _V ) -> %s = %s )" % (TU, AT("a", "suc n", TU), AT("( a \" { ( 1st ` %s ) } )" % TU, "n", "( 2nd ` %s )" % TU)))],
              "%s = %s" % (AT("a", "suc n", TU), AT("( a \" { ( 1st ` %s ) } )" % TU, "n", "( 2nd ` %s )" % TU)))
    ks = c.st("syl2anc", [c.st("elexd", [sb], "b e. _V"), sN, p.st("ktusuc", [], "( ( b e. _V /\\ n e. _om ) -> %s = <. ( b ` n ) , ( b KTu n ) >. )" % TU)],
              "%s = <. ( b ` n ) , ( b KTu n ) >." % TU)
    fx = p.st("fvex", [], "( b ` n ) e. _V")
    ox = p.st("ovex", [], "( b KTu n ) e. _V")
    o1 = c.st("a1i", [p.st("op1st", [fx, ox], "( 1st ` <. ( b ` n ) , ( b KTu n ) >. ) = ( b ` n )")], "( 1st ` <. ( b ` n ) , ( b KTu n ) >. ) = ( b ` n )")
    o2 = c.st("a1i", [p.st("op2nd", [fx, ox], "( 2nd ` <. ( b ` n ) , ( b KTu n ) >. ) = ( b KTu n )")], "( 2nd ` <. ( b ` n ) , ( b KTu n ) >. ) = ( b KTu n )")
    cur, curt = rewrite(p, c, l1, AT("a", "suc n", TU), AT("( a \" { ( 1st ` %s ) } )" % TU, "n", "( 2nd ` %s )" % TU),
                        [(TU, "<. ( b ` n ) , ( b KTu n ) >.", ks), ("( 1st ` <. ( b ` n ) , ( b KTu n ) >. )", "( b ` n )", o1),
                         ("( 2nd ` <. ( b ` n ) , ( b KTu n ) >. )", "( b KTu n )", o2)])
    NA = "( a \" { ( b ` n ) } )"
    assert curt == AT(NA, "n", "( b KTu n )"), curt
    na = c.st("syl", [sa, p.st("imaexg", [], "( a e. _V -> %s e. _V )" % NA)], "%s e. _V" % NA)
    ALLb = ti.ALL("n", "c", "d")
    r2s = p.st("rspc2v", [p.st("!cong", [], "( c = %s -> ( %s <-> %s ) )" % (NA, concl("c", "d", "n"), concl(NA, "d", "n"))),
                          p.st("!cong", [], "( d = b -> ( %s <-> %s ) )" % (concl(NA, "d", "n"), concl(NA, "b", "n")))],
               "( ( %s e. _V /\\ b e. %s ) -> ( %s -> %s ) )" % (NA, D2, ALLb, concl(NA, "b", "n")))
    ih = c.st("sylc", [c.st("jca", [na, sb], "( %s e. _V /\\ b e. %s )" % (NA, D2)), c.get(ti.PH("n", "c", "d")), r2s], concl(NA, "b", "n"))
    ks2 = c.st("syl3anc", [sa, sN, sb, p.st("kawsuc", [], "( ( a e. _V /\\ n e. _om /\\ b e. %s ) -> %s = %s )" % (D2, AW("a", "suc n", "b"), AW(NA, "n", "b")))],
               "%s = %s" % (AW("a", "suc n", "b"), AW(NA, "n", "b")))
    st = c.st("eqtr4d", [c.st("eqtrd", [cur, ih], "%s = %s" % (AT("a", "suc n", TU), AW(NA, "n", "b"))), ks2], concl("a", "b", "suc n"))
    ti.finish(b2, ti.step_close(st))
    p.done()


# ------------------------------------------------------------------ application of an element of a product
def gen_krcapp():
    p = P("krcapp", "An element of the product over ` N ` binders applied to the values of a reached valuation lies in the codomain there.")
    ctx_t = (("S e. %s" % D1, "T e. %s" % D3), "X e. LW")
    KRC = lambda e, N: "( ( KRc ` %s ) ` <. %s , X >. )" % (e, N)
    gz = lambda e, r, N, q, z: "%s e. %s" % (AW(z, N, q), KI("X", W("S", q, "T")))
    gq = lambda e, r, N, q: "A. z e. %s %s" % (KI(KRC(e, N), W("S", r, "T")), gz(e, r, N, q, "z"))
    concl = lambda e, r, N: "A. q e. %s %s" % (XT(e, N, r), gq(e, r, N, "q"))
    ti = TInd(p, ctx_t, lambda e, r, N: KPS(e, N), concl)
    c = ti.base_ctx()
    sE, sR, sX = c.get("e e. KEx"), c.get("r e. %s" % D2), c.get("X e. LW")
    xc = xt0(p, c, "e", sE, "r", sR)
    k0 = c.st("syl2anc", [sX, sE, p.st("krc0", [], "( ( X e. LW /\\ e e. KEx ) -> %s = X )" % KRC("e", "(/)"))], "%s = X" % KRC("e", "(/)"))
    kk, _ = eq_sub(p, c, k0, KRC("e", "(/)"), "X", KI(KRC("e", "(/)"), W("S", "r", "T")))

    def pz(c2):
        zz = c2.get("z e. %s" % KI(KRC("e", "(/)"), W("S", "r", "T")))
        a = c2.st("syl2anc", [c2.st("a1i", [vexl(p, "z")], "z e. _V"), up(p, sR, "r e. %s" % D2, [c.H, c2.H]),
                              p.st("kaw0", [], "( ( z e. _V /\\ r e. %s ) -> %s = z )" % (D2, AW("z", "(/)", "r")))], "%s = z" % AW("z", "(/)", "r"))
        b = c2.st("eleqtrd", [zz, up(p, kk, "%s = %s" % (KI(KRC("e", "(/)"), W("S", "r", "T")), KI("X", W("S", "r", "T"))), [c.H, c2.H])], "z e. %s" % KI("X", W("S", "r", "T")))
        return c2.st("eqeltrd", [a, b], gz("e", "r", "(/)", "r", "z"))
    v = ral_intro(p, c, "z", "z", KI(KRC("e", "(/)"), W("S", "r", "T")), lambda z: gz("e", "r", "(/)", "r", z), pz)
    b2 = ti.base_close(ralsn_base(p, c, "q", "r", vexl(p, "r"), xc, XT("e", "(/)", "r"), lambda q: gq("e", "r", "(/)", q), v))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sR, sX = c.get("r e. %s" % D2), c.get("X e. LW")
    pi.Rlabs = {"r": sR}
    pi.chain_to = lambda cc: [c.H] if cc is c else [c.H, cc.H]
    XS = XT("e", "suc n", "r")
    RK = "( r KCons y )"
    DOM = pi.DOM("r")
    WW = W("S", "r", "T")
    ke, kX = pi.krceq("X", sX)
    k1, k1t = eq_sub(p, c, ke, KRC("e", "suc n"), kX, KI(KRC("e", "suc n"), WW))
    PI = "PiL y e. %s %s" % (DOM, KI(KRC(pi.B1, "n"), W("S", RK, "T")))
    k2 = c.st("syl", [pi.srt("r", sR), p.st("kift", [pi.vA, p.st("fvex", [], "%s e. _V" % KRC(pi.B1, "n"))],
                                            "( ( S e. %s /\\ r e. %s /\\ T e. %s ) -> %s = %s )" % (D1, D2, D3, KI(kX, WW), PI))],
              "%s = %s" % (KI(kX, WW), PI))
    kpi = c.st("eqtrd", [k1, k2], "%s = %s" % (KI(KRC("e", "suc n"), WW), PI))

    def per_u(c4):
        def prove(c6, chain, yD, uX):
            un, rk, sh = at_n(pi, c6, chain, "r", yD, uX, "u")
            uD = c6.st("simpld", [sh], "u e. %s" % D2)
            ihl = pi.ih(c6, chain, RK, rk, [])
            iu = rsp_at(p, c6, "q", "u", XT(pi.B1, "n", RK), lambda q: gq(pi.B1, RK, "n", q), ihl, uX)
            unD = c6.st("eqeltrd", [un, yD], "( u ` n ) e. %s" % DOM)

            def ph(c9):
                ch9 = chain + [c9.H]
                hz = c9.get("h e. %s" % KI(KRC("e", "suc n"), WW))
                h1 = c9.st("eleqtrd", [hz, up(p, kpi, "%s = %s" % (KI(KRC("e", "suc n"), WW), PI), ch9)], "h e. %s" % PI)
                KIy = lambda y: KI(KRC(pi.B1, "n"), W("S", "( r KCons %s )" % y, "T"))
                h2 = c9.st("syl2anc", [h1, up(p, unD, "( u ` n ) e. %s" % DOM, [c6.H, c9.H]),
                                       p.st("pilapp", [p.st("!cong", [], "( y = ( u ` n ) -> %s = %s )" % (KIy("y"), KIy("( u ` n )")))],
                                            "( ( h e. %s /\\ ( u ` n ) e. %s ) -> ( h \" { ( u ` n ) } ) e. %s )" % (PI, DOM, KIy("( u ` n )")))],
                           "( h \" { ( u ` n ) } ) e. %s" % KIy("( u ` n )"))
                e1, _ = eq_sub(p, c9, up(p, un, "( u ` n ) = y", [c6.H, c9.H]), "( u ` n )", "y", KIy("( u ` n )"))
                h3 = c9.st("eleqtrd", [h2, e1], "( h \" { ( u ` n ) } ) e. %s" % KIy("y"))
                HH = "( h \" { ( u ` n ) } )"
                h4 = rsp_at(p, c9, "z", HH, KI(KRC(pi.B1, "n"), W("S", RK, "T")), lambda z: gz(pi.B1, RK, "n", "u", z), up(p, iu, gq(pi.B1, RK, "n", "u"), [c6.H, c9.H]), h3)
                h5 = c9.st("syl3anc", [c9.st("a1i", [vexl(p, "h")], "h e. _V"), up(p, pi.sN, "n e. _om", ch9), up(p, uD, "u e. %s" % D2, [c6.H, c9.H]),
                                       p.st("kawsuc", [], "( ( h e. _V /\\ n e. _om /\\ u e. %s ) -> %s = %s )" % (D2, AW("h", "suc n", "u"), AW(HH, "n", "u")))],
                           "%s = %s" % (AW("h", "suc n", "u"), AW(HH, "n", "u")))
                return c9.st("eqeltrd", [h5, h4], gz("e", "r", "suc n", "u", "h"))
            G = gq("e", "r", "suc n", "u")
            return G, ral_intro(p, c6, "z", "h", KI(KRC("e", "suc n"), WW), lambda z: gz("e", "r", "suc n", "u", z), ph)
        return step_pick(pi, c4, "r", sR, "u", c4.get("u e. %s" % XS), prove)[0]
    res = ral_intro(p, c, "q", "u", XS, lambda q: gq("e", "r", "suc n", q), per_u)
    ti.finish(b2, ti.step_close(res))
    p.done()

# ------------------------------------------------------------------ KCu in LW, KPl
def gen_kculw():
    p = P("kculw", "The iterated lambda over ` N ` binders is in ` LW ` .")
    ctx_t = (("S e. %s" % D1, "T e. %s" % D3), "F e. %s" % FD)
    concl = lambda e, r, N: "%s e. LW" % CU(e, N, "F", r)
    ti = TInd(p, ctx_t, lambda e, r, N: KPS(e, N), concl)
    c = ti.base_ctx()
    sE, sR, sF = c.get("e e. KEx"), c.get("r e. %s" % D2), c.get("F e. %s" % FD)
    cu = cu0(p, c, "e", sE, "F", "r", sR)
    ff = c.st("syl", [sF, p.st("elmapi", [], "( F e. %s -> F : %s --> LW )" % (FD, D2))], "F : %s --> LW" % D2)
    fv = c.st("ffvelcdmd", [ff, sR], "( F ` r ) e. LW")
    b2 = ti.base_close(c.st("eqeltrd", [cu, fv], concl("e", "r", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sR = c.get("r e. %s" % D2)
    cueq, LAM = pi.cueq("F", "r", sR)
    DOM = pi.DOM("r")
    WW = W("S", "r", "T")
    kl = c.st("syl2anc", [pi.aK, pi.srt("r", sR), p.st("kilw", [], "( ( %s e. KEx /\\ ( S e. %s /\\ r e. %s /\\ T e. %s ) ) -> %s e. LW )" % (pi.A1, D1, D2, D3, KI(pi.A1, WW)))],
              "%s e. LW" % KI(pi.A1, WW))
    dl = c.st("syl3anc", [c.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ"), kl, c.st("a1i", [p.st("inss1", [], "%s C_ %s" % (DOM, KI(pi.A1, WW)))], "%s C_ %s" % (DOM, KI(pi.A1, WW))),
                                                p.st("gruss", [], "( ( LW e. Univ /\\ %s e. LW /\\ %s C_ %s ) -> %s e. LW )" % (KI(pi.A1, WW), DOM, KI(pi.A1, WW), DOM))], "%s e. LW" % DOM)
    RK = "( r KCons y )"
    c2 = Ctx(p, (c.t, "y e. %s" % DOM))
    ch2 = [c.H, c2.H]
    rk, yL = pi.rkcons(c2, ch2, "r", up(p, sR, "r e. %s" % D2, ch2), c2.get("y e. %s" % DOM))
    ihl = pi.ih(c2, ch2, RK, rk, [])
    ral = p.st("ralrimiva", [ihl], "( %s -> A. y e. %s %s e. LW )" % (c.H, DOM, CU(pi.B1, "n", "F", RK)))
    ll = c.st("syl2anc", [dl, ral, p.st("kulaml", [], "( ( %s e. LW /\\ A. y e. %s %s e. LW ) -> %s e. LW )" % (DOM, DOM, CU(pi.B1, "n", "F", RK), LAM))], "%s e. LW" % LAM)
    ti.finish(b2, ti.step_close(c.st("eqeltrd", [cueq, ll], concl("e", "r", "suc n"))))
    p.done()


FV = lambda X: "( g e. %s |-> %s )" % (D2, KI(X, W("S", "g", "T")))


def gen_kifd():
    p = P("kifd", "The value of an expression as a function of the bound-variable values.")
    c = Ctx(p, (("S e. %s" % D1, "T e. %s" % D3), "X e. KEx"))
    c2 = Ctx(p, (c.t, "g e. %s" % D2))
    v = c2.st("syl2anc", [c2.get("X e. KEx"), c2.st("3jca", [c2.get("S e. %s" % D1), c2.get("g e. %s" % D2), c2.get("T e. %s" % D3)], "( S e. %s /\\ g e. %s /\\ T e. %s )" % (D1, D2, D3)),
                          p.st("kilw", [], "( ( X e. KEx /\\ ( S e. %s /\\ g e. %s /\\ T e. %s ) ) -> %s e. LW )" % (D1, D2, D3, KI("X", W("S", "g", "T"))))], "%s e. LW" % KI("X", W("S", "g", "T")))
    f = p.st("fmptd", [v, p.st("eqid", [], "%s = %s" % (FV("X"), FV("X")))], "( %s -> %s : %s --> LW )" % (c.H, FV("X"), D2))
    m = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FV("X"), FD, FV("X"), D2))],
             "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FV("X"), FD, FV("X"), D2))
    m2 = c.st("mp2ani", [m, p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2)], "( %s e. %s <-> %s : %s --> LW )" % (FV("X"), FD, FV("X"), D2))
    c.st("mpbird", [f, m2], "%s e. %s" % (FV("X"), FD))
    p.done()

def gen_kbdex():
    p = P("kbdex", "The body after ` N ` binder types is an expression.")
    concl = lambda e, r, N: "( ( KBd ` %s ) ` %s ) e. KEx" % (e, N)
    ti = TInd(p, None, lambda e, r, N: KPS(e, N), concl, doms=("KEx", "1o"))
    c = ti.base_ctx()
    sE = c.get("e e. KEx")
    kb0 = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> ( ( KBd ` e ) ` (/) ) = e )")], "( ( KBd ` e ) ` (/) ) = e")
    b2 = ti.base_close(c.st("eqeltrd", [kb0, sE], concl("e", "r", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    ihl = pi.ih(c, [c.H], "r", c.get("r e. 1o"), [])
    fin = ti.finish(b2, ti.step_close(c.st("eqeltrd", [pi.kbe(), ihl], concl("e", "r", "suc n"))))
    c = Ctx(p, ("A e. KEx", "N e. _om", KPS("A", "N")))
    al = c.st("syl", [c.get("N e. _om"), fin], ti.PH("N"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = A -> ( %s <-> %s ) )" % (ti.body("e", "r", "N"), ti.body("A", "r", "N"))),
                          p.st("!cong", [], "( r = (/) -> ( %s <-> %s ) )" % (ti.body("A", "r", "N"), ti.body("A", "(/)", "N")))],
               "( ( A e. KEx /\\ (/) e. 1o ) -> ( %s -> %s ) )" % (ti.PH("N"), ti.body("A", "(/)", "N")))
    b = c.st("sylc", [c.st("jca", [c.get("A e. KEx"), c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o")], "( A e. KEx /\\ (/) e. 1o )"), al, r2s], ti.body("A", "(/)", "N"))
    c.st("mpd", [c.get(KPS("A", "N")), b], concl("A", "r", "N"))
    p.done()


def gen_kipl():
    p = P("kipl", "Turning the first ` N ` binders of a product into lambdas gives the iterated lambda of the body's value.")
    ctx_t = ("S e. %s" % D1, "T e. %s" % D3)
    KPL = lambda e, N: "( ( KPl ` %s ) ` %s )" % (e, N)
    BD = lambda e, N: "( ( KBd ` %s ) ` %s )" % (e, N)
    concl = lambda e, r, N: "%s = %s" % (KI(KPL(e, N), W("S", r, "T")), CU(e, N, FV(BD(e, N)), r))
    ti = TInd(p, ctx_t, lambda e, r, N: KPS(e, N), concl)

    def fdl(c, X, Xlab):
        return c.st("syl2anc", [c.st("jca", [c.get("S e. %s" % D1), c.get("T e. %s" % D3)], "( S e. %s /\\ T e. %s )" % (D1, D3)), Xlab,
                                p.st("kifd", [], "( ( ( S e. %s /\\ T e. %s ) /\\ %s e. KEx ) -> %s e. %s )" % (D1, D3, X, FV(X), FD))], "%s e. %s" % (FV(X), FD))
    c = ti.base_ctx()
    sE, sR = c.get("e e. KEx"), c.get("r e. %s" % D2)
    kb0 = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> %s = e )" % BD("e", "(/)"))], "%s = e" % BD("e", "(/)"))
    bdK = c.st("eqeltrd", [kb0, sE], "%s e. KEx" % BD("e", "(/)"))
    F0 = FV(BD("e", "(/)"))
    cu = cu0(p, c, "e", sE, F0, "r", sR, fdl(c, BD("e", "(/)"), bdK))
    fr = c.st("syl", [sR, p.st("fvmpt", [p.st("!cong", [], "( g = r -> %s = %s )" % (KI(BD("e", "(/)"), W("S", "g", "T")), KI(BD("e", "(/)"), W("S", "r", "T")))),
                                         p.st("eqid", [], "%s = %s" % (F0, F0)), p.st("fvex", [], "%s e. _V" % KI(BD("e", "(/)"), W("S", "r", "T")))],
                                  "( r e. %s -> ( %s ` r ) = %s )" % (D2, F0, KI(BD("e", "(/)"), W("S", "r", "T"))))], "( %s ` r ) = %s" % (F0, KI(BD("e", "(/)"), W("S", "r", "T"))))
    k2, k2t = eq_sub(p, c, kb0, BD("e", "(/)"), "e", KI(BD("e", "(/)"), W("S", "r", "T")))
    rr = c.st("eqtrd", [c.st("eqtrd", [cu, fr], "%s = %s" % (CU("e", "(/)", F0, "r"), KI(BD("e", "(/)"), W("S", "r", "T")))), k2], "%s = %s" % (CU("e", "(/)", F0, "r"), k2t))
    kp = c.st("syl", [sE, p.st("kpl0", [], "( e e. KEx -> %s = e )" % KPL("e", "(/)"))], "%s = e" % KPL("e", "(/)"))
    ll, llt = eq_sub(p, c, kp, KPL("e", "(/)"), "e", KI(KPL("e", "(/)"), W("S", "r", "T")))
    b2 = ti.base_close(c.st("eqtr4d", [ll, rr], concl("e", "r", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sR = c.get("r e. %s" % D2)
    WW = W("S", "r", "T")
    RK = "( r KCons y )"
    DOM = pi.DOM("r")
    # KPl e ( suc n ) = <. 4o , <. A1 , KPl B1 n >. >.
    e0, plX = pi.eqX(KPL("e", "suc n"), "KPl")
    LM = "<. 4o , <. %s , %s >. >." % (pi.A1, KPL(pi.B1, "n"))
    e1 = c.st("syl", [pi.sN, p.st("kplsuc", [pi.vA, pi.vB], "( n e. _om -> %s = %s )" % (plX, LM))], "%s = %s" % (plX, LM))
    e2 = c.st("eqtrd", [e0, e1], "%s = %s" % (KPL("e", "suc n"), LM))
    l1, _ = eq_sub(p, c, e2, KPL("e", "suc n"), LM, KI(KPL("e", "suc n"), WW))
    LAM1 = "LamL y e. %s %s" % (DOM, KI(KPL(pi.B1, "n"), W("S", RK, "T")))
    l2 = c.st("syl", [pi.srt("r", sR), p.st("kilt", [pi.vA, p.st("fvex", [], "%s e. _V" % KPL(pi.B1, "n"))], "( ( S e. %s /\\ r e. %s /\\ T e. %s ) -> %s = %s )" % (D1, D2, D3, KI(LM, WW), LAM1))],
              "%s = %s" % (KI(LM, WW), LAM1))
    # KBd e ( suc n ) = KBd B1 n ; its value function
    kbe = pi.kbe()
    Fs = FV(BD("e", "suc n"))
    Fb = FV(BD(pi.B1, "n"))
    fe, _ = eq_sub(p, c, kbe, BD("e", "suc n"), BD(pi.B1, "n"), Fs)
    c2 = Ctx(p, (c.t, "y e. %s" % DOM))
    ch2 = [c.H, c2.H]
    rk, yL = pi.rkcons(c2, ch2, "r", up(p, sR, "r e. %s" % D2, ch2), c2.get("y e. %s" % DOM))
    ihl = pi.ih(c2, ch2, RK, rk, [])
    lq = p.st("lameq2dva", [ihl], "( %s -> %s = LamL y e. %s %s )" % (c.H, LAM1, DOM, CU(pi.B1, "n", Fb, RK)))
    # right side: KCu e ( suc n ) Fs r = LamL y KCu B1 n Fs RK ; Fs = Fb
    fsl = c.st("syl2anc", [c.st("jca", [c.get("S e. %s" % D1), c.get("T e. %s" % D3)], "( S e. %s /\\ T e. %s )" % (D1, D3)),
                           c.st("eqeltrd", [kbe, kbdkex(p, c, pi)], "%s e. KEx" % BD("e", "suc n")),
                           p.st("kifd", [], "( ( ( S e. %s /\\ T e. %s ) /\\ %s e. KEx ) -> %s e. %s )" % (D1, D3, BD("e", "suc n"), Fs, FD))], "%s e. %s" % (Fs, FD))
    cueq, LAM2 = pi.cueq(Fs, "r", sR, fsl)
    r2, r2t = eq_sub(p, c, fe, Fs, Fb, LAM2)
    R = c.st("eqtrd", [cueq, r2], "%s = %s" % (CU("e", "suc n", Fs, "r"), r2t))
    L = c.st("eqtrd", [c.st("eqtrd", [l1, l2], "%s = %s" % (KI(KPL("e", "suc n"), WW), LAM1)), lq], "%s = LamL y e. %s %s" % (KI(KPL("e", "suc n"), WW), DOM, CU(pi.B1, "n", Fb, RK)))
    assert r2t == "LamL y e. %s %s" % (DOM, CU(pi.B1, "n", Fb, RK)), r2t
    ti.finish(b2, ti.step_close(c.st("eqtr4d", [L, R], concl("e", "r", "suc n"))))
    p.done()


def kbdkex(p, c, pi):
    """( H -> ( ( KBd ` B1 ) ` n ) e. KEx )"""
    return c.st("syl3anc", [pi.bK, pi.sN, pi.kps_tail(), p.st("kbdex", [], "( ( %s e. KEx /\\ n e. _om /\\ %s ) -> ( ( KBd ` %s ) ` n ) e. KEx )" % (pi.B1, KPS(pi.B1, "n"), pi.B1))], "( ( KBd ` %s ) ` n ) e. KEx" % pi.B1)


if __name__ == "__main__":
    gen_zero("krc0", "KRc", "LW", "X", "Replacing the body after no binders gives the replacement.")
    gen_kpl0()
    gen_sucs()
    gen_arith()
    gen_kxtsh()
    gen_kxtcmp()
    gen_kaw()
    gen_kshncl()
    gen_kcuapp()
    gen_kiba()
    gen_ktu()
    gen_opellaml()
    gen_kcutu()
    gen_kat()
    gen_krcapp()
    gen_kculw()
    gen_kifd()
    gen_kbdex()
    gen_kipl()
    open("k13c.msrc", "w").write("\n".join(kh.L) + "\n")
