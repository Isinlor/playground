#!/usr/bin/env python3
"""v3 (k106, first part): application spines of bound variables
( ` KBa ` ), for a constructor's recursive fields applied to the
parameters.  kbasp: ` ( ( KBa ` <. H , C >. ) ` S ) ` is an application at
each of its first ` C ` spine positions and its spine head after ` C `
steps is ` H ` .  kliftba: lifting it at a cut point not above ` S ` , when
the head is not changed by the lift (a constant, ` kliftcp ` ), gives the
spine at ` N +o S ` .  Both by induction on ` C ` (` finds ` ) for every
start ` S ` .  Writes k106a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13c import rsp_at, ral_intro
from k13b import up, eq_sub
del kh.L[:]

KB = lambda h, cc, s_: "( ( KBa ` <. %s , %s >. ) ` %s )" % (h, cc, s_)
SPb = lambda m, s_: "( A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KSp %s ) = H )" % (m, KB("H", m, s_), KB("H", m, s_), m)
KBASP_PH = lambda m: "A. s e. _om %s" % SPb(m, "s")
KBASP_C = "( C e. _om -> %s )" % KBASP_PH("C")
LIFTH = "( ( KLift ` H ) ` <. N , K >. ) = H"
HYPL = ("N e. _om", "K e. _om", LIFTH)
LFb = lambda m, s_: "( K C_ %s -> ( ( KLift ` %s ) ` <. N , K >. ) = %s )" % (s_, KB("H", m, s_), KB("H", m, "( N +o %s )" % s_))
KLIFTBA_PH = lambda m: "( %s -> A. s e. _om %s )" % (tstr(HYPL), LFb(m, "s"))
KLIFTBA_C = "( C e. _om -> %s )" % KLIFTBA_PH("C")


def finds_all(p, PH, base, step, N):
    """( N e. _om -> PH ( N ) ) from |- PH ( (/) ) and |- ( n e. _om -> ( PH ( n ) -> PH ( suc n ) ) )"""
    f1 = p.st("!cong", [], "( m = (/) -> ( %s <-> %s ) )" % (PH("m"), PH("(/)")))
    f2 = p.st("!cong", [], "( m = n -> ( %s <-> %s ) )" % (PH("m"), PH("n")))
    f3 = p.st("!cong", [], "( m = suc n -> ( %s <-> %s ) )" % (PH("m"), PH("suc n")))
    f4 = p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (N, PH("m"), PH(N)))
    return p.st("finds", [f1, f2, f3, f4, base, step], "( %s e. _om -> %s )" % (N, PH(N)))


def kbas_at(p, c, n, nl, t, tl, hv):
    """( c.H -> KB ( H , suc n , t ) = <. 3o , <. KB ( H , n , suc t ) , <. (/) , t >. >. >. )"""
    R = "<. 3o , <. %s , <. (/) , %s >. >. >." % (KB("H", n, "suc %s" % t), t)
    st = "%s = %s" % (KB("H", "suc %s" % n, t), R)
    return c.st("syl2anc", [nl, tl, p.st("kbas", [hv], "( ( %s e. _om /\\ %s e. _om ) -> %s )" % (n, t, st))], st), R


def gen_kbasp():
    p = P("kbasp", "An application spine of bound variables is an application at each of its first ` C ` spine positions, and its spine head after ` C ` steps is its head.", hyps=["kbasp.1 |- H e. _V"])
    # the base
    cb = Ctx(p, "s e. _om")
    X0 = KB("H", "(/)", "s")
    k0 = cb.st("syl", [cb.get("s e. _om"), p.st("kba0", ["kbasp.1"], "( s e. _om -> %s = H )" % X0)], "%s = H" % X0)
    s0 = cb.st("a1i", [p.st("ksp0", [p.st("fvex", [], "%s e. _V" % X0)], "( %s KSp (/) ) = %s" % (X0, X0))], "( %s KSp (/) ) = %s" % (X0, X0))
    r0 = cb.st("a1i", [p.st("ral0", [], "A. o e. (/) ( 1st ` ( %s KSp o ) ) = 3o" % X0)], "A. o e. (/) ( 1st ` ( %s KSp o ) ) = 3o" % X0)
    b1 = cb.st("jca", [r0, cb.st("eqtrd", [s0, k0], "( %s KSp (/) ) = H" % X0)], SPb("(/)", "s"))
    base = p.st("rgen", [b1], KBASP_PH("(/)"))
    # the step
    cs = Ctx(p, ("n e. _om", KBASP_PH("n")))
    nO, ih = cs.get("n e. _om"), cs.get(KBASP_PH("n"))
    snO = cs.st("syl", [nO, p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")

    def pt(ct):
        ch = [cs.H, ct.H]
        L = lambda lab, st: up(p, lab, st, ch)
        tO = ct.get("t e. _om")
        stO = ct.st("syl", [tO, p.st("peano2", [], "( t e. _om -> suc t e. _om )")], "suc t e. _om")
        X = KB("H", "suc n", "t")
        Y = KB("H", "n", "suc t")
        Tt = "<. (/) , t >."
        ke, R = kbas_at(p, ct, "n", L(nO, "n e. _om"), "t", tO, "kbasp.1")
        ihs = rsp_at(p, ct, "s", "suc t", "_om", lambda s_: SPb("n", s_), L(ih, KBASP_PH("n")), stO)
        ih1 = ct.st("simpld", [ihs], "A. o e. n ( 1st ` ( %s KSp o ) ) = 3o" % Y)
        ih2 = ct.st("simprd", [ihs], "( %s KSp n ) = H" % Y)
        # ( 1st ` ( 2nd ` X ) ) = Y and ( 1st ` X ) = 3o
        BT = "<. %s , %s >." % (Y, Tt)
        o2 = p.st("op2nd", [p.st("elexi", [p.st("3on", [], "3o e. On")], "3o e. _V"), p.st("opex", [], "%s e. _V" % BT)], "( 2nd ` %s ) = %s" % (R, BT))
        o1 = p.st("op1st", [p.st("fvex", [], "%s e. _V" % Y), p.st("opex", [], "%s e. _V" % Tt)], "( 1st ` %s ) = %s" % (BT, Y))
        r12 = p.st("eqtri", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` %s )" % (R, BT)), o1], "( 1st ` ( 2nd ` %s ) ) = %s" % (R, Y))
        x12 = ct.st("eqtrd", [ct.st("fveq2d", [ct.st("fveq2d", [ke], "( 2nd ` %s ) = ( 2nd ` %s )" % (X, R))], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` ( 2nd ` %s ) )" % (X, R)), ct.st("a1i", [r12], "( 1st ` ( 2nd ` %s ) ) = %s" % (R, Y))],
                     "( 1st ` ( 2nd ` %s ) ) = %s" % (X, Y))
        r1 = p.st("op1st", [p.st("elexi", [p.st("3on", [], "3o e. On")], "3o e. _V"), p.st("opex", [], "%s e. _V" % BT)], "( 1st ` %s ) = 3o" % R)
        x1 = ct.st("eqtrd", [ct.st("fveq2d", [ke], "( 1st ` %s ) = ( 1st ` %s )" % (X, R)), ct.st("a1i", [r1], "( 1st ` %s ) = 3o" % R)], "( 1st ` %s ) = 3o" % X)
        xV = p.st("fvex", [], "%s e. _V" % X)
        sucsp = lambda cc, m, ml: cc.st("syl", [ml, p.st("kspsuc", [xV], "( %s e. _om -> ( %s KSp suc %s ) = ( ( 1st ` ( 2nd ` %s ) ) KSp %s ) )" % (m, X, m, X, m))],
                                         "( %s KSp suc %s ) = ( ( 1st ` ( 2nd ` %s ) ) KSp %s )" % (X, m, X, m))
        # the head after suc n steps
        h1 = sucsp(ct, "n", L(nO, "n e. _om"))
        h2 = ct.st("oveq1d", [x12], "( ( 1st ` ( 2nd ` %s ) ) KSp n ) = ( %s KSp n )" % (X, Y))
        hd = ct.st("3eqtrd", [h1, h2, ih2], "( %s KSp suc n ) = H" % X)
        # an application at each position below suc n

        def pk(ck):
            chk = [cs.H, ct.H, ck.H]
            Lk = lambda lab, st: up(p, lab, st, chk)
            kS = ck.get("k1 e. suc n")
            kO = ck.st("syl2anc", [kS, Lk(snO, "suc n e. _om"), p.st("elnn", [], "( ( k1 e. suc n /\\ suc n e. _om ) -> k1 e. _om )")], "k1 e. _om")
            G = "( 1st ` ( %s KSp k1 ) ) = 3o" % X
            # k1 = (/)
            c0 = Ctx(p, (ck.t, "k1 = (/)"))
            Lz = lambda lab, st: up(p, lab, st, [ct.H, ck.H, c0.H])
            z1 = c0.st("oveq2d", [c0.get("k1 = (/)")], "( %s KSp k1 ) = ( %s KSp (/) )" % (X, X))
            z2 = c0.st("a1i", [p.st("ksp0", [xV], "( %s KSp (/) ) = %s" % (X, X))], "( %s KSp (/) ) = %s" % (X, X))
            z3 = c0.st("fveq2d", [c0.st("eqtrd", [z1, z2], "( %s KSp k1 ) = %s" % (X, X))], "( 1st ` ( %s KSp k1 ) ) = ( 1st ` %s )" % (X, X))
            g0 = c0.st("eqtrd", [z3, Lz(x1, "( 1st ` %s ) = 3o" % X)], G)
            i0 = p.st("ex", [g0], "( %s -> ( k1 = (/) -> %s ) )" % (ck.H, G))
            # k1 = suc x with x e. n
            cx = Ctx(p, ((ck.t, "x e. _om"), "k1 = suc x"))
            Lx = lambda lab, st: up(p, lab, st, [ct.H, ck.H, cx.H])
            Lxs = lambda lab, st: up(p, lab, st, [cs.H, ct.H, ck.H, cx.H])
            Lxk = lambda lab, st: up(p, lab, st, [ck.H, cx.H])
            xO, ks = cx.get("x e. _om"), cx.get("k1 = suc x")
            ksn = cx.st("eqeltrrd", [ks, Lxk(kS, "k1 e. suc n")], "suc x e. suc n")
            nord = cx.st("syl", [Lxs(nO, "n e. _om"), p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
            xn = cx.st("mpbird", [ksn, cx.st("syl", [nord, p.st("ordsucelsuc", [], "( Ord n -> ( x e. n <-> suc x e. suc n ) )")], "( x e. n <-> suc x e. suc n )")], "x e. n")
            q1 = cx.st("oveq2d", [ks], "( %s KSp k1 ) = ( %s KSp suc x )" % (X, X))
            q2 = sucsp(cx, "x", xO)
            q3 = cx.st("oveq1d", [Lx(x12, "( 1st ` ( 2nd ` %s ) ) = %s" % (X, Y))], "( ( 1st ` ( 2nd ` %s ) ) KSp x ) = ( %s KSp x )" % (X, Y))
            q4 = cx.st("fveq2d", [cx.st("3eqtrd", [q1, q2, q3], "( %s KSp k1 ) = ( %s KSp x )" % (X, Y))], "( 1st ` ( %s KSp k1 ) ) = ( 1st ` ( %s KSp x ) )" % (X, Y))
            q5 = rsp_at(p, cx, "o", "x", "n", lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (Y, o), Lx(ih1, "A. o e. n ( 1st ` ( %s KSp o ) ) = 3o" % Y), xn)
            g1 = cx.st("eqtrd", [q4, q5], G)
            i1 = p.st("rexlimdva", [p.st("ex", [g1], "( ( %s /\\ x e. _om ) -> ( k1 = suc x -> %s ) )" % (ck.H, G))], "( %s -> ( E. x e. _om k1 = suc x -> %s ) )" % (ck.H, G))
            jo = ck.st("jaod", [i0, i1], "( ( k1 = (/) \\/ E. x e. _om k1 = suc x ) -> %s )" % G)
            ns = ck.st("syl", [kO, p.st("nn0suc", [], "( k1 e. _om -> ( k1 = (/) \\/ E. x e. _om k1 = suc x ) )")], "( k1 = (/) \\/ E. x e. _om k1 = suc x )")
            return ck.st("mpd", [ns, jo], G)
        ap = ral_intro(p, ct, "o", "k1", "suc n", lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (X, o), pk)
        return ct.st("jca", [ap, hd], SPb("suc n", "t"))
    sall = ral_intro(p, cs, "s", "t", "_om", lambda s_: SPb("suc n", s_), pt)
    step = p.st("ex", [sall], "( n e. _om -> ( %s -> %s ) )" % (KBASP_PH("n"), KBASP_PH("suc n")))
    finds_all(p, KBASP_PH, base, step, "C")
    p.done()


def gen_kliftba():
    p = P("kliftba", "Lifting an application spine of bound variables at a cut point not above its start, when the head is not changed by the lift, moves the spine's start by the lift amount.", hyps=["kliftba.1 |- H e. _V"])
    # the base
    c0 = Ctx(p, HYPL)
    nO0, lh0 = c0.get("N e. _om"), c0.get(LIFTH)

    def pb(ct):
        L = lambda lab, st: up(p, lab, st, [c0.H, ct.H])
        tO = ct.get("t e. _om")
        ntO = ct.st("syl2anc", [L(nO0, "N e. _om"), tO, p.st("nnacl", [], "( ( N e. _om /\\ t e. _om ) -> ( N +o t ) e. _om )")], "( N +o t ) e. _om")
        X0 = KB("H", "(/)", "t")
        Y0 = KB("H", "(/)", "( N +o t )")
        k0 = ct.st("syl", [tO, p.st("kba0", ["kliftba.1"], "( t e. _om -> %s = H )" % X0)], "%s = H" % X0)
        l1 = ct.st("fveq1d", [ct.st("fveq2d", [k0], "( KLift ` %s ) = ( KLift ` H )" % X0)], "( ( KLift ` %s ) ` <. N , K >. ) = ( ( KLift ` H ) ` <. N , K >. )" % X0)
        k1 = ct.st("syl", [ntO, p.st("kba0", ["kliftba.1"], "( ( N +o t ) e. _om -> %s = H )" % Y0)], "%s = H" % Y0)
        e = ct.st("3eqtr4d", [L(lh0, LIFTH), l1, k1], "( ( KLift ` %s ) ` <. N , K >. ) = %s" % (X0, Y0))
        return ct.st("a1d", [e], LFb("(/)", "t"))
    base = ral_intro(p, c0, "s", "t", "_om", lambda s_: LFb("(/)", s_), pb)
    # the step
    cs = Ctx(p, (("n e. _om", KLIFTBA_PH("n")), HYPL))
    nO, kO = cs.get("n e. _om"), cs.get("K e. _om")
    NO = cs.get("N e. _om")
    ih0 = cs.st("mpd", [cs.get(tstr(HYPL)), cs.get(KLIFTBA_PH("n"))], "A. s e. _om %s" % LFb("n", "s"))

    def pt(ct):
        tO = ct.get("t e. _om")
        ck = Ctx(p, (ct.t, "K C_ t"))
        ch = [cs.H, ct.H, ck.H]
        Lk = lambda lab, st: up(p, lab, st, ch)
        tOk, nOk, NOk, kOk = Lk(tO, "t e. _om"), Lk(nO, "n e. _om"), Lk(NO, "N e. _om"), Lk(kO, "K e. _om")
        stO = ck.st("syl", [tOk, p.st("peano2", [], "( t e. _om -> suc t e. _om )")], "suc t e. _om")
        ntO = ck.st("syl2anc", [NOk, tOk, p.st("nnacl", [], "( ( N e. _om /\\ t e. _om ) -> ( N +o t ) e. _om )")], "( N +o t ) e. _om")
        X = KB("H", "suc n", "t")
        Y = KB("H", "n", "suc t")
        Tt = "<. (/) , t >."
        LF = lambda x: "( ( KLift ` %s ) ` <. N , K >. )" % x
        ke, R = kbas_at(p, ck, "n", nOk, "t", tOk, "kliftba.1")
        l1 = ck.st("fveq1d", [ck.st("fveq2d", [ke], "( KLift ` %s ) = ( KLift ` %s )" % (X, R))], "%s = %s" % (LF(X), LF(R)))
        C0 = "<. 3o , <. %s , %s >. >." % (LF(Y), LF(Tt))
        l2 = ck.st("syl2anc", [NOk, kOk, p.st("kliftap", [p.st("fvex", [], "%s e. _V" % Y), p.st("opex", [], "%s e. _V" % Tt)], "( ( N e. _om /\\ K e. _om ) -> %s = %s )" % (LF(R), C0))], "%s = %s" % (LF(R), C0))
        kst = ck.st("sstrd", [ck.get("K C_ t"), ck.st("a1i", [p.st("sssucid", [], "t C_ suc t")], "t C_ suc t")], "K C_ suc t")
        ihy = rsp_at(p, ck, "s", "suc t", "_om", lambda s_: LFb("n", s_), Lk(ih0, "A. s e. _om %s" % LFb("n", "s")), stO)
        l3 = ck.st("mpd", [kst, ihy], "%s = %s" % (LF(Y), KB("H", "n", "( N +o suc t )")))
        IFt = "if ( t e. K , t , ( N +o t ) )"
        l4 = ck.st("syl2anc", [NOk, kOk, p.st("kliftbp", [p.st("vex", [], "t e. _V")], "( ( N e. _om /\\ K e. _om ) -> %s = <. (/) , %s >. )" % (LF(Tt), IFt))], "%s = <. (/) , %s >." % (LF(Tt), IFt))
        on = lambda x, xl: ck.st("syl", [xl, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (x, x))], "%s e. On" % x)
        nt = ck.st("mpbid", [ck.get("K C_ t"), ck.st("syl2anc", [on("K", kOk), on("t", tOk), p.st("ontri1", [], "( ( K e. On /\\ t e. On ) -> ( K C_ t <-> -. t e. K ) )")], "( K C_ t <-> -. t e. K )")], "-. t e. K")
        l5 = ck.st("iffalsed", [nt], "%s = ( N +o t )" % IFt)
        l6 = ck.st("syl2anc", [NOk, tOk, p.st("nnasuc", [], "( ( N e. _om /\\ t e. _om ) -> ( N +o suc t ) = suc ( N +o t ) )")], "( N +o suc t ) = suc ( N +o t )")
        e1, cur = eq_sub(p, ck, l3, LF(Y), KB("H", "n", "( N +o suc t )"), C0)
        e2, cur2 = eq_sub(p, ck, l6, "( N +o suc t )", "suc ( N +o t )", cur)
        e3, cur3 = eq_sub(p, ck, l4, LF(Tt), "<. (/) , %s >." % IFt, cur2)
        e4, cur4 = eq_sub(p, ck, l5, IFt, "( N +o t )", cur3)
        l7, R7 = kbas_at(p, ck, "n", nOk, "( N +o t )", ntO, "kliftba.1")
        assert cur4 == R7, cur4
        fin = ck.st("eqtr4d", [ck.st("3eqtrd", [l1, l2, ck.st("3eqtrd", [e1, e2, ck.st("eqtrd", [e3, e4], "%s = %s" % (cur2, cur4))], "%s = %s" % (C0, cur4))], "%s = %s" % (LF(X), cur4)), l7],
                     "%s = %s" % (LF(X), KB("H", "suc n", "( N +o t )")))
        return p.st("ex", [fin], "( %s -> %s )" % (ct.H, LFb("suc n", "t")))
    sall = ral_intro(p, cs, "s", "t", "_om", lambda s_: LFb("suc n", s_), pt)
    s1 = p.st("ex", [sall], "( ( n e. _om /\\ %s ) -> %s )" % (KLIFTBA_PH("n"), KLIFTBA_PH("suc n")))
    step = p.st("ex", [s1], "( n e. _om -> ( %s -> %s ) )" % (KLIFTBA_PH("n"), KLIFTBA_PH("suc n")))
    finds_all(p, KLIFTBA_PH, base, step, "C")
    p.done()


if __name__ == "__main__":
    gen_kbasp()
    gen_kliftba()
    open("k106a.msrc", "w").write("\n".join(kh.L) + "\n")
