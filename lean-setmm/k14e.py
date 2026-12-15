#!/usr/bin/env python3
"""Step 4a (k14, the types of the arguments of an application): ` kity0 `
compares the binder domains of ` ( <. A , G >. KTy h ) ` (the type ` A `
after instantiating ` h ` binders by the arguments ` G ` ) under a
valuation of the context with those of ` A ` under the argument values;
` kity ` concludes that arguments typed by the instantiated domains give a
valuation reached through the binders of ` A ` .  Writes k14e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, W, KI, KPS, trep, rw, eq_sub, up, vexl
from k13c import XT, opg, rewrite, ral_intro, rsp_at, xt0
from k14b import kps_sub, bd_pi, snoc_inst, SNOC
from k14c import KPV, INS, pvcl, pv0, pvsuc, ppdrop_at, shifted
from k14d import CL, BD, INST

TY = lambda k: "( <. A , G >. KTy %s )" % k
DM = lambda e, m: "( 1st ` ( 2nd ` %s ) )" % BD(e, m)
WS = lambda r: W("S", r, "T")
VV = "( k e. _om |-> if ( ( G ` k ) e. KEx , %s , (/) ) )" % KI("( G ` k )", WS("R"))
Q_ = lambda h: KPV("Q", VV, h)
H_t = ((("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("Q e. %s" % D2, "G e. _V")),
       (("A e. KEx", CL("A", "(/)")), ("N e. _om", KPS("A", "N")), "A. k e. N ( G ` k ) e. KEx"))
H = tstr(H_t)


def P1(h, m):
    return "( 1st ` %s ) = 5o" % BD(TY(h), m)


def P2(h, m, z):
    return "%s = %s" % (KI(DM(TY(h), m), WS(KPV("R", z, m))), KI(DM("A", "( %s +o %s )" % (h, m)), WS(KPV(Q_(h), z, m))))


def ALL(h, m="m", z="z"):
    return "A. %s e. _om A. %s e. %s ( ( %s +o %s ) e. N -> ( %s /\\ %s ) )" % (m, z, D2, h, m, P1(h, m), P2(h, m, z))


def CLAIM(h):
    return "( %s C_ N -> ( %s e. KEx /\\ %s ) )" % (h, TY(h), ALL(h))


def PHC(h):
    return "( %s -> %s )" % (H, CLAIM(h))


def vvat(p, c, K, Klab, gk_lab):
    """( H -> ( VV ` K ) = KI(G ` K)(W(R)) ) given ( H -> ( G ` K ) e. KEx )"""
    ITEM = lambda k: "if ( ( G ` %s ) e. KEx , %s , (/) )" % (k, KI("( G ` %s )" % k, WS("R")))
    f = c.st("syl", [Klab, p.st("fvmpt", [p.st("!cong", [], "( k = %s -> %s = %s )" % (K, ITEM("k"), ITEM(K))), p.st("eqid", [], "%s = %s" % (VV, VV)),
                                          p.st("ifex", [p.st("fvex", [], "%s e. _V" % KI("( G ` %s )" % K, WS("R"))), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITEM(K))],
                                   "( %s e. _om -> ( %s ` %s ) = %s )" % (K, VV, K, ITEM(K)))], "( %s ` %s ) = %s" % (VV, K, ITEM(K)))
    i = c.st("iftrued", [gk_lab], "%s = %s" % (ITEM(K), KI("( G ` %s )" % K, WS("R"))))
    return c.st("eqtrd", [f, i], "( %s ` %s ) = %s" % (VV, K, KI("( G ` %s )" % K, WS("R"))))


def vv_d2(p, c):
    """( H -> VV e. D2 )"""
    c2 = Ctx(p, (c.t, "w e. _om"))
    c3 = Ctx(p, (c2.t, "( G ` w ) e. KEx"))
    srt = c3.get("( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3))
    v = c3.st("syl2anc", [c3.get("( G ` w ) e. KEx"), srt, p.st("kilw", [], "( ( ( G ` w ) e. KEx /\\ ( S e. %s /\\ R e. %s /\\ T e. %s ) ) -> %s e. LW )" % (D1, D2, D3, KI("( G ` w )", WS("R"))))],
              "%s e. LW" % KI("( G ` w )", WS("R")))
    w = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ -. ( G ` w ) e. KEx ) -> (/) e. LW )" % c2.H)
    ITw = "if ( ( G ` w ) e. KEx , %s , (/) )" % KI("( G ` w )", WS("R"))
    ic = p.st("ifclda", [v, w], "( %s -> %s e. LW )" % (c2.H, ITw))
    VW = "( w e. _om |-> %s )" % ITw
    f = p.st("fmptd", [ic, p.st("eqid", [], "%s = %s" % (VW, VW))], "( %s -> %s : _om --> LW )" % (c.H, VW))
    m = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (VW, D2, VW))], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (VW, D2, VW))
    m2 = c.st("mp2ani", [m, p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V")], "( %s e. %s <-> %s : _om --> LW )" % (VW, D2, VW))
    mm = c.st("mpbird", [f, m2], "%s e. %s" % (VW, D2))
    cb = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = k -> %s = if ( ( G ` k ) e. KEx , %s , (/) ) )" % (ITw, KI("( G ` k )", WS("R"))))], "%s = %s" % (VW, VV))], "%s = %s" % (VW, VV))
    return c.st("eqeltrrd", [cb, mm], "%s e. %s" % (VV, D2))


def kbdinst_inst(p, c, E, Elab, Y, Ylab, I, Ilab, M, Mlab, kpslab):
    """( c.H -> BD(INST(E, Y, I), M) = INST(BD(E, M), Y, ( I +o M )) ) with bound names a, b"""
    concl = lambda e, i: "%s = %s" % (BD(INST(e, Y, i), M), INST(BD(e, M), Y, "( %s +o %s )" % (i, M)))
    body = lambda e, i: "( %s -> %s )" % (KPS(e, M), concl(e, i))
    full = "( %s e. _om -> ( %s e. KEx -> A. a e. KEx A. b e. _om %s ) )" % (M, Y, body("a", "b"))
    k = p.st("kbdinst", [], full)
    allr = c.st("sylc", [Mlab, Ylab, k], "A. a e. KEx A. b e. _om %s" % body("a", "b"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (E, body("a", "b"), body(E, "b"))),
                          p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (I, body(E, "b"), body(E, I)))],
               "( ( %s e. KEx /\\ %s e. _om ) -> ( A. a e. KEx A. b e. _om %s -> %s ) )" % (E, I, body("a", "b"), body(E, I)))
    b = c.st("sylc", [c.st("jca", [Elab, Ilab], "( %s e. KEx /\\ %s e. _om )" % (E, I)), allr, r2s], body(E, I))
    return c.st("mpd", [kpslab, b], concl(E, I))


def claim_at(p, c, h, allab, m, mlab, z, zlab, ltlab):
    """from ( c.H -> ALL(h) ) get ( c.H -> P1(h, m) ) and ( c.H -> P2(h, m, z) )"""
    BODY = lambda mm, zz: "( ( %s +o %s ) e. N -> ( %s /\\ %s ) )" % (h, mm, P1(h, mm), P2(h, mm, zz))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (m, BODY("m", "z"), BODY(m, "z"))),
                          p.st("!cong", [], "( z = %s -> ( %s <-> %s ) )" % (z, BODY(m, "z"), BODY(m, z)))],
               "( ( %s e. _om /\\ %s e. %s ) -> ( %s -> %s ) )" % (m, z, D2, ALL(h), BODY(m, z)))
    b = c.st("sylc", [c.st("jca", [mlab, zlab], "( %s e. _om /\\ %s e. %s )" % (m, z, D2)), allab, r2s], BODY(m, z))
    cj = c.st("mpd", [ltlab, b], "( %s /\\ %s )" % (P1(h, m), P2(h, m, z)))
    return c.st("simpld", [cj], P1(h, m)), c.st("simprd", [cj], P2(h, m, z))


def lt_trans(p, c, X, Y, Xlab_inY, Ylab_inN, Ylab_om):
    """( X e. Y ) and ( Y e. N ) give ( X e. N ) for N e. _om"""
    sN = c.get("N e. _om")
    on = c.st("syl", [sN, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N")
    ss = c.st("syl2anc", [on, Ylab_inN, p.st("ordelss", [], "( ( Ord N /\\ %s e. N ) -> %s C_ N )" % (Y, Y))], "%s C_ N" % Y)
    return c.st("sseldd", [ss, Xlab_inY], "%s e. N" % X)


def gen_kity0():
    p = P("kity0", "The binder domains of a type after instantiating ` h ` binders by arguments, under a valuation of the context, are those of the type under the argument values.")
    f = [p.st("!cong", [], "( h = %s -> ( %s <-> %s ) )" % (v, PHC("h"), PHC(v))) for v in ("(/)", "i", "suc i", "J")]
    # ---------------- base
    c = Ctx(p, (H_t, "(/) C_ N"))
    sA, sG = c.get("A e. KEx"), c.get("G e. _V")
    ty0 = c.st("syl2anc", [c.st("elexd", [sA], "A e. _V"), sG, p.st("kty0p", [], "( ( A e. _V /\\ G e. _V ) -> %s = A )" % TY("(/)"))], "%s = A" % TY("(/)"))
    tyK = c.st("eqeltrd", [ty0, sA], "%s e. KEx" % TY("(/)"))
    vd = vv_d2(p, c)
    q0 = pv0(p, c, "Q", c.get("Q e. %s" % D2), VV, vd)

    def pm(c2):
        def pz(c3):
            c4 = Ctx(p, (c3.t, "( (/) +o m ) e. N"))
            ch4 = [c.H, c2.H, c3.H, c4.H]
            mo, zD = c4.get("m e. _om"), c4.get("z e. %s" % D2)
            n0 = c4.st("syl", [mo, p.st("nna0r", [], "( m e. _om -> ( (/) +o m ) = m )")], "( (/) +o m ) = m")
            mN = c4.st("eqeltrrd", [n0, c4.get("( (/) +o m ) e. N")], "m e. N")
            kpsA = c4.get(KPS("A", "N"))
            t5 = rsp_at(p, c4, "k", "m", "N", lambda k: "( 1st ` %s ) = 5o" % BD("A", k), kpsA, mN)
            ty0c = up(p, ty0, "%s = A" % TY("(/)"), ch4)
            p1 = c4.st("eqtrd", [c4.st("fveq2d", [c4.st("fveq1d", [c4.st("fveq2d", [ty0c], "( KBd ` %s ) = ( KBd ` A )" % TY("(/)"))], "%s = %s" % (BD(TY("(/)"), "m"), BD("A", "m")))],
                                               "( 1st ` %s ) = ( 1st ` %s )" % (BD(TY("(/)"), "m"), BD("A", "m"))), t5], P1("(/)", "m"))
            # P2
            sN = c4.get("N e. _om")
            sm = c4.st("mpd", [mN, c4.st("syl", [c4.st("syl", [sN, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), p.st("ordsucss", [], "( Ord N -> ( m e. N -> suc m C_ N ) )")], "( m e. N -> suc m C_ N )")], "suc m C_ N")
            kps1 = c4.st("syl", [sm, p.st("ssralv", [], "( suc m C_ N -> ( %s -> %s ) )" % (KPS("A", "N"), KPS("A", "suc m")))], "( %s -> %s )" % (KPS("A", "N"), KPS("A", "suc m")))
            kps1 = c4.st("mpd", [kpsA, kps1], KPS("A", "suc m"))
            cld = c4.st("syl3anc", [c4.get("A e. KEx"), c4.st("jca", [mo, kps1], "( m e. _om /\\ %s )" % KPS("A", "suc m")), c4.get(CL("A", "(/)")),
                                    p.st("kcldom", [], "( ( A e. KEx /\\ ( m e. _om /\\ %s ) /\\ %s ) -> %s )" % (KPS("A", "suc m"), CL("A", "(/)"), CL(DM("A", "m"), "m")))], CL(DM("A", "m"), "m"))
            bp = bd_pi(p, c4, "A", c4.get("A e. KEx"), "m", mo, kps1)
            dK = bp["aK"]
            rD = c4.get("R e. %s" % D2)
            QD = c4.get("Q e. %s" % D2)
            low = c4.st("syl2anc", [c4.st("3jca", [rD, QD, zD], "( R e. %s /\\ Q e. %s /\\ z e. %s )" % (D2, D2, D2)), mo,
                                    p.st("kpplow", [], "( ( ( R e. %s /\\ Q e. %s /\\ z e. %s ) /\\ m e. _om ) -> A. o e. m ( %s ` o ) = ( %s ` o ) )" % (D2, D2, D2, KPV("R", "z", "m"), KPV("Q", "z", "m")))],
                        "A. o e. m ( %s ` o ) = ( %s ` o )" % (KPV("R", "z", "m"), KPV("Q", "z", "m")))
            kc = c4.st("syl3anc", [c4.st("3jca", [dK, c4.get("S e. %s" % D1), c4.get("T e. %s" % D3)], "( %s e. KEx /\\ S e. %s /\\ T e. %s )" % (DM("A", "m"), D1, D3)),
                                   c4.st("3jca", [mo, pvcl(p, c4, "R", rD, "z", zD, "m", mo), pvcl(p, c4, "Q", QD, "z", zD, "m", mo)], "( m e. _om /\\ %s e. %s /\\ %s e. %s )" % (KPV("R", "z", "m"), D2, KPV("Q", "z", "m"), D2)),
                                   c4.st("jca", [cld, low], "( %s /\\ A. o e. m ( %s ` o ) = ( %s ` o ) )" % (CL(DM("A", "m"), "m"), KPV("R", "z", "m"), KPV("Q", "z", "m"))),
                                   p.st("kiclo", [], "( ( ( %s e. KEx /\\ S e. %s /\\ T e. %s ) /\\ ( m e. _om /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s /\\ A. o e. m ( %s ` o ) = ( %s ` o ) ) ) -> %s = %s )" % (
                                       DM("A", "m"), D1, D3, KPV("R", "z", "m"), D2, KPV("Q", "z", "m"), D2, CL(DM("A", "m"), "m"), KPV("R", "z", "m"), KPV("Q", "z", "m"),
                                       KI(DM("A", "m"), WS(KPV("R", "z", "m"))), KI(DM("A", "m"), WS(KPV("Q", "z", "m")))))],
                       "%s = %s" % (KI(DM("A", "m"), WS(KPV("R", "z", "m"))), KI(DM("A", "m"), WS(KPV("Q", "z", "m")))))
            # rewrite to P2 form
            g1 = c4.st("fveq1d", [c4.st("fveq2d", [c4.st("fveq2d", [c4.st("fveq2d", [c4.st("fveq1d", [c4.st("fveq2d", [ty0c], "( KBd ` %s ) = ( KBd ` A )" % TY("(/)"))], "%s = %s" % (BD(TY("(/)"), "m"), BD("A", "m")))],
                                                                                "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(TY("(/)"), "m"), BD("A", "m")))], "%s = %s" % (DM(TY("(/)"), "m"), DM("A", "m")))],
                                                    "( KI ` %s ) = ( KI ` %s )" % (DM(TY("(/)"), "m"), DM("A", "m")))], "%s = %s" % (KI(DM(TY("(/)"), "m"), WS(KPV("R", "z", "m"))), KI(DM("A", "m"), WS(KPV("R", "z", "m")))))
            t = c4.st("eqtrd", [g1, kc], "%s = %s" % (KI(DM(TY("(/)"), "m"), WS(KPV("R", "z", "m"))), KI(DM("A", "m"), WS(KPV("Q", "z", "m")))))
            t2, t2t = rw(p, c4, t, "%s = %s" % (KI(DM(TY("(/)"), "m"), WS(KPV("R", "z", "m"))), KI(DM("A", "m"), WS(KPV("Q", "z", "m")))),
                         c4.st("eqcomd", [up(p, q0, "%s = Q" % Q_("(/)"), ch4)], "Q = %s" % Q_("(/)")), "Q", Q_("(/)"))
            dmeq = c4.st("fveq2d", [c4.st("fveq2d", [c4.st("fveq2d", [c4.st("eqcomd", [n0], "m = ( (/) +o m )")], "( ( KBd ` A ) ` m ) = ( ( KBd ` A ) ` ( (/) +o m ) )")],
                                                     "( 2nd ` ( ( KBd ` A ) ` m ) ) = ( 2nd ` ( ( KBd ` A ) ` ( (/) +o m ) ) )")], "%s = %s" % (DM("A", "m"), DM("A", "( (/) +o m )")))
            t4 = c4.st("eqtrd", [t2, c4.st("fveq1d", [c4.st("fveq2d", [dmeq], "( KI ` %s ) = ( KI ` %s )" % (DM("A", "m"), DM("A", "( (/) +o m )")))],
                                                       "%s = %s" % (KI(DM("A", "m"), WS(KPV(Q_("(/)"), "z", "m"))), KI(DM("A", "( (/) +o m )"), WS(KPV(Q_("(/)"), "z", "m")))))], P2("(/)", "m", "z"))
            res = c4.st("jca", [p1, t4], "( %s /\\ %s )" % (P1("(/)", "m"), P2("(/)", "m", "z")))
            return p.st("ex", [res], "( %s -> ( ( (/) +o m ) e. N -> ( %s /\\ %s ) ) )" % (c3.H, P1("(/)", "m"), P2("(/)", "m", "z")))
        return ral_intro(p, c2, "z", "z", D2, lambda z: "( ( (/) +o m ) e. N -> ( %s /\\ %s ) )" % (P1("(/)", "m"), P2("(/)", "m", z)), pz)
    al0 = ral_intro(p, c, "m", "m", "_om", lambda m: "A. z e. %s ( ( (/) +o %s ) e. N -> ( %s /\\ %s ) )" % (D2, m, P1("(/)", m), P2("(/)", m, "z")), pm)
    b0 = c.st("jca", [tyK, al0], "( %s e. KEx /\\ %s )" % (TY("(/)"), ALL("(/)")))
    base = p.st("ex", [b0], PHC("(/)"))
    # ---------------- step
    C0_t = ((("i e. _om", PHC("i")), H_t), "suc i C_ N")
    c = Ctx(p, C0_t)
    sI, ssN, sN = c.get("i e. _om"), c.get("suc i C_ N"), c.get("N e. _om")
    sA, sG, rD, QD = c.get("A e. KEx"), c.get("G e. _V"), c.get("R e. %s" % D2), c.get("Q e. %s" % D2)
    iN = c.st("mpd", [ssN, c.st("a1i", [p.st("ax-mp", [vexl(p, "i"), p.st("sucssel", [], "( i e. _V -> ( suc i C_ N -> i e. N ) )")], "( suc i C_ N -> i e. N )")], "( suc i C_ N -> i e. N )")], "i e. N")
    oN = c.st("syl", [sN, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N")
    iss = c.st("syl2anc", [oN, iN, p.st("ordelss", [], "( ( Ord N /\\ i e. N ) -> i C_ N )")], "i C_ N")
    cl = c.st("mpd", [iss, c.st("mpd", [c.get(H), c.get(PHC("i"))], CLAIM("i"))], "( %s e. KEx /\\ %s )" % (TY("i"), ALL("i")))
    tK, al = c.st("simpld", [cl], "%s e. KEx" % TY("i")), c.st("simprd", [cl], ALL("i"))
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    n0 = c.st("syl", [sI, p.st("nna0", [], "( i e. _om -> ( i +o (/) ) = i )")], "( i +o (/) ) = i")
    lt0 = c.st("eqeltrd", [n0, iN], "( i +o (/) ) e. N")
    p10, _ = claim_at(p, c, "i", al, "(/)", z0, "R", rD, lt0)
    kb0 = c.st("syl", [tK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (TY("i"), BD(TY("i"), "(/)"), TY("i")))], "%s = %s" % (BD(TY("i"), "(/)"), TY("i")))
    t5 = c.st("eqtr3d", [c.st("fveq2d", [kb0], "( 1st ` %s ) = ( 1st ` %s )" % (BD(TY("i"), "(/)"), TY("i"))), p10], "( 1st ` %s ) = 5o" % TY("i"))
    Di, Bi = "( 1st ` ( 2nd ` %s ) )" % TY("i"), "( 2nd ` ( 2nd ` %s ) )" % TY("i")
    X5i = "<. 5o , <. %s , %s >. >." % (Di, Bi)
    k5 = p.st("kex5", [], "( %s e. KEx -> ( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (TY("i"), TY("i"), TY("i"), X5i, Di, Bi))
    cj = c.st("sylc", [tK, t5, k5], "( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (TY("i"), X5i, Di, Bi))
    eqT, BK = c.st("simpld", [cj], "%s = %s" % (TY("i"), X5i)), c.st("simprrd", [cj], "%s e. KEx" % Bi)
    gK = rsp_at(p, c, "k", "i", "N", lambda k: "( G ` %s ) e. KEx" % k, c.get("A. k e. N ( G ` k ) e. KEx"), iN)
    GI = "( G ` i )"
    tys = c.st("syl2anc", [c.st("jca", [c.st("elexd", [sA], "A e. _V"), sG], "( A e. _V /\\ G e. _V )"), sI,
                           p.st("ktysucp", [], "( ( ( A e. _V /\\ G e. _V ) /\\ i e. _om ) -> %s = %s )" % (TY("suc i"), INST(Bi, GI, "(/)")))], "%s = %s" % (TY("suc i"), INST(Bi, GI, "(/)")))
    ik = c.st("syl3anc", [BK, gK, z0, p.st("kinstex", [], "( ( %s e. KEx /\\ %s e. KEx /\\ (/) e. _om ) -> %s e. KEx )" % (Bi, GI, INST(Bi, GI, "(/)")))], "%s e. KEx" % INST(Bi, GI, "(/)"))
    tsK = c.st("eqeltrd", [tys, ik], "%s e. KEx" % TY("suc i"))
    vd = vv_d2(p, c)
    VI = "( %s ` i )" % VV
    vi = vvat(p, c, "i", sI, gK)
    srt = c.get("( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3))
    viL = c.st("eqeltrd", [vi, c.st("syl2anc", [gK, srt, p.st("kilw", [], "( ( %s e. KEx /\\ ( S e. %s /\\ R e. %s /\\ T e. %s ) ) -> %s e. LW )" % (GI, D1, D2, D3, KI(GI, WS("R"))))],
                                       "%s e. LW" % KI(GI, WS("R")))], "%s e. LW" % VI)
    qi = pvcl(p, c, "Q", QD, VV, vd, "i", sI)
    vDi, vBi = p.st("fvex", [], "%s e. _V" % Di), p.st("fvex", [], "%s e. _V" % Bi)

    def bdsuc(cc, J, Jlab, chain):
        """( cc.H -> BD(TY(i), suc J) = BD(Bi, J) )"""
        a = cc.st("fveq1d", [cc.st("fveq2d", [up(p, eqT, "%s = %s" % (TY("i"), X5i), chain)], "( KBd ` %s ) = ( KBd ` %s )" % (TY("i"), X5i))], "%s = %s" % (BD(TY("i"), "suc %s" % J), BD(X5i, "suc %s" % J)))
        b = cc.st("syl", [Jlab, p.st("kbdsuc", [vDi, vBi], "( %s e. _om -> %s = %s )" % (J, BD(X5i, "suc %s" % J), BD(Bi, J)))], "%s = %s" % (BD(X5i, "suc %s" % J), BD(Bi, J)))
        return cc.st("eqtrd", [a, b], "%s = %s" % (BD(TY("i"), "suc %s" % J), BD(Bi, J)))

    def pw(c2):
        def py(c3):
            c4 = Ctx(p, (c3.t, "( suc i +o w ) e. N"))
            ch4 = [c.H, c2.H, c3.H, c4.H]
            L = lambda lab, st: up(p, lab, st, ch4)
            wo, yD, ltw = c4.get("w e. _om"), c4.get("y e. %s" % D2), c4.get("( suc i +o w ) e. N")
            sw = c4.st("syl", [wo, p.st("peano2", [], "( w e. _om -> suc w e. _om )")], "suc w e. _om")
            sI4 = L(sI, "i e. _om")
            ad1 = c4.st("syl2anc", [sI4, wo, p.st("nnsucadd", [], "( ( i e. _om /\\ w e. _om ) -> ( suc i +o w ) = ( i +o suc w ) )")], "( suc i +o w ) = ( i +o suc w )")
            lt1 = c4.st("eqeltrrd", [ad1, ltw], "( i +o suc w ) e. N")
            YP = "( y KCons %s )" % VI
            ypD = c4.st("syl2anc", [yD, L(viL, "%s e. LW" % VI), p.st("kconscl", [], "( ( y e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, VI, YP, D2))], "%s e. %s" % (YP, D2))
            al4 = L(al, ALL("i"))
            p1s, p2s = claim_at(p, c4, "i", al4, "suc w", sw, YP, ypD, lt1)
            # KPS ( Bi , w )
            def pj(c5):
                ch5 = ch4 + [c5.H]
                jw = c5.get("j e. w")
                jo = c5.st("syl2anc", [jw, up(p, wo, "w e. _om", [c4.H, c5.H]), p.st("elnn", [], "( ( j e. w /\\ w e. _om ) -> j e. _om )")], "j e. _om")
                sj = c5.st("syl", [jo, p.st("peano2", [], "( j e. _om -> suc j e. _om )")], "suc j e. _om")
                ssi = c5.st("syl", [up(p, sI, "i e. _om", ch5), p.st("peano2", [], "( i e. _om -> suc i e. _om )")], "suc i e. _om")
                o1 = c5.st("mpbid", [jw, c5.st("syl3anc", [jo, up(p, wo, "w e. _om", [c4.H, c5.H]), ssi, p.st("nnaord", [], "( ( j e. _om /\\ w e. _om /\\ suc i e. _om ) -> ( j e. w <-> ( suc i +o j ) e. ( suc i +o w ) ) )")],
                                                 "( j e. w <-> ( suc i +o j ) e. ( suc i +o w ) )")], "( suc i +o j ) e. ( suc i +o w )")
                o2 = lt_trans(p, c5, "( suc i +o j )", "( suc i +o w )", o1, up(p, ltw, "( suc i +o w ) e. N", [c4.H, c5.H]), None)
                a2 = c5.st("syl2anc", [up(p, sI, "i e. _om", ch5), jo, p.st("nnsucadd", [], "( ( i e. _om /\\ j e. _om ) -> ( suc i +o j ) = ( i +o suc j ) )")], "( suc i +o j ) = ( i +o suc j )")
                o3 = c5.st("eqeltrrd", [a2, o2], "( i +o suc j ) e. N")
                p1j, _ = claim_at(p, c5, "i", up(p, al, ALL("i"), ch5), "suc j", sj, "R", up(p, rD, "R e. %s" % D2, ch5), o3)
                return c5.st("eqtr3d", [c5.st("fveq2d", [bdsuc(c5, "j", jo, ch5)], "( 1st ` %s ) = ( 1st ` %s )" % (BD(TY("i"), "suc j"), BD(Bi, "j"))), p1j], "( 1st ` %s ) = 5o" % BD(Bi, "j"))
            kpsB = ral_intro(p, c4, "k", "j", "w", lambda k: "( 1st ` %s ) = 5o" % BD(Bi, k), pj)
            bi = kbdinst_inst(p, c4, Bi, L(BK, "%s e. KEx" % Bi), GI, L(gK, "%s e. KEx" % GI), "(/)", L(z0, "(/) e. _om"), "w", wo, kpsB)
            n0w = c4.st("syl", [wo, p.st("nna0r", [], "( w e. _om -> ( (/) +o w ) = w )")], "( (/) +o w ) = w")
            bsw = bdsuc(c4, "w", wo, ch4)
            EW = BD(TY("i"), "suc w")
            bi2, bi2t = eq_sub(p, c4, n0w, "( (/) +o w )", "w", INST(BD(Bi, "w"), GI, "( (/) +o w )"))
            bi3 = c4.st("eqtrd", [bi, bi2], "%s = %s" % (BD(INST(Bi, GI, "(/)"), "w"), bi2t))
            bi4, bi4t = eq_sub(p, c4, c4.st("eqcomd", [bsw], "%s = %s" % (BD(Bi, "w"), EW)), BD(Bi, "w"), EW, bi2t)
            bi5 = c4.st("eqtrd", [bi3, bi4], "%s = %s" % (BD(INST(Bi, GI, "(/)"), "w"), bi4t))
            ty1 = c4.st("fveq1d", [c4.st("fveq2d", [L(tys, "%s = %s" % (TY("suc i"), INST(Bi, GI, "(/)")))], "( KBd ` %s ) = ( KBd ` %s )" % (TY("suc i"), INST(Bi, GI, "(/)")))],
                        "%s = %s" % (BD(TY("suc i"), "w"), BD(INST(Bi, GI, "(/)"), "w")))
            bdts = c4.st("eqtrd", [ty1, bi5], "%s = %s" % (BD(TY("suc i"), "w"), INST(EW, GI, "w")))
            # EW in KEx and Pi
            bex = c4.st("syl3anc", [L(BK, "%s e. KEx" % Bi), wo, kpsB, p.st("kbdex", [], "( ( %s e. KEx /\\ w e. _om /\\ %s ) -> %s e. KEx )" % (Bi, KPS(Bi, "w"), BD(Bi, "w")))], "%s e. KEx" % BD(Bi, "w"))
            ewK = c4.st("eqeltrd", [bsw, bex], "%s e. KEx" % EW)
            Dp, Bp = "( 1st ` ( 2nd ` %s ) )" % EW, "( 2nd ` ( 2nd ` %s ) )" % EW
            X5w = "<. 5o , <. %s , %s >. >." % (Dp, Bp)
            k5w = p.st("kex5", [], "( %s e. KEx -> ( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (EW, EW, EW, X5w, Dp, Bp))
            cjw = c4.st("sylc", [ewK, p1s, k5w], "( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (EW, X5w, Dp, Bp))
            eqW, DpK = c4.st("simpld", [cjw], "%s = %s" % (EW, X5w)), c4.st("simprld", [cjw], "%s e. KEx" % Dp)
            gL = c4.st("syl", [L(gK, "%s e. KEx" % GI), p.st("sseli", [p.st("kexss", [], "KEx C_ LW")], "( %s e. KEx -> %s e. LW )" % (GI, GI))], "%s e. LW" % GI)
            iw1 = c4.st("fveq1d", [c4.st("fveq2d", [eqW], "( KInst ` %s ) = ( KInst ` %s )" % (EW, X5w))], "%s = %s" % (INST(EW, GI, "w"), INST(X5w, GI, "w")))
            ID, IB = INST(Dp, GI, "w"), INST(Bp, GI, "suc w")
            PX = "<. 5o , <. %s , %s >. >." % (ID, IB)
            iw2 = c4.st("syl2anc", [gL, wo, p.st("kinstfp", [p.st("fvex", [], "%s e. _V" % Dp), p.st("fvex", [], "%s e. _V" % Bp)], "( ( %s e. LW /\\ w e. _om ) -> %s = %s )" % (GI, INST(X5w, GI, "w"), PX))],
                        "%s = %s" % (INST(X5w, GI, "w"), PX))
            bdP = c4.st("eqtrd", [c4.st("eqtrd", [bdts, iw1], "%s = %s" % (BD(TY("suc i"), "w"), INST(X5w, GI, "w"))), iw2], "%s = %s" % (BD(TY("suc i"), "w"), PX))
            fv5 = p.st("elexi", [p.st("5onn", [], "5o e. _om")], "5o e. _V")
            fx = p.st("opex", [], "<. %s , %s >. e. _V" % (ID, IB))
            o1 = c4.st("a1i", [p.st("op1st", [fv5, fx], "( 1st ` %s ) = 5o" % PX)], "( 1st ` %s ) = 5o" % PX)
            p1n = c4.st("eqtrd", [c4.st("fveq2d", [bdP], "( 1st ` %s ) = ( 1st ` %s )" % (BD(TY("suc i"), "w"), PX)), o1], P1("suc i", "w"))
            o2 = p.st("op2nd", [fv5, fx], "( 2nd ` %s ) = <. %s , %s >." % (PX, ID, IB))
            o3 = p.st("op1st", [p.st("fvex", [], "%s e. _V" % ID), p.st("fvex", [], "%s e. _V" % IB)], "( 1st ` <. %s , %s >. ) = %s" % (ID, IB, ID))
            dmP = c4.st("a1i", [p.st("eqtri", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , %s >. )" % (PX, ID, IB)), o3], "( 1st ` ( 2nd ` %s ) ) = %s" % (PX, ID))],
                        "( 1st ` ( 2nd ` %s ) ) = %s" % (PX, ID))
            dmT = c4.st("eqtrd", [c4.st("fveq2d", [c4.st("fveq2d", [bdP], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(TY("suc i"), "w"), PX))], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(TY("suc i"), "w"), PX)), dmP],
                         "%s = %s" % (DM(TY("suc i"), "w"), ID))
            # value of the instantiated domain
            RP = KPV("R", "y", "w")
            rpD = pvcl(p, c4, "R", L(rD, "R e. %s" % D2), "y", yD, "w", wo)
            SHz = "( z e. _om |-> ( %s ` ( w +o z ) ) )" % RP
            kd = c4.st("syl2anc", [c4.st("3jca", [DpK, L(gK, "%s e. KEx" % GI), wo], "( %s e. KEx /\\ %s e. KEx /\\ w e. _om )" % (Dp, GI)),
                                   c4.st("3jca", [c4.get("S e. %s" % D1), rpD, c4.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, RP, D2, D3)),
                                   p.st("kiinsd", [], "( ( ( %s e. KEx /\\ %s e. KEx /\\ w e. _om ) /\\ ( S e. %s /\\ %s e. %s /\\ T e. %s ) ) -> %s = %s )" % (
                                       Dp, GI, D1, RP, D2, D3, KI(ID, WS(RP)), KI(Dp, WS(INS(RP, "w", KI(GI, WS(SHz)))))))],
                       "%s = %s" % (KI(ID, WS(RP)), KI(Dp, WS(INS(RP, "w", KI(GI, WS(SHz)))))))
            dr = c4.st("syl3anc", [L(rD, "R e. %s" % D2), yD, wo, p.st("kppdrop", [], "( ( R e. %s /\\ y e. %s /\\ w e. _om ) -> %s = R )" % (D2, D2, SHz))], "%s = R" % SHz)
            k2, k2t = eq_sub(p, c4, dr, SHz, "R", KI(Dp, WS(INS(RP, "w", KI(GI, WS(SHz))))))
            k3, k3t = eq_sub(p, c4, c4.st("eqcomd", [L(vi, "%s = %s" % (VI, KI(GI, WS("R"))))], "%s = %s" % (KI(GI, WS("R")), VI)), KI(GI, WS("R")), VI, k2t)
            ins = c4.st("syl2anc", [c4.st("jca", [L(rD, "R e. %s" % D2), yD], "( R e. %s /\\ y e. %s )" % (D2, D2)), c4.st("jca", [wo, L(viL, "%s e. LW" % VI)], "( w e. _om /\\ %s e. LW )" % VI),
                                    p.st("kinspp", [], "( ( ( R e. %s /\\ y e. %s ) /\\ ( w e. _om /\\ %s e. LW ) ) -> %s = %s )" % (D2, D2, VI, INS(RP, "w", VI), KPV("( R KCons %s )" % VI, "y", "w")))],
                        "%s = %s" % (INS(RP, "w", VI), KPV("( R KCons %s )" % VI, "y", "w")))
            k4, k4t = eq_sub(p, c4, ins, INS(RP, "w", VI), KPV("( R KCons %s )" % VI, "y", "w"), k3t)
            # KPV ( R KCons VI , y , w ) = KPV ( R , YP , suc w )
            def shift_eq(B, Bl):
                e, R1, T1 = pvsuc(p, c4, B, Bl, YP, ypD, "w", wo)
                c0 = c4.st("syl2anc", [c4.st("elexd", [yD], "y e. _V"), c4.st("elexd", [L(viL, "%s e. LW" % VI)], "%s e. _V" % VI),
                                       p.st("kconsv0", [], "( ( y e. _V /\\ %s e. _V ) -> ( %s ` (/) ) = %s )" % (VI, YP, VI))], "( %s ` (/) ) = %s" % (YP, VI))
                sh = c4.st("syl2anc", [yD, L(viL, "%s e. LW" % VI), p.st("kushcons", [], "( ( y e. %s /\\ %s e. LW ) -> ( v e. _om |-> ( %s ` suc v ) ) = y )" % (D2, VI, YP))],
                           "( v e. _om |-> ( %s ` suc v ) ) = y" % YP)
                e2, e2t = eq_sub(p, c4, c0, "( %s ` (/) )" % YP, VI, KPV(R1, T1, "w"))
                e3, e3t = eq_sub(p, c4, sh, T1, "y", e2t)
                return c4.st("eqtrd", [c4.st("eqtrd", [e, e2], "%s = %s" % (KPV(B, YP, "suc w"), e2t)), e3], "%s = %s" % (KPV(B, YP, "suc w"), e3t))
            sr = shift_eq("R", L(rD, "R e. %s" % D2))
            k5_, k5t = eq_sub(p, c4, c4.st("eqcomd", [sr], "%s = %s" % (KPV("( R KCons %s )" % VI, "y", "w"), KPV("R", YP, "suc w"))), KPV("( R KCons %s )" % VI, "y", "w"), KPV("R", YP, "suc w"), k4t)
            vchain = c4.st("eqtrd", [c4.st("eqtrd", [c4.st("eqtrd", [c4.st("eqtrd", [kd, k2], "%s = %s" % (KI(ID, WS(RP)), k2t)), k3], "%s = %s" % (KI(ID, WS(RP)), k3t)), k4], "%s = %s" % (KI(ID, WS(RP)), k4t)), k5_],
                                 "%s = %s" % (KI(ID, WS(RP)), k5t))
            assert k5t == KI(Dp, WS(KPV("R", YP, "suc w"))), k5t
            # left side of P2 ( suc i , w , y )
            lhs1 = c4.st("fveq1d", [c4.st("fveq2d", [dmT], "( KI ` %s ) = ( KI ` %s )" % (DM(TY("suc i"), "w"), ID))], "%s = %s" % (KI(DM(TY("suc i"), "w"), WS(RP)), KI(ID, WS(RP))))
            lhs2 = c4.st("eqtrd", [lhs1, vchain], "%s = %s" % (KI(DM(TY("suc i"), "w"), WS(RP)), k5t))
            assert Dp == DM(TY("i"), "suc w")
            lhs3 = c4.st("eqtrd", [lhs2, p2s], "%s = %s" % (KI(DM(TY("suc i"), "w"), WS(RP)), KI(DM("A", "( i +o suc w )"), WS(KPV(Q_("i"), YP, "suc w")))))
            sq = shift_eq(Q_("i"), up(p, qi, "%s e. %s" % (Q_("i"), D2), ch4))
            q2, q2t = eq_sub(p, c4, sq, KPV(Q_("i"), YP, "suc w"), KPV("( %s KCons %s )" % (Q_("i"), VI), "y", "w"), KI(DM("A", "( i +o suc w )"), WS(KPV(Q_("i"), YP, "suc w"))))
            snc = c4.st("syl3anc", [L(QD, "Q e. %s" % D2), L(vd, "%s e. %s" % (VV, D2)), sI4, p.st("kppsnoc", [], "( ( Q e. %s /\\ %s e. %s /\\ i e. _om ) -> %s = ( %s KCons %s ) )" % (D2, VV, D2, Q_("suc i"), Q_("i"), VI))],
                        "%s = ( %s KCons %s )" % (Q_("suc i"), Q_("i"), VI))
            q3, q3t = eq_sub(p, c4, c4.st("eqcomd", [snc], "( %s KCons %s ) = %s" % (Q_("i"), VI, Q_("suc i"))), "( %s KCons %s )" % (Q_("i"), VI), Q_("suc i"), q2t)
            q4, q4t = eq_sub(p, c4, c4.st("eqcomd", [ad1], "( i +o suc w ) = ( suc i +o w )"), "( i +o suc w )", "( suc i +o w )", q3t)
            p2n = c4.st("eqtrd", [c4.st("eqtrd", [c4.st("eqtrd", [lhs3, q2], "%s = %s" % (KI(DM(TY("suc i"), "w"), WS(RP)), q2t)), q3], "%s = %s" % (KI(DM(TY("suc i"), "w"), WS(RP)), q3t)), q4],
                          "%s = %s" % (KI(DM(TY("suc i"), "w"), WS(RP)), q4t))
            assert "%s = %s" % (KI(DM(TY("suc i"), "w"), WS(RP)), q4t) == P2("suc i", "w", "y"), q4t
            res = c4.st("jca", [p1n, p2n], "( %s /\\ %s )" % (P1("suc i", "w"), P2("suc i", "w", "y")))
            return p.st("ex", [res], "( %s -> ( ( suc i +o w ) e. N -> ( %s /\\ %s ) ) )" % (c3.H, P1("suc i", "w"), P2("suc i", "w", "y")))
        return ral_intro(p, c2, "z", "y", D2, lambda z: "( ( suc i +o w ) e. N -> ( %s /\\ %s ) )" % (P1("suc i", "w"), P2("suc i", "w", z)), py)
    alw = ral_intro(p, c, "m", "w", "_om", lambda m: "A. z e. %s ( ( suc i +o %s ) e. N -> ( %s /\\ %s ) )" % (D2, m, P1("suc i", m), P2("suc i", m, "z")), pw)
    cs = c.st("jca", [tsK, alw], "( %s e. KEx /\\ %s )" % (TY("suc i"), ALL("suc i")))
    s1 = p.st("ex", [cs], "( %s -> %s )" % (tstr(C0_t[0]), CLAIM("suc i")))
    s2 = p.st("ex", [s1], "( ( i e. _om /\\ %s ) -> %s )" % (PHC("i"), PHC("suc i")))
    s3 = p.st("ex", [s2], "( i e. _om -> ( %s -> %s ) )" % (PHC("i"), PHC("suc i")))
    p.st("finds", f + [base, s3], "( J e. _om -> %s )" % PHC("J"))
    p.done()


TYP = "A. k e. N %s e. %s" % (KI("( G ` k )", WS("R")), KI("( 1st ` ( 2nd ` %s ) )" % TY("k"), WS("R")))


def gen_kity():
    p = P("kity", "Arguments whose values lie in the domains of the type of the head, instantiated by the earlier arguments, give a valuation reached through the binders of that type.")
    c = Ctx(p, (H_t, TYP))
    sA, sG, rD, QD, sN = c.get("A e. KEx"), c.get("G e. _V"), c.get("R e. %s" % D2), c.get("Q e. %s" % D2), c.get("N e. _om")
    vd = vv_d2(p, c)
    oN = c.st("syl", [sN, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N")
    srt = c.get("( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3))
    DOK = lambda j: "( %s ` %s ) e. %s" % (VV, j, KI(DM("A", j), WS(Q_(j))))

    def pj(c2):
        ch2 = [c.H, c2.H]
        jN = c2.get("j e. N")
        jo = c2.st("syl2anc", [jN, up(p, sN, "N e. _om", ch2), p.st("elnn", [], "( ( j e. N /\\ N e. _om ) -> j e. _om )")], "j e. _om")
        jss = c2.st("syl2anc", [up(p, oN, "Ord N", ch2), jN, p.st("ordelss", [], "( ( Ord N /\\ j e. N ) -> j C_ N )")], "j C_ N")
        cl = c2.st("mpd", [jss, c2.st("mpd", [c2.get(H), c2.st("syl", [jo, p.st("kity0", [], "( j e. _om -> %s )" % PHC("j"))], PHC("j"))], CLAIM("j"))], "( %s e. KEx /\\ %s )" % (TY("j"), ALL("j")))
        tK, al = c2.st("simpld", [cl], "%s e. KEx" % TY("j")), c2.st("simprd", [cl], ALL("j"))
        z0 = c2.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
        n0 = c2.st("syl", [jo, p.st("nna0", [], "( j e. _om -> ( j +o (/) ) = j )")], "( j +o (/) ) = j")
        lt0 = c2.st("eqeltrd", [n0, jN], "( j +o (/) ) e. N")
        rD2 = up(p, rD, "R e. %s" % D2, ch2)
        _, p2 = claim_at(p, c2, "j", al, "(/)", z0, "R", rD2, lt0)
        kb0 = c2.st("syl", [tK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (TY("j"), BD(TY("j"), "(/)"), TY("j")))], "%s = %s" % (BD(TY("j"), "(/)"), TY("j")))
        a1, a1t = eq_sub(p, c2, kb0, BD(TY("j"), "(/)"), TY("j"), KI(DM(TY("j"), "(/)"), WS(KPV("R", "R", "(/)"))))
        r0 = pv0(p, c2, "R", rD2, "R", rD2)
        a2, a2t = eq_sub(p, c2, r0, KPV("R", "R", "(/)"), "R", a1t)
        qj = pvcl(p, c2, "Q", up(p, QD, "Q e. %s" % D2, ch2), VV, up(p, vd, "%s e. %s" % (VV, D2), ch2), "j", jo)
        q0 = pv0(p, c2, Q_("j"), qj, "R", rD2)
        RS = KI(DM("A", "( j +o (/) )"), WS(KPV(Q_("j"), "R", "(/)")))
        a3, a3t = eq_sub(p, c2, q0, KPV(Q_("j"), "R", "(/)"), Q_("j"), RS)
        a4, a4t = eq_sub(p, c2, n0, "( j +o (/) )", "j", a3t)
        e = c2.st("eqtr3d", [c2.st("eqtrd", [a1, a2], "%s = %s" % (KI(DM(TY("j"), "(/)"), WS(KPV("R", "R", "(/)"))), a2t)), c2.st("eqtrd", [p2, c2.st("eqtrd", [a3, a4], "%s = %s" % (RS, a4t))],
                                                                                                                                      "%s = %s" % (KI(DM(TY("j"), "(/)"), WS(KPV("R", "R", "(/)"))), a4t))],
                     "%s = %s" % (a2t, a4t))
        ty = rsp_at(p, c2, "k", "j", "N", lambda k: "%s e. %s" % (KI("( G ` %s )" % k, WS("R")), KI("( 1st ` ( 2nd ` %s ) )" % TY(k), WS("R"))), c2.get(TYP), jN)
        gK = rsp_at(p, c2, "k", "j", "N", lambda k: "( G ` %s ) e. KEx" % k, c2.get("A. k e. N ( G ` k ) e. KEx"), jN)
        vj = vvat(p, c2, "j", jo, gK)
        t1 = c2.st("eqeltrd", [vj, ty], "( %s ` j ) e. %s" % (VV, KI("( 1st ` ( 2nd ` %s ) )" % TY("j"), WS("R"))))
        return c2.st("eleqtrd", [t1, e], DOK("j"))
    dok = ral_intro(p, c, "j", "j", "N", DOK, pj)
    # induction on the number of values
    PH = lambda h: "( %s -> ( %s C_ N -> %s e. %s ) )" % (c.H, h, Q_(h), XT("A", h, "Q"))
    f = [p.st("!cong", [], "( h = %s -> ( %s <-> %s ) )" % (v, PH("h"), PH(v))) for v in ("(/)", "i", "suc i", "N")]
    cb = Ctx(p, (c.t, "(/) C_ N"))
    chb = [c.H, cb.H]
    xc = xt0(p, cb, "A", cb.get("A e. KEx"), "Q", cb.get("Q e. %s" % D2))
    q0 = pv0(p, cb, "Q", cb.get("Q e. %s" % D2), VV, up(p, vd, "%s e. %s" % (VV, D2), chb))
    qs = cb.st("syl", [cb.st("elexd", [cb.get("Q e. %s" % D2)], "Q e. _V"), p.st("snidg", [], "( Q e. _V -> Q e. { Q } )")], "Q e. { Q }")
    b1 = cb.st("eqeltrd", [q0, cb.st("eleqtrrd", [qs, xc], "Q e. %s" % XT("A", "(/)", "Q"))], "%s e. %s" % (Q_("(/)"), XT("A", "(/)", "Q")))
    base = p.st("ex", [b1], PH("(/)"))
    C0_t = ((("i e. _om", PH("i")), c.t), "suc i C_ N")
    cs = Ctx(p, C0_t)
    sI, ssN = cs.get("i e. _om"), cs.get("suc i C_ N")
    iN = cs.st("mpd", [ssN, cs.st("a1i", [p.st("ax-mp", [vexl(p, "i"), p.st("sucssel", [], "( i e. _V -> ( suc i C_ N -> i e. N ) )")], "( suc i C_ N -> i e. N )")], "( suc i C_ N -> i e. N )")], "i e. N")
    oNs = cs.st("syl", [cs.get("N e. _om"), p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N")
    iss = cs.st("syl2anc", [oNs, iN, p.st("ordelss", [], "( ( Ord N /\\ i e. N ) -> i C_ N )")], "i C_ N")
    ih = cs.st("mpd", [iss, cs.st("mpd", [cs.get(c.H), cs.get(PH("i"))], "( i C_ N -> %s e. %s )" % (Q_("i"), XT("A", "i", "Q")))], "%s e. %s" % (Q_("i"), XT("A", "i", "Q")))
    kp = cs.st("mpd", [cs.get(KPS("A", "N")), cs.st("syl", [ssN, p.st("ssralv", [], "( suc i C_ N -> ( %s -> %s ) )" % (KPS("A", "N"), KPS("A", "suc i")))], "( %s -> %s )" % (KPS("A", "N"), KPS("A", "suc i")))], KPS("A", "suc i"))
    sn = snoc_inst(p, cs, "A", cs.get("A e. KEx"), "i", sI, "Q", cs.get("Q e. %s" % D2), kp)
    dk = rsp_at(p, cs, "j", "i", "N", DOK, up_c(p, cs, c, dok, "A. j e. N %s" % DOK("j")), iN)
    vdc = up_c(p, cs, c, vd, "%s e. %s" % (VV, D2))
    fv = cs.st("syl", [vdc, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (VV, D2, VV))], "%s : _om --> LW" % VV)
    vL = cs.st("ffvelcdmd", [fv, sI], "( %s ` i ) e. LW" % VV)
    DMg = lambda g: "( %s i^i LW )" % KI(DM("A", "i"), WS(g))
    vin = cs.st("elind", [dk, vL], "( %s ` i ) e. %s" % (VV, DMg(Q_("i"))))
    X = "( %s KCons ( %s ` i ) )" % (Q_("i"), VV)
    e1 = cs.st("a1i", [p.st("snid", [p.st("ovex", [], "%s e. _V" % X)], "%s e. { %s }" % (X, X))], "%s e. { %s }" % (X, X))
    r1 = p.st("rspcev", [p.st("!cong", [], "( y = ( %s ` i ) -> ( %s e. { ( %s KCons y ) } <-> %s e. { %s } ) )" % (VV, X, Q_("i"), X, X))],
              "( ( ( %s ` i ) e. %s /\\ %s e. { %s } ) -> E. y e. %s %s e. { ( %s KCons y ) } )" % (VV, DMg(Q_("i")), X, X, DMg(Q_("i")), X, Q_("i")))
    e2 = cs.st("syl2anc", [vin, e1, r1], "E. y e. %s %s e. { ( %s KCons y ) }" % (DMg(Q_("i")), X, Q_("i")))
    IUy = lambda g: "U_ y e. %s { ( %s KCons y ) }" % (DMg(g), g)
    e3 = cs.st("sylibr", [e2, p.st("eliun", [], "( %s e. %s <-> E. y e. %s %s e. { ( %s KCons y ) } )" % (X, IUy(Q_("i")), DMg(Q_("i")), X, Q_("i")))], "%s e. %s" % (X, IUy(Q_("i"))))
    r2 = p.st("rspcev", [p.st("!cong", [], "( g = %s -> ( %s e. %s <-> %s e. %s ) )" % (Q_("i"), X, IUy("g"), X, IUy(Q_("i"))))],
              "( ( %s e. %s /\\ %s e. %s ) -> E. g e. %s %s e. %s )" % (Q_("i"), XT("A", "i", "Q"), X, IUy(Q_("i")), XT("A", "i", "Q"), X, IUy("g")))
    e4 = cs.st("syl2anc", [ih, e3, r2], "E. g e. %s %s e. %s" % (XT("A", "i", "Q"), X, IUy("g")))
    e5 = cs.st("sylibr", [e4, p.st("eliun", [], "( %s e. %s <-> E. g e. %s %s e. %s )" % (X, SNOC("A", "i", "Q"), XT("A", "i", "Q"), X, IUy("g")))], "%s e. %s" % (X, SNOC("A", "i", "Q")))
    snc = cs.st("syl3anc", [cs.get("Q e. %s" % D2), vdc, sI, p.st("kppsnoc", [], "( ( Q e. %s /\\ %s e. %s /\\ i e. _om ) -> %s = %s )" % (D2, VV, D2, Q_("suc i"), X))], "%s = %s" % (Q_("suc i"), X))
    e6 = cs.st("eqeltrd", [snc, e5], "%s e. %s" % (Q_("suc i"), SNOC("A", "i", "Q")))
    e7 = cs.st("eleqtrrd", [e6, sn], "%s e. %s" % (Q_("suc i"), XT("A", "suc i", "Q")))
    s1 = p.st("ex", [e7], "( %s -> ( suc i C_ N -> %s e. %s ) )" % (tstr(C0_t[0]), Q_("suc i"), XT("A", "suc i", "Q")))
    s2 = p.st("ex", [s1], "( ( i e. _om /\\ %s ) -> %s )" % (PH("i"), PH("suc i")))
    s3 = p.st("ex", [s2], "( i e. _om -> ( %s -> %s ) )" % (PH("i"), PH("suc i")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PH("N"))
    ph = c.st("syl", [sN, fin], PH("N"))
    ide = p.st("id", [], "( %s -> %s )" % (c.H, c.H))
    ph3 = c.st("mpd", [ide, ph], "( N C_ N -> %s e. %s )" % (Q_("N"), XT("A", "N", "Q")))
    c.st("mpd", [c.st("a1i", [p.st("ssid", [], "N C_ N")], "N C_ N"), ph3], "%s e. %s" % (Q_("N"), XT("A", "N", "Q")))
    p.done()


def up_c(p, cs, c, lab, st):
    """lift ( c.H -> st ) into a context cs that has c.H as a conjunct"""
    return cs.st("syl", [cs.get(c.H), lab], st)


if __name__ == "__main__":
    gen_kity0()
    gen_kity()
    open("k14e.msrc", "w").write("\n".join(kh.L) + "\n")
