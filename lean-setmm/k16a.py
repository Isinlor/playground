#!/usr/bin/env python3
"""Step 4a (k16, the recursor's value, first part): syntax facts about the
recursor type.  Taking bodies commutes with lifting ( kbdlift ), level
instantiation ( kbdinsl ) and replacing a body ( kbdrc ); the binder types
of the results ( kdmlift , kdminsl , kdmrc ); closure of ` KEx ` under
` KRc ` ( krcex ) and ` KBa ` ( kbaex ); iterated application in two runs
( kawcmp ).  Writes k16a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up, cases, tag_of, SUFT
from k13c import XT, CU, AW, TInd, Pi, ral_intro, rsp_at
from k14b import bd_pi

BD = lambda e, k: "( ( KBd ` %s ) ` %s )" % (e, k)
DM = lambda e, k: "( 1st ` ( 2nd ` %s ) )" % BD(e, k)
LIFT = lambda e, n, c: "( ( KLift ` %s ) ` <. %s , %s >. )" % (e, n, c)
INSL = lambda e, u: "( ( KInsL ` %s ) ` %s )" % (e, u)
RC = lambda e, n, x: "( ( KRc ` %s ) ` <. %s , %s >. )" % (e, n, x)
UL = "( ( KLv ` _om ) ^m _om )"


def dummy_close(p, fin, concl_e, N="N"):
    """from ( N e. _om -> ( CTX -> A. e e. KEx A. i e. _om B(e, i) ) ) nothing: callers instantiate"""
    return fin


# ------------------------------------------------------------------ kbdlift
def gen_kbdlift():
    p = P("kbdlift", "Lifting commutes with taking the body after ` N ` binder types.")
    ctx_t = "L e. _om"
    concl = lambda e, i, N: "%s = %s" % (BD(LIFT(e, "L", i), N), LIFT(BD(e, N), "L", "( %s +o %s )" % (i, N)))
    ti = TInd(p, ctx_t, lambda e, i, N: KPS(e, N), concl, vs=("e", "i"), ivs=("s", "t"), doms=("KEx", "_om"))
    c = ti.base_ctx()
    sE, si, sL = c.get("e e. KEx"), c.get("i e. _om"), c.get("L e. _om")
    ie = c.st("syl3anc", [sE, sL, si, p.st("kliftex", [], "( ( e e. KEx /\\ L e. _om /\\ i e. _om ) -> %s e. KEx )" % LIFT("e", "L", "i"))], "%s e. KEx" % LIFT("e", "L", "i"))
    l = c.st("syl", [ie, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (LIFT("e", "L", "i"), BD(LIFT("e", "L", "i"), "(/)"), LIFT("e", "L", "i")))], "%s = %s" % (BD(LIFT("e", "L", "i"), "(/)"), LIFT("e", "L", "i")))
    kb0 = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> %s = e )" % BD("e", "(/)"))], "%s = e" % BD("e", "(/)"))
    n0 = c.st("syl", [si, p.st("nna0", [], "( i e. _om -> ( i +o (/) ) = i )")], "( i +o (/) ) = i")
    r1 = c.st("fveq1d", [c.st("fveq2d", [kb0], "( KLift ` %s ) = ( KLift ` e )" % BD("e", "(/)"))], "%s = %s" % (LIFT(BD("e", "(/)"), "L", "( i +o (/) )"), LIFT("e", "L", "( i +o (/) )")))
    r2, r2t = eq_sub(p, c, n0, "( i +o (/) )", "i", LIFT("e", "L", "( i +o (/) )"))
    b2 = ti.base_close(c.st("eqtr4d", [l, c.st("eqtrd", [r1, r2], "%s = %s" % (LIFT(BD("e", "(/)"), "L", "( i +o (/) )"), r2t))], concl("e", "i", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    si, sL = c.get("i e. _om"), c.get("L e. _om")
    e0, iX = pi.eqX(LIFT("e", "L", "i"), "KLift")
    IA, IB = LIFT(pi.A1, "L", "i"), LIFT(pi.B1, "L", "suc i")
    PIX = "<. 5o , <. %s , %s >. >." % (IA, IB)
    kf = c.st("syl2anc", [sL, si, p.st("kliftfp", [pi.vA, pi.vB], "( ( L e. _om /\\ i e. _om ) -> %s = %s )" % (iX, PIX))], "%s = %s" % (iX, PIX))
    ki = c.st("eqtrd", [e0, kf], "%s = %s" % (LIFT("e", "L", "i"), PIX))
    l1 = c.st("fveq1d", [c.st("fveq2d", [ki], "( KBd ` %s ) = ( KBd ` %s )" % (LIFT("e", "L", "i"), PIX))], "%s = %s" % (BD(LIFT("e", "L", "i"), "suc n"), BD(PIX, "suc n")))
    l2 = c.st("syl", [pi.sN, p.st("kbdsuc", [p.st("fvex", [], "%s e. _V" % IA), p.st("fvex", [], "%s e. _V" % IB)], "( n e. _om -> %s = %s )" % (BD(PIX, "suc n"), BD(IB, "n")))],
              "%s = %s" % (BD(PIX, "suc n"), BD(IB, "n")))
    ssi = c.st("syl", [si, p.st("peano2", [], "( i e. _om -> suc i e. _om )")], "suc i e. _om")
    ihl = pi.ih(c, [c.H], "suc i", ssi, [])
    ad = c.st("syl2anc", [si, pi.sN, p.st("nnsucadd", [], "( ( i e. _om /\\ n e. _om ) -> ( suc i +o n ) = ( i +o suc n ) )")], "( suc i +o n ) = ( i +o suc n )")
    l3, l3t = rw(p, c, ihl, concl(pi.B1, "suc i", "n"), ad, "( suc i +o n )", "( i +o suc n )")
    kbe = pi.kbe()
    r1 = c.st("fveq1d", [c.st("fveq2d", [kbe], "( KLift ` %s ) = ( KLift ` %s )" % (BD("e", "suc n"), BD(pi.B1, "n")))],
              "%s = %s" % (LIFT(BD("e", "suc n"), "L", "( i +o suc n )"), LIFT(BD(pi.B1, "n"), "L", "( i +o suc n )")))
    t = c.st("eqtrd", [c.st("eqtrd", [l1, l2], "%s = %s" % (BD(LIFT("e", "L", "i"), "suc n"), BD(IB, "n"))), l3], "%s = %s" % (BD(LIFT("e", "L", "i"), "suc n"), LIFT(BD(pi.B1, "n"), "L", "( i +o suc n )")))
    st = c.st("eqtr4d", [t, r1], concl("e", "i", "suc n"))
    fin = ti.finish(b2, ti.step_close(st), "N")
    # closed form
    cf = Ctx(p, (("E e. KEx", "N e. _om", KPS("E", "N")), ("L e. _om", "C e. _om")))
    body = lambda e, i: "( %s -> %s )" % (KPS(e, "N"), concl(e, i, "N"))
    al = cf.st("mpd", [cf.get("L e. _om"), cf.st("syl", [cf.get("N e. _om"), fin], ti.PH("N"))], "A. e e. KEx A. i e. _om %s" % body("e", "i"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (body("e", "i"), body("E", "i"))), p.st("!cong", [], "( i = C -> ( %s <-> %s ) )" % (body("E", "i"), body("E", "C")))],
               "( ( E e. KEx /\\ C e. _om ) -> ( A. e e. KEx A. i e. _om %s -> %s ) )" % (body("e", "i"), body("E", "C")))
    b = cf.st("sylc", [cf.st("jca", [cf.get("E e. KEx"), cf.get("C e. _om")], "( E e. KEx /\\ C e. _om )"), al, r2s], body("E", "C"))
    cf.st("mpd", [cf.get(KPS("E", "N")), b], concl("E", "C", "N"))
    p.done()


# ------------------------------------------------------------------ kbdinsl
def gen_kbdinsl():
    p = P("kbdinsl", "Instantiating level parameters commutes with taking the body after ` N ` binder types.")
    ctx_t = "U e. %s" % UL
    concl = lambda e, i, N: "%s = %s" % (BD(INSL(e, "U"), N), INSL(BD(e, N), "U"))
    ti = TInd(p, ctx_t, lambda e, i, N: KPS(e, N), concl, vs=("e", "i"), ivs=("s", "t"), doms=("KEx", "_om"))
    c = ti.base_ctx()
    sE, sU = c.get("e e. KEx"), c.get("U e. %s" % UL)
    ie = c.st("syl2anc", [sE, sU, p.st("kinslex", [], "( ( e e. KEx /\\ U e. %s ) -> %s e. KEx )" % (UL, INSL("e", "U")))], "%s e. KEx" % INSL("e", "U"))
    l = c.st("syl", [ie, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (INSL("e", "U"), BD(INSL("e", "U"), "(/)"), INSL("e", "U")))], "%s = %s" % (BD(INSL("e", "U"), "(/)"), INSL("e", "U")))
    kb0 = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> %s = e )" % BD("e", "(/)"))], "%s = e" % BD("e", "(/)"))
    r1 = c.st("fveq1d", [c.st("fveq2d", [kb0], "( KInsL ` %s ) = ( KInsL ` e )" % BD("e", "(/)"))], "%s = %s" % (INSL(BD("e", "(/)"), "U"), INSL("e", "U")))
    b2 = ti.base_close(c.st("eqtr4d", [l, r1], concl("e", "i", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    si, sU = c.get("i e. _om"), c.get("U e. %s" % UL)
    uL = c.st("syl", [sU, p.st("sseli", [p.st("kulvmap", [], "%s C_ ( LW ^m _om )" % UL)], "( U e. %s -> U e. ( LW ^m _om ) )" % UL)], "U e. ( LW ^m _om )")
    e0, iX = pi.eqX(INSL("e", "U"), "KInsL")
    IA, IB = INSL(pi.A1, "U"), INSL(pi.B1, "U")
    PIX = "<. 5o , <. %s , %s >. >." % (IA, IB)
    kf = c.st("syl", [uL, p.st("kinslfv", [pi.vA, pi.vB], "( U e. ( LW ^m _om ) -> %s = %s )" % (iX, PIX))], "%s = %s" % (iX, PIX))
    ki = c.st("eqtrd", [e0, kf], "%s = %s" % (INSL("e", "U"), PIX))
    l1 = c.st("fveq1d", [c.st("fveq2d", [ki], "( KBd ` %s ) = ( KBd ` %s )" % (INSL("e", "U"), PIX))], "%s = %s" % (BD(INSL("e", "U"), "suc n"), BD(PIX, "suc n")))
    l2 = c.st("syl", [pi.sN, p.st("kbdsuc", [p.st("fvex", [], "%s e. _V" % IA), p.st("fvex", [], "%s e. _V" % IB)], "( n e. _om -> %s = %s )" % (BD(PIX, "suc n"), BD(IB, "n")))],
              "%s = %s" % (BD(PIX, "suc n"), BD(IB, "n")))
    ihl = pi.ih(c, [c.H], "i", si, [])
    kbe = pi.kbe()
    r1 = c.st("fveq1d", [c.st("fveq2d", [kbe], "( KInsL ` %s ) = ( KInsL ` %s )" % (BD("e", "suc n"), BD(pi.B1, "n")))], "%s = %s" % (INSL(BD("e", "suc n"), "U"), INSL(BD(pi.B1, "n"), "U")))
    t = c.st("eqtrd", [c.st("eqtrd", [l1, l2], "%s = %s" % (BD(INSL("e", "U"), "suc n"), BD(IB, "n"))), ihl], "%s = %s" % (BD(INSL("e", "U"), "suc n"), INSL(BD(pi.B1, "n"), "U")))
    st = c.st("eqtr4d", [t, r1], concl("e", "i", "suc n"))
    fin = ti.finish(b2, ti.step_close(st), "N")
    cf = Ctx(p, (("E e. KEx", "N e. _om", KPS("E", "N")), "U e. %s" % UL))
    body = lambda e, i: "( %s -> %s )" % (KPS(e, "N"), concl(e, i, "N"))
    al = cf.st("mpd", [cf.get("U e. %s" % UL), cf.st("syl", [cf.get("N e. _om"), fin], ti.PH("N"))], "A. e e. KEx A. i e. _om %s" % body("e", "i"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (body("e", "i"), body("E", "i"))), p.st("!cong", [], "( i = (/) -> ( %s <-> %s ) )" % (body("E", "i"), body("E", "(/)")))],
               "( ( E e. KEx /\\ (/) e. _om ) -> ( A. e e. KEx A. i e. _om %s -> %s ) )" % (body("e", "i"), body("E", "(/)")))
    b = cf.st("sylc", [cf.st("jca", [cf.get("E e. KEx"), cf.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( E e. KEx /\\ (/) e. _om )"), al, r2s], body("E", "(/)"))
    cf.st("mpd", [cf.get(KPS("E", "N")), b], concl("E", "(/)", "N"))
    p.done()


# ------------------------------------------------------------------ krcex, kpstail
def gen_krcex():
    p = P("krcex", "Replacing the body after ` N ` binder types by an expression gives an expression.")
    ctx_t = "X e. KEx"
    concl = lambda e, i, N: "%s e. KEx" % RC(e, N, "X")
    ti = TInd(p, ctx_t, lambda e, i, N: KPS(e, N), concl, vs=("e", "i"), ivs=("s", "t"), doms=("KEx", "_om"))
    c = ti.base_ctx()
    sE, sX = c.get("e e. KEx"), c.get("X e. KEx")
    xL = c.st("syl", [sX, p.st("sseli", [p.st("kexss", [], "KEx C_ LW")], "( X e. KEx -> X e. LW )")], "X e. LW")
    k0 = c.st("syl2anc", [xL, sE, p.st("krc0", [], "( ( X e. LW /\\ e e. KEx ) -> %s = X )" % RC("e", "(/)", "X"))], "%s = X" % RC("e", "(/)", "X"))
    b2 = ti.base_close(c.st("eqeltrd", [k0, sX], concl("e", "i", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sX = c.get("X e. KEx")
    xL = c.st("syl", [sX, p.st("sseli", [p.st("kexss", [], "KEx C_ LW")], "( X e. KEx -> X e. LW )")], "X e. LW")
    kr, rhs = pi.krceq("X", xL)
    ihl = pi.ih(c, [c.H], "i", c.get("i e. _om"), [])
    kb = c.st("syl2anc", [pi.aK, ihl, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> ( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx ) )" % (
        pi.A1, RC(pi.B1, "n", "X"), pi.A1, RC(pi.B1, "n", "X"), pi.A1, RC(pi.B1, "n", "X"), rhs))],
        "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (pi.A1, RC(pi.B1, "n", "X"), pi.A1, RC(pi.B1, "n", "X"), rhs))
    st = c.st("eqeltrd", [kr, c.st("simp3d", [kb], "%s e. KEx" % rhs)], concl("e", "i", "suc n"))
    fin = ti.finish(b2, ti.step_close(st), "N")
    cf = Ctx(p, (("E e. KEx", "N e. _om", KPS("E", "N")), "X e. KEx"))
    body = lambda e, i: "( %s -> %s )" % (KPS(e, "N"), concl(e, i, "N"))
    al = cf.st("mpd", [cf.get("X e. KEx"), cf.st("syl", [cf.get("N e. _om"), fin], ti.PH("N"))], "A. e e. KEx A. i e. _om %s" % body("e", "i"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (body("e", "i"), body("E", "i"))), p.st("!cong", [], "( i = (/) -> ( %s <-> %s ) )" % (body("E", "i"), body("E", "(/)")))],
               "( ( E e. KEx /\\ (/) e. _om ) -> ( A. e e. KEx A. i e. _om %s -> %s ) )" % (body("e", "i"), body("E", "(/)")))
    b = cf.st("sylc", [cf.st("jca", [cf.get("E e. KEx"), cf.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( E e. KEx /\\ (/) e. _om )"), al, r2s], body("E", "(/)"))
    cf.st("mpd", [cf.get(KPS("E", "N")), b], concl("E", "(/)", "N"))
    p.done()


def gen_kpstail():
    p = P("kpstail", "The binder types of the body of a binder type.")
    c = Ctx(p, ("E e. KEx", "K e. _om", KPS("E", "suc K")))
    sE, sK, kp = c.get("E e. KEx"), c.get("K e. _om"), c.get(KPS("E", "suc K"))
    A1, B1 = "( 1st ` ( 2nd ` E ) )", "( 2nd ` ( 2nd ` E ) )"
    X5 = "<. 5o , <. %s , %s >. >." % (A1, B1)
    kk = lambda k: "( 1st ` ( ( KBd ` E ) ` %s ) ) = 5o" % k
    z = c.st("syl", [c.st("syl", [sK, p.st("nnord", [], "( K e. _om -> Ord K )")], "Ord K"), p.st("0elsuc", [], "( Ord K -> (/) e. suc K )")], "(/) e. suc K")
    f0 = rsp_at(p, c, "k", "(/)", "suc K", kk, kp, z)
    kb0 = c.st("syl", [sE, p.st("kbd0", [], "( E e. KEx -> ( ( KBd ` E ) ` (/) ) = E )")], "( ( KBd ` E ) ` (/) ) = E")
    f1, _ = rw(p, c, f0, kk("(/)"), kb0, "( ( KBd ` E ) ` (/) )", "E")
    k5 = p.st("kex5", [], "( E e. KEx -> ( ( 1st ` E ) = 5o -> ( E = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (X5, A1, B1))
    cj = c.st("sylc", [sE, f1, k5], "( E = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (X5, A1, B1))
    eX = c.st("simpld", [cj], "E = %s" % X5)
    vA, vB = p.st("fvex", [], "%s e. _V" % A1), p.st("fvex", [], "%s e. _V" % B1)
    cJ = Ctx(p, (c.t, "j e. K"))
    jn = cJ.get("j e. K")
    jom = cJ.st("syl2anc", [jn, cJ.get("K e. _om"), p.st("elnn", [], "( ( j e. K /\\ K e. _om ) -> j e. _om )")], "j e. _om")
    sj = cJ.st("mpbid", [jn, cJ.st("syl", [cJ.st("syl", [cJ.get("K e. _om"), p.st("nnord", [], "( K e. _om -> Ord K )")], "Ord K"), p.st("ordsucelsuc", [], "( Ord K -> ( j e. K <-> suc j e. suc K ) )")],
                                    "( j e. K <-> suc j e. suc K )")], "suc j e. suc K")
    g0 = rsp_at(p, cJ, "k", "suc j", "suc K", kk, cJ.get(KPS("E", "suc K")), sj)
    g1, ph1 = rw(p, cJ, g0, kk("suc j"), up(p, eX, "E = %s" % X5, [c.H, cJ.H]), "E", X5)
    bdXj, bdBj = "( ( KBd ` %s ) ` suc j )" % X5, "( ( KBd ` %s ) ` j )" % B1
    kbs = cJ.st("syl", [jom, p.st("kbdsuc", [vA, vB], "( j e. _om -> %s = %s )" % (bdXj, bdBj))], "%s = %s" % (bdXj, bdBj))
    g2, ph2 = rw(p, cJ, g1, ph1, kbs, bdXj, bdBj)
    ralj = p.st("ralrimiva", [g2], "( %s -> A. j e. K %s )" % (c.H, ph2))
    pk = trep(ph2, "j", "k")
    cbj = p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( %s <-> %s ) )" % (ph2, pk))], "( A. j e. K %s <-> %s )" % (ph2, KPS(B1, "K")))
    c.st("sylib", [ralj, cbj], KPS(B1, "K"))
    p.done()


# ------------------------------------------------------------------ kbdrc
def gen_kbdrc():
    p = P("kbdrc", "Taking the body after ` N ` binder types of an expression whose body after ` N + M ` binders is replaced.")
    ctx_t = ("M e. _om", "X e. KEx")
    concl = lambda e, i, N: "%s = %s" % (BD(RC(e, "( %s +o M )" % N, "X"), N), RC(BD(e, N), "M", "X"))
    ante = lambda e, i, N: (KPS(e, N), KPS(e, "( %s +o M )" % N))
    ti = TInd(p, ctx_t, ante, concl, vs=("e", "i"), ivs=("s", "t"), doms=("KEx", "_om"))
    c = ti.base_ctx()
    sE, sM, sX = c.get("e e. KEx"), c.get("M e. _om"), c.get("X e. KEx")
    m0 = c.st("syl", [sM, p.st("nna0r", [], "( M e. _om -> ( (/) +o M ) = M )")], "( (/) +o M ) = M")
    a1 = c.st("fveq2d", [c.st("opeq1d", [m0], "<. ( (/) +o M ) , X >. = <. M , X >.")], "%s = %s" % (RC("e", "( (/) +o M )", "X"), RC("e", "M", "X")))
    kpm, _ = rw(p, c, c.get(KPS("e", "( (/) +o M )")), KPS("e", "( (/) +o M )"), m0, "( (/) +o M )", "M")
    rex = c.st("syl2anc", [c.st("3jca", [sE, sM, kpm], "( e e. KEx /\\ M e. _om /\\ %s )" % KPS("e", "M")), sX,
                           p.st("krcex", [], "( ( ( e e. KEx /\\ M e. _om /\\ %s ) /\\ X e. KEx ) -> %s e. KEx )" % (KPS("e", "M"), RC("e", "M", "X")))], "%s e. KEx" % RC("e", "M", "X"))
    lhs0 = BD(RC("e", "( (/) +o M )", "X"), "(/)")
    a0 = c.st("fveq1d", [c.st("fveq2d", [a1], "( KBd ` %s ) = ( KBd ` %s )" % (RC("e", "( (/) +o M )", "X"), RC("e", "M", "X")))], "%s = %s" % (lhs0, BD(RC("e", "M", "X"), "(/)")))
    a2 = c.st("syl", [rex, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (RC("e", "M", "X"), BD(RC("e", "M", "X"), "(/)"), RC("e", "M", "X")))], "%s = %s" % (BD(RC("e", "M", "X"), "(/)"), RC("e", "M", "X")))
    kb0e = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> %s = e )" % BD("e", "(/)"))], "%s = e" % BD("e", "(/)"))
    r1 = c.st("fveq1d", [c.st("fveq2d", [kb0e], "( KRc ` %s ) = ( KRc ` e )" % BD("e", "(/)"))], "%s = %s" % (RC(BD("e", "(/)"), "M", "X"), RC("e", "M", "X")))
    b2 = ti.base_close(c.st("eqtr4d", [c.st("eqtrd", [a0, a2], "%s = %s" % (lhs0, RC("e", "M", "X"))), r1], concl("e", "i", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sM, sX = c.get("M e. _om"), c.get("X e. KEx")
    xL = c.st("syl", [sX, p.st("sseli", [p.st("kexss", [], "KEx C_ LW")], "( X e. KEx -> X e. LW )")], "X e. LW")
    nm = c.st("syl2anc", [pi.sN, sM, p.st("nnacl", [], "( ( n e. _om /\\ M e. _om ) -> ( n +o M ) e. _om )")], "( n +o M ) e. _om")
    sa = c.st("syl2anc", [pi.sN, sM, p.st("nnsucadd", [], "( ( n e. _om /\\ M e. _om ) -> ( suc n +o M ) = ( n +o suc M ) )")], "( suc n +o M ) = ( n +o suc M )")
    sb = c.st("syl2anc", [pi.sN, sM, p.st("nnasuc", [], "( ( n e. _om /\\ M e. _om ) -> ( n +o suc M ) = suc ( n +o M ) )")], "( n +o suc M ) = suc ( n +o M )")
    sab = c.st("eqtrd", [sa, sb], "( suc n +o M ) = suc ( n +o M )")
    kps2, _ = rw(p, c, c.get(KPS("e", "( suc n +o M )")), KPS("e", "( suc n +o M )"), sab, "( suc n +o M )", "suc ( n +o M )")
    kpt = c.st("syl3anc", [pi.sE, nm, kps2, p.st("kpstail", [], "( ( e e. KEx /\\ ( n +o M ) e. _om /\\ %s ) -> %s )" % (KPS("e", "suc ( n +o M )"), KPS(pi.B1, "( n +o M )")))], KPS(pi.B1, "( n +o M )"))
    a1 = c.st("fveq2d", [c.st("opeq1d", [sab], "<. ( suc n +o M ) , X >. = <. suc ( n +o M ) , X >.")], "%s = %s" % (RC("e", "( suc n +o M )", "X"), RC("e", "suc ( n +o M )", "X")))
    e0, rX = pi.eqX(RC("e", "suc ( n +o M )", "X"), "KRc")
    RHS = "<. 5o , <. %s , %s >. >." % (pi.A1, RC(pi.B1, "( n +o M )", "X"))
    kr = c.st("syl2anc", [nm, xL, p.st("krcsuc", [pi.vA, pi.vB], "( ( ( n +o M ) e. _om /\\ X e. LW ) -> %s = %s )" % (rX, RHS))], "%s = %s" % (rX, RHS))
    rc1 = c.st("eqtrd", [c.st("eqtrd", [a1, e0], "%s = %s" % (RC("e", "( suc n +o M )", "X"), rX)), kr], "%s = %s" % (RC("e", "( suc n +o M )", "X"), RHS))
    l1 = c.st("fveq1d", [c.st("fveq2d", [rc1], "( KBd ` %s ) = ( KBd ` %s )" % (RC("e", "( suc n +o M )", "X"), RHS))], "%s = %s" % (BD(RC("e", "( suc n +o M )", "X"), "suc n"), BD(RHS, "suc n")))
    l2 = c.st("syl", [pi.sN, p.st("kbdsuc", [pi.vA, p.st("fvex", [], "%s e. _V" % RC(pi.B1, "( n +o M )", "X"))], "( n e. _om -> %s = %s )" % (BD(RHS, "suc n"), BD(RC(pi.B1, "( n +o M )", "X"), "n")))],
              "%s = %s" % (BD(RHS, "suc n"), BD(RC(pi.B1, "( n +o M )", "X"), "n")))
    ihl = pi.ih(c, [c.H], "i", c.get("i e. _om"), [kpt])
    kbe = pi.kbe()
    r1 = c.st("fveq1d", [c.st("fveq2d", [kbe], "( KRc ` %s ) = ( KRc ` %s )" % (BD("e", "suc n"), BD(pi.B1, "n")))], "%s = %s" % (RC(BD("e", "suc n"), "M", "X"), RC(BD(pi.B1, "n"), "M", "X")))
    t = c.st("eqtrd", [c.st("eqtrd", [l1, l2], "%s = %s" % (BD(RC("e", "( suc n +o M )", "X"), "suc n"), BD(RC(pi.B1, "( n +o M )", "X"), "n"))), ihl],
             "%s = %s" % (BD(RC("e", "( suc n +o M )", "X"), "suc n"), RC(BD(pi.B1, "n"), "M", "X")))
    st = c.st("eqtr4d", [t, r1], concl("e", "i", "suc n"))
    fin = ti.finish(b2, ti.step_close(st), "N")
    cf = Ctx(p, (("E e. KEx", "N e. _om", (KPS("E", "N"), KPS("E", "( N +o M )"))), ("M e. _om", "X e. KEx")))
    body = lambda e, i: "( ( %s /\\ %s ) -> %s )" % (KPS(e, "N"), KPS(e, "( N +o M )"), concl(e, i, "N"))
    al = cf.st("mpd", [cf.get("( M e. _om /\\ X e. KEx )"), cf.st("syl", [cf.get("N e. _om"), fin], ti.PH("N"))], "A. e e. KEx A. i e. _om %s" % body("e", "i"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (body("e", "i"), body("E", "i"))), p.st("!cong", [], "( i = (/) -> ( %s <-> %s ) )" % (body("E", "i"), body("E", "(/)")))],
               "( ( E e. KEx /\\ (/) e. _om ) -> ( A. e e. KEx A. i e. _om %s -> %s ) )" % (body("e", "i"), body("E", "(/)")))
    b = cf.st("sylc", [cf.st("jca", [cf.get("E e. KEx"), cf.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( E e. KEx /\\ (/) e. _om )"), al, r2s], body("E", "(/)"))
    cf.st("mpd", [cf.get("( %s /\\ %s )" % (KPS("E", "N"), KPS("E", "( N +o M )"))), b], concl("E", "(/)", "N"))
    p.done()


# ------------------------------------------------------------------ binder types of the results
def bdpi_at(p, c, E, El, N, Nl, kpsN, k, kl):
    """k e. N : KBd(E,k) = <. 5o , <. A' , B' >. >. (bd_pi) and k e. _om"""
    ko = c.st("syl2anc", [kl, Nl, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (k, N, N, k))], "%s e. _om" % k)
    ss = c.st("mpd", [kl, c.st("syl", [c.st("syl", [Nl, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (N, N))], "Ord %s" % N), p.st("ordsucss", [], "( Ord %s -> ( %s e. %s -> suc %s C_ %s ) )" % (N, k, N, k, N))],
                                    "( %s e. %s -> suc %s C_ %s )" % (k, N, k, N))], "suc %s C_ %s" % (k, N))
    kps1 = c.st("mpd", [kpsN, c.st("syl", [ss, p.st("ssralv", [], "( suc %s C_ %s -> ( %s -> %s ) )" % (k, N, KPS(E, N), KPS(E, "suc %s" % k)))], "( %s -> %s )" % (KPS(E, N), KPS(E, "suc %s" % k)))], KPS(E, "suc %s" % k))
    d = bd_pi(p, c, E, El, k, ko, kps1)
    d["ko"] = ko
    return d


def kps_sub2(p, c, E, K, N, sslab, kpsN):
    return c.st("mpd", [kpsN, c.st("syl", [sslab, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (K, N, KPS(E, N), KPS(E, K)))], "( %s -> %s )" % (KPS(E, N), KPS(E, K)))], KPS(E, K))


def dm_ral(p, c, E2, N, DMr, prove):
    """from prove(c2, a) giving ( c2.H -> ( 1st BD(E2,a) = 5o /\\ DM(E2,a) = DMr(a) ) ): KPS(E2,N) and A. k e. N DM(E2,k) = DMr(k)"""
    PK = lambda k: "( ( 1st ` %s ) = 5o /\\ %s = %s )" % (BD(E2, k), DM(E2, k), DMr(k))
    allk = ral_intro(p, c, "k", "a", N, PK, prove)
    k5 = ral_intro(p, c, "k", "b", N, lambda k: "( 1st ` %s ) = 5o" % BD(E2, k),
                   lambda c2: c2.st("simpld", [rsp_at(p, c2, "k", "b", N, PK, up(p, allk, "A. k e. %s %s" % (N, PK("k")), [c.H, c2.H]), c2.get("b e. %s" % N))], "( 1st ` %s ) = 5o" % BD(E2, "b")))
    dm = ral_intro(p, c, "k", "b", N, lambda k: "%s = %s" % (DM(E2, k), DMr(k)),
                   lambda c2: c2.st("simprd", [rsp_at(p, c2, "k", "b", N, PK, up(p, allk, "A. k e. %s %s" % (N, PK("k")), [c.H, c2.H]), c2.get("b e. %s" % N))], "%s = %s" % (DM(E2, "b"), DMr("b"))))
    return k5, dm


def gen_kdmrc():
    p = P("kdmrc", "Replacing the body after ` N ` binder types keeps those binder types.")
    E2 = RC("E", "N", "X")
    c = Ctx(p, (("E e. KEx", "N e. _om", KPS("E", "N")), "X e. KEx"))
    sE, sN, kp, sX = c.get("E e. KEx"), c.get("N e. _om"), c.get(KPS("E", "N")), c.get("X e. KEx")
    xL = c.st("syl", [sX, p.st("sseli", [p.st("kexss", [], "KEx C_ LW")], "( X e. KEx -> X e. LW )")], "X e. LW")
    ex = c.st("syl2anc", [c.st("3jca", [sE, sN, kp], "( E e. KEx /\\ N e. _om /\\ %s )" % KPS("E", "N")), sX,
                          p.st("krcex", [], "( ( ( E e. KEx /\\ N e. _om /\\ %s ) /\\ X e. KEx ) -> %s e. KEx )" % (KPS("E", "N"), E2))], "%s e. KEx" % E2)
    n0 = c.st("syl", [sN, p.st("nna0", [], "( N e. _om -> ( N +o (/) ) = N )")], "( N +o (/) ) = N")
    kpz = c.st("syl", [n0, p.st("!cong", [], "( ( N +o (/) ) = N -> ( %s <-> %s ) )" % (KPS("E", "( N +o (/) )"), KPS("E", "N")))], "( %s <-> %s )" % (KPS("E", "( N +o (/) )"), KPS("E", "N")))
    kpn0 = c.st("mpbird", [kp, kpz], KPS("E", "( N +o (/) )"))
    BR = lambda K, M: "( ( ( E e. KEx /\\ %s e. _om /\\ ( %s /\\ %s ) ) /\\ ( %s e. _om /\\ X e. KEx ) ) -> %s = %s )" % (K, KPS("E", K), KPS("E", "( %s +o %s )" % (K, M)), M, BD(RC("E", "( %s +o %s )" % (K, M), "X"), K), RC(BD("E", K), M, "X"))
    b0 = c.st("syl2anc", [c.st("3jca", [sE, sN, c.st("jca", [kp, kpn0], "( %s /\\ %s )" % (KPS("E", "N"), KPS("E", "( N +o (/) )")))], "( E e. KEx /\\ N e. _om /\\ ( %s /\\ %s ) )" % (KPS("E", "N"), KPS("E", "( N +o (/) )"))),
                          c.st("jca", [c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), sX], "( (/) e. _om /\\ X e. KEx )"), p.st("kbdrc", [], BR("N", "(/)"))],
              "%s = %s" % (BD(RC("E", "( N +o (/) )", "X"), "N"), RC(BD("E", "N"), "(/)", "X")))
    bdx = c.st("syl3anc", [sE, sN, kp, p.st("kbdex", [], "( ( E e. KEx /\\ N e. _om /\\ %s ) -> %s e. KEx )" % (KPS("E", "N"), BD("E", "N")))], "%s e. KEx" % BD("E", "N"))
    b1 = c.st("syl2anc", [xL, bdx, p.st("krc0", [], "( ( X e. LW /\\ %s e. KEx ) -> %s = X )" % (BD("E", "N"), RC(BD("E", "N"), "(/)", "X")))], "%s = X" % RC(BD("E", "N"), "(/)", "X"))
    b2, b2t = rw(p, c, c.st("eqtrd", [b0, b1], "%s = X" % BD(RC("E", "( N +o (/) )", "X"), "N")), "%s = X" % BD(RC("E", "( N +o (/) )", "X"), "N"), n0, "( N +o (/) )", "N")

    def pk(c2):
        ch2 = [c.H, c2.H]
        aN = c2.get("a e. N")
        d = bdpi_at(p, c2, "E", c2.get("E e. KEx"), "N", c2.get("N e. _om"), c2.get(KPS("E", "N")), "a", aN)
        ex2 = c2.st("syl2anc", [c2.get("N e. _om"), aN, p.st("nnsubsuc", [], "( ( N e. _om /\\ a e. N ) -> E. j e. N ( a +o suc j ) = N )")], "E. j e. N ( a +o suc j ) = N")
        c3 = Ctx(p, ((c2.t, "j e. N"), "( a +o suc j ) = N"))
        ch3 = [c2.H, tstr((c2.t, "j e. N")), c3.H]
        jN, aj = c3.get("j e. N"), c3.get("( a +o suc j ) = N")
        jo = c3.st("syl2anc", [jN, c3.get("N e. _om"), p.st("elnn", [], "( ( j e. N /\\ N e. _om ) -> j e. _om )")], "j e. _om")
        sjo = c3.st("syl", [jo, p.st("peano2", [], "( j e. _om -> suc j e. _om )")], "suc j e. _om")
        kpa = kps_sub2(p, c3, "E", "a", "N", c3.st("syl2anc", [c3.st("syl", [c3.get("N e. _om"), p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), up(p, aN, "a e. N", ch3),
                                                              p.st("ordelss", [], "( ( Ord N /\\ a e. N ) -> a C_ N )")], "a C_ N"), c3.get(KPS("E", "N")))
        kpaj, _ = rw(p, c3, c3.get(KPS("E", "N")), KPS("E", "N"), c3.st("eqcomd", [aj], "N = ( a +o suc j )"), "N", "( a +o suc j )")
        e1 = c3.st("syl2anc", [c3.st("3jca", [c3.get("E e. KEx"), up(p, d["ko"], "a e. _om", ch3), c3.st("jca", [kpa, kpaj], "( %s /\\ %s )" % (KPS("E", "a"), KPS("E", "( a +o suc j )")))],
                                     "( E e. KEx /\\ a e. _om /\\ ( %s /\\ %s ) )" % (KPS("E", "a"), KPS("E", "( a +o suc j )"))),
                               c3.st("jca", [sjo, c3.get("X e. KEx")], "( suc j e. _om /\\ X e. KEx )"), p.st("kbdrc", [], BR("a", "suc j"))],
                   "%s = %s" % (BD(RC("E", "( a +o suc j )", "X"), "a"), RC(BD("E", "a"), "suc j", "X")))
        e2, e2t = rw(p, c3, e1, "%s = %s" % (BD(RC("E", "( a +o suc j )", "X"), "a"), RC(BD("E", "a"), "suc j", "X")), aj, "( a +o suc j )", "N")
        e3 = c3.st("fveq1d", [c3.st("fveq2d", [up(p, d["eq"], "%s = %s" % (d["BK"], d["X5"]), ch3)], "( KRc ` %s ) = ( KRc ` %s )" % (d["BK"], d["X5"]))], "%s = %s" % (RC(d["BK"], "suc j", "X"), RC(d["X5"], "suc j", "X")))
        PX = "<. 5o , <. %s , %s >. >." % (d["A"], RC(d["B"], "j", "X"))
        e4 = c3.st("syl2anc", [jo, up(p, xL, "X e. LW", [c.H] + ch3), p.st("krcsuc", [p.st("fvex", [], "%s e. _V" % d["A"]), p.st("fvex", [], "%s e. _V" % d["B"])], "( ( j e. _om /\\ X e. LW ) -> %s = %s )" % (RC(d["X5"], "suc j", "X"), PX))],
                   "%s = %s" % (RC(d["X5"], "suc j", "X"), PX))
        e5 = c3.st("eqtrd", [c3.st("eqtrd", [e2, e3], "%s = %s" % (BD(E2, "a"), RC(d["X5"], "suc j", "X"))), e4], "%s = %s" % (BD(E2, "a"), PX))
        Y2 = RC(d["B"], "j", "X")
        v5 = p.st("elexi", [p.st("5on", [], "5o e. On")], "5o e. _V")
        vY = p.st("opex", [], "<. %s , %s >. e. _V" % (d["A"], Y2))
        f1 = c3.st("eqtrd", [c3.st("fveq2d", [e5], "( 1st ` %s ) = ( 1st ` %s )" % (BD(E2, "a"), PX)), c3.st("a1i", [p.st("op1st", [v5, vY], "( 1st ` %s ) = 5o" % PX)], "( 1st ` %s ) = 5o" % PX)],
                   "( 1st ` %s ) = 5o" % BD(E2, "a"))
        o2 = p.st("op2nd", [v5, vY], "( 2nd ` %s ) = <. %s , %s >." % (PX, d["A"], Y2))
        o3 = p.st("op1st", [p.st("fvex", [], "%s e. _V" % d["A"]), p.st("fvex", [], "%s e. _V" % Y2)], "( 1st ` <. %s , %s >. ) = %s" % (d["A"], Y2, d["A"]))
        o23 = p.st("eqtri", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , %s >. )" % (PX, d["A"], Y2)), o3], "( 1st ` ( 2nd ` %s ) ) = %s" % (PX, d["A"]))
        f2 = c3.st("eqtrd", [c3.st("fveq2d", [c3.st("fveq2d", [e5], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(E2, "a"), PX))], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(E2, "a"), PX)),
                             c3.st("a1i", [o23], "( 1st ` ( 2nd ` %s ) ) = %s" % (PX, d["A"]))], "%s = %s" % (DM(E2, "a"), d["A"]))
        g = c3.st("jca", [f1, f2], "( ( 1st ` %s ) = 5o /\\ %s = %s )" % (BD(E2, "a"), DM(E2, "a"), DM("E", "a")))
        G = "( ( 1st ` %s ) = 5o /\\ %s = %s )" % (BD(E2, "a"), DM(E2, "a"), DM("E", "a"))
        r = p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( ( a +o suc j ) = N -> %s ) )" % (tstr((c2.t, "j e. N")), G))], "( %s -> ( E. j e. N ( a +o suc j ) = N -> %s ) )" % (c2.H, G))
        return c2.st("mpd", [ex2, r], G)
    k5, dm = dm_ral(p, c, E2, "N", lambda k: DM("E", k), pk)
    c.st("3jca", [ex, k5, c.st("jca", [dm, b2], "( A. k e. N %s = %s /\\ %s = X )" % (DM(E2, "k"), DM("E", "k"), BD(E2, "N")))],
         "( %s e. KEx /\\ %s /\\ ( A. k e. N %s = %s /\\ %s = X ) )" % (E2, KPS(E2, "N"), DM(E2, "k"), DM("E", "k"), BD(E2, "N")))
    p.done()



def pi_parts(p, c, PX, A, Y):
    """( H -> ( 1st ` PX ) = 5o ) facts for PX = <. 5o , <. A , Y >. >. as closed labels"""
    v5 = p.st("elexi", [p.st("5on", [], "5o e. On")], "5o e. _V")
    vY = p.st("opex", [], "<. %s , %s >. e. _V" % (A, Y))
    o1 = p.st("op1st", [v5, vY], "( 1st ` %s ) = 5o" % PX)
    o2 = p.st("op2nd", [v5, vY], "( 2nd ` %s ) = <. %s , %s >." % (PX, A, Y))
    o3 = p.st("op1st", [exl(p, A), exl(p, Y)], "( 1st ` <. %s , %s >. ) = %s" % (A, Y, A))
    o23 = p.st("eqtri", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , %s >. )" % (PX, A, Y)), o3], "( 1st ` ( 2nd ` %s ) ) = %s" % (PX, A))
    return o1, o23


def exl(p, t):
    if t.startswith("<."):
        return p.st("opex", [], "%s e. _V" % t)
    return p.st("fvex", [], "%s e. _V" % t)


def gen_kdmtr(name, desc, E2, ctx2, TR, trlab, trex, bdlem, bdhyp, pifun):
    """generic: E2 = TR(E) ; BD(E2, k) = TR_k(BD(E, k)) by bdlem ; TR_k of a Pi node by pifun"""
    p = P(name, desc)
    c = Ctx(p, (("E e. KEx", "N e. _om", KPS("E", "N")), ctx2))
    sE, sN, kp = c.get("E e. KEx"), c.get("N e. _om"), c.get(KPS("E", "N"))
    ex = trex(p, c)

    def pk(c2):
        aN = c2.get("a e. N")
        d = bdpi_at(p, c2, "E", c2.get("E e. KEx"), "N", c2.get("N e. _om"), c2.get(KPS("E", "N")), "a", aN)
        kpa = kps_sub2(p, c2, "E", "a", "N", c2.st("syl2anc", [c2.st("syl", [c2.get("N e. _om"), p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), aN,
                                                              p.st("ordelss", [], "( ( Ord N /\\ a e. N ) -> a C_ N )")], "a C_ N"), c2.get(KPS("E", "N")))
        e1 = bdlem(p, c2, "a", d["ko"], kpa)
        e2 = c2.st("syl", [d["eq"], p.st("!cong", [], "( %s = %s -> %s = %s )" % (d["BK"], d["X5"], TR(d["BK"], "a"), TR(d["X5"], "a")))],
                   "%s = %s" % (TR(d["BK"], "a"), TR(d["X5"], "a")))
        e3, PX, A2, Y2 = pifun(p, c2, d, "a")
        e5 = c2.st("eqtrd", [c2.st("eqtrd", [e1, e2], "%s = %s" % (BD(E2, "a"), TR(d["X5"], "a"))), e3], "%s = %s" % (BD(E2, "a"), PX))
        o1, o23 = pi_parts(p, c2, PX, A2, Y2)
        f1 = c2.st("eqtrd", [c2.st("fveq2d", [e5], "( 1st ` %s ) = ( 1st ` %s )" % (BD(E2, "a"), PX)), c2.st("a1i", [o1], "( 1st ` %s ) = 5o" % PX)], "( 1st ` %s ) = 5o" % BD(E2, "a"))
        f2 = c2.st("eqtrd", [c2.st("fveq2d", [c2.st("fveq2d", [e5], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(E2, "a"), PX))], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(E2, "a"), PX)),
                             c2.st("a1i", [o23], "( 1st ` ( 2nd ` %s ) ) = %s" % (PX, A2))], "%s = %s" % (DM(E2, "a"), A2))
        return c2.st("jca", [f1, f2], "( ( 1st ` %s ) = 5o /\\ %s = %s )" % (BD(E2, "a"), DM(E2, "a"), A2))
    k5, dm = dm_ral(p, c, E2, "N", lambda k: TR(DM("E", k), k), pk)
    bN = bdlem(p, c, "N", sN, kp)
    c.st("3jca", [ex, k5, c.st("jca", [dm, bN], "( A. k e. N %s = %s /\\ %s = %s )" % (DM(E2, "k"), TR(DM("E", "k"), "k"), BD(E2, "N"), TR(BD("E", "N"), "N")))],
         "( %s e. KEx /\\ %s /\\ ( A. k e. N %s = %s /\\ %s = %s ) )" % (E2, KPS(E2, "N"), DM(E2, "k"), TR(DM("E", "k"), "k"), BD(E2, "N"), TR(BD("E", "N"), "N")))
    p.done()


def gen_kdmlift():
    E2 = LIFT("E", "L", "C")
    TR = lambda x, k: LIFT(x, "L", "( C +o %s )" % k)

    def trex(p, c):
        return c.st("syl3anc", [c.get("E e. KEx"), c.get("L e. _om"), c.get("C e. _om"), p.st("kliftex", [], "( ( E e. KEx /\\ L e. _om /\\ C e. _om ) -> %s e. KEx )" % E2)], "%s e. KEx" % E2)

    def bdlem(p, c, k, kl, kpk):
        return c.st("syl2anc", [c.st("3jca", [c.get("E e. KEx"), kl, kpk], "( E e. KEx /\\ %s e. _om /\\ %s )" % (k, KPS("E", k))), c.get("( L e. _om /\\ C e. _om )"),
                                p.st("kbdlift", [], "( ( ( E e. KEx /\\ %s e. _om /\\ %s ) /\\ ( L e. _om /\\ C e. _om ) ) -> %s = %s )" % (k, KPS("E", k), BD(E2, k), TR(BD("E", k), k)))],
                    "%s = %s" % (BD(E2, k), TR(BD("E", k), k)))

    def pifun(p, c, d, k):
        A2, Y2 = LIFT(d["A"], "L", "( C +o %s )" % k), LIFT(d["B"], "L", "suc ( C +o %s )" % k)
        PX = "<. 5o , <. %s , %s >. >." % (A2, Y2)
        ck = c.st("syl2anc", [c.get("C e. _om"), d["ko"], p.st("nnacl", [], "( ( C e. _om /\\ %s e. _om ) -> ( C +o %s ) e. _om )" % (k, k))], "( C +o %s ) e. _om" % k)
        e = c.st("syl2anc", [c.get("L e. _om"), ck, p.st("kliftfp", [p.st("fvex", [], "%s e. _V" % d["A"]), p.st("fvex", [], "%s e. _V" % d["B"])],
                                                             "( ( L e. _om /\\ ( C +o %s ) e. _om ) -> %s = %s )" % (k, TR(d["X5"], k), PX))], "%s = %s" % (TR(d["X5"], k), PX))
        return e, PX, A2, Y2
    gen_kdmtr("kdmlift", "The binder types of a lifted expression.", E2, ("L e. _om", "C e. _om"), TR, None, trex, bdlem, None, pifun)


def gen_kdminsl():
    E2 = INSL("E", "U")
    TR = lambda x, k: INSL(x, "U")

    def trex(p, c):
        return c.st("syl2anc", [c.get("E e. KEx"), c.get("U e. %s" % UL), p.st("kinslex", [], "( ( E e. KEx /\\ U e. %s ) -> %s e. KEx )" % (UL, E2))], "%s e. KEx" % E2)

    def bdlem(p, c, k, kl, kpk):
        return c.st("syl2anc", [c.st("3jca", [c.get("E e. KEx"), kl, kpk], "( E e. KEx /\\ %s e. _om /\\ %s )" % (k, KPS("E", k))), c.get("U e. %s" % UL),
                                p.st("kbdinsl", [], "( ( ( E e. KEx /\\ %s e. _om /\\ %s ) /\\ U e. %s ) -> %s = %s )" % (k, KPS("E", k), UL, BD(E2, k), TR(BD("E", k), k)))],
                    "%s = %s" % (BD(E2, k), TR(BD("E", k), k)))

    def pifun(p, c, d, k):
        A2, Y2 = INSL(d["A"], "U"), INSL(d["B"], "U")
        PX = "<. 5o , <. %s , %s >. >." % (A2, Y2)
        uL = c.st("syl", [c.get("U e. %s" % UL), p.st("sseli", [p.st("kulvmap", [], "%s C_ ( LW ^m _om )" % UL)], "( U e. %s -> U e. ( LW ^m _om ) )" % UL)], "U e. ( LW ^m _om )")
        e = c.st("syl", [uL, p.st("kinslfv", [p.st("fvex", [], "%s e. _V" % d["A"]), p.st("fvex", [], "%s e. _V" % d["B"])], "( U e. ( LW ^m _om ) -> %s = %s )" % (TR(d["X5"], k), PX))], "%s = %s" % (TR(d["X5"], k), PX))
        return e, PX, A2, Y2
    gen_kdmtr("kdminsl", "The binder types of an expression with instantiated level parameters.", E2, "U e. %s" % UL, TR, None, trex, bdlem, None, pifun)



# ------------------------------------------------------------------ kawcmp
SHv = lambda R: "( v e. _om |-> ( %s ` suc v ) )" % R
PARt = lambda Y, Q: "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (Y, Q)


def shv_d2(p, c, R, Rl):
    c2 = Ctx(p, (c.t, "v e. _om"))
    fr = c2.st("syl", [up(p, Rl, "%s e. %s" % (R, D2), [c.H, c2.H]), p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (R, D2, R))], "%s : _om --> LW" % R)
    v = c2.st("ffvelcdmd", [fr, c2.st("syl", [c2.get("v e. _om"), p.st("peano2", [], "( v e. _om -> suc v e. _om )")], "suc v e. _om")], "( %s ` suc v ) e. LW" % R)
    f = p.st("fmptd", [v, p.st("eqid", [], "%s = %s" % (SHv(R), SHv(R)))], "( %s -> %s : _om --> LW )" % (c.H, SHv(R)))
    m = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (SHv(R), D2, SHv(R)))], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (SHv(R), D2, SHv(R)))
    m2 = c.st("mp2ani", [m, p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V")], "( %s e. %s <-> %s : _om --> LW )" % (SHv(R), D2, SHv(R)))
    return c.st("mpbird", [f, m2], "%s e. %s" % (SHv(R), D2))


def gen_kawcmp():
    p = P("kawcmp", "Iterated application to ` P ` values after ` Q ` , then to the first ` Q ` values, is iterated application to ` P + Q ` values.")
    H = "( V e. _V /\\ P e. _om )"
    G = lambda c_, m: "%s = %s" % (AW(AW("V", "P", PARt(c_, m)), m, c_), AW("V", "( P +o %s )" % m, c_))
    PH = lambda m: "( %s -> A. c e. %s %s )" % (H, D2, G("c", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "Q")]
    c0 = Ctx(p, (("V e. _V", "P e. _om"), "c e. %s" % D2))
    sV, sP, sc = c0.get("V e. _V"), c0.get("P e. _om"), c0.get("c e. %s" % D2)
    a1 = c0.st("syl2anc", [c0.st("a1i", [p.st("fvex", [], "%s e. _V" % AW("V", "P", PARt("c", "(/)")))], "%s e. _V" % AW("V", "P", PARt("c", "(/)"))), sc,
                           p.st("kaw0", [], "( ( %s e. _V /\\ c e. %s ) -> %s = %s )" % (AW("V", "P", PARt("c", "(/)")), D2, AW(AW("V", "P", PARt("c", "(/)")), "(/)", "c"), AW("V", "P", PARt("c", "(/)"))))],
               "%s = %s" % (AW(AW("V", "P", PARt("c", "(/)")), "(/)", "c"), AW("V", "P", PARt("c", "(/)"))))
    c0w = Ctx(p, (c0.t, "w e. _om"))
    pw = c0w.st("fveq2d", [c0w.st("syl", [c0w.get("w e. _om"), p.st("nna0r", [], "( w e. _om -> ( (/) +o w ) = w )")], "( (/) +o w ) = w")], "( c ` ( (/) +o w ) ) = ( c ` w )")
    pm = p.st("mpteq2dva", [pw], "( %s -> %s = ( w e. _om |-> ( c ` w ) ) )" % (c0.H, PARt("c", "(/)")))
    pf = c0.st("feqmptd", [c0.st("syl", [sc, p.st("elmapi", [], "( c e. %s -> c : _om --> LW )" % D2)], "c : _om --> LW")], "c = ( w e. _om |-> ( c ` w ) )")
    p0 = c0.st("eqtr4d", [pm, pf], "%s = c" % PARt("c", "(/)"))
    a2 = c0.st("syl", [p0, p.st("!cong", [], "( %s = c -> %s = %s )" % (PARt("c", "(/)"), AW("V", "P", PARt("c", "(/)")), AW("V", "P", "c")))], "%s = %s" % (AW("V", "P", PARt("c", "(/)")), AW("V", "P", "c")))
    a3 = c0.st("syl", [c0.st("syl", [sP, p.st("nna0", [], "( P e. _om -> ( P +o (/) ) = P )")], "( P +o (/) ) = P"), p.st("!cong", [], "( ( P +o (/) ) = P -> %s = %s )" % (AW("V", "( P +o (/) )", "c"), AW("V", "P", "c")))],
               "%s = %s" % (AW("V", "( P +o (/) )", "c"), AW("V", "P", "c")))
    b0 = c0.st("eqtr4d", [c0.st("eqtrd", [a1, a2], "%s = %s" % (AW(AW("V", "P", PARt("c", "(/)")), "(/)", "c"), AW("V", "P", "c"))), a3], G("c", "(/)"))
    base = p.st("ralrimiva", [b0], PH("(/)"))
    # step
    c = Ctx(p, ((("n e. _om", PH("n")), ("V e. _V", "P e. _om")), "d e. %s" % D2))
    sn, sV, sP, sc = c.get("n e. _om"), c.get("V e. _V"), c.get("P e. _om"), c.get("d e. %s" % D2)
    ih = c.st("mpd", [c.get(H), c.get(PH("n"))], "A. c e. %s %s" % (D2, G("c", "n")))
    shd = shv_d2(p, c, "d", sc)
    gi = rsp_at(p, c, "c", SHv("d"), D2, lambda x: G(x, "n"), ih, shd)
    Z = AW("V", "P", PARt("d", "suc n"))
    k1 = c.st("syl3anc", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % Z)], "%s e. _V" % Z), sn, sc,
                          p.st("kawsnoc", [], "( ( %s e. _V /\\ n e. _om /\\ d e. %s ) -> %s = ( %s \" { ( d ` (/) ) } ) )" % (Z, D2, AW(Z, "suc n", "d"), AW(Z, "n", SHv("d"))))],
              "%s = ( %s \" { ( d ` (/) ) } )" % (AW(Z, "suc n", "d"), AW(Z, "n", SHv("d"))))
    cw = Ctx(p, (c.t, "u e. _om"))
    wo = cw.get("u e. _om")
    q1 = cw.st("syl2anc", [up(p, sn, "n e. _om", [c.H, cw.H]), wo, p.st("nnsucadd", [], "( ( n e. _om /\\ u e. _om ) -> ( suc n +o u ) = ( n +o suc u ) )")], "( suc n +o u ) = ( n +o suc u )")
    q2 = cw.st("syl2anc", [up(p, sn, "n e. _om", [c.H, cw.H]), wo, p.st("nnasuc", [], "( ( n e. _om /\\ u e. _om ) -> ( n +o suc u ) = suc ( n +o u ) )")], "( n +o suc u ) = suc ( n +o u )")
    nw = cw.st("syl2anc", [up(p, sn, "n e. _om", [c.H, cw.H]), wo, p.st("nnacl", [], "( ( n e. _om /\\ u e. _om ) -> ( n +o u ) e. _om )")], "( n +o u ) e. _om")
    q3 = cw.st("syl", [nw, p.st("fvmpt", [p.st("!cong", [], "( v = ( n +o u ) -> ( d ` suc v ) = ( d ` suc ( n +o u ) ) )"), p.st("eqid", [], "%s = %s" % (SHv("d"), SHv("d"))), p.st("fvex", [], "( d ` suc ( n +o u ) ) e. _V")],
                                           "( ( n +o u ) e. _om -> ( %s ` ( n +o u ) ) = ( d ` suc ( n +o u ) ) )" % SHv("d"))], "( %s ` ( n +o u ) ) = ( d ` suc ( n +o u ) )" % SHv("d"))
    q4 = cw.st("eqtr4d", [cw.st("fveq2d", [cw.st("eqtrd", [q1, q2], "( suc n +o u ) = suc ( n +o u )")], "( d ` ( suc n +o u ) ) = ( d ` suc ( n +o u ) )"), q3], "( d ` ( suc n +o u ) ) = ( %s ` ( n +o u ) )" % SHv("d"))
    PU = lambda Y, Q: "( u e. _om |-> ( %s ` ( %s +o u ) ) )" % (Y, Q)
    pe0 = p.st("mpteq2dva", [q4], "( %s -> %s = %s )" % (c.H, PU("d", "suc n"), PU(SHv("d"), "n")))
    cb1 = p.st("cbvmptv", [p.st("!cong", [], "( w = u -> ( d ` ( suc n +o w ) ) = ( d ` ( suc n +o u ) ) )")], "%s = %s" % (PARt("d", "suc n"), PU("d", "suc n")))
    cb2 = p.st("cbvmptv", [p.st("!cong", [], "( w = u -> ( %s ` ( n +o w ) ) = ( %s ` ( n +o u ) ) )" % (SHv("d"), SHv("d")))], "%s = %s" % (PARt(SHv("d"), "n"), PU(SHv("d"), "n")))
    pe = c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cb1], "%s = %s" % (PARt("d", "suc n"), PU("d", "suc n"))), pe0], "%s = %s" % (PARt("d", "suc n"), PU(SHv("d"), "n"))), c.st("a1i", [cb2], "%s = %s" % (PARt(SHv("d"), "n"), PU(SHv("d"), "n")))],
              "%s = %s" % (PARt("d", "suc n"), PARt(SHv("d"), "n")))
    k2 = c.st("syl", [pe, p.st("!cong", [], "( %s = %s -> %s = %s )" % (PARt("d", "suc n"), PARt(SHv("d"), "n"), AW(Z, "n", SHv("d")), AW(AW("V", "P", PARt(SHv("d"), "n")), "n", SHv("d"))))],
              "%s = %s" % (AW(Z, "n", SHv("d")), AW(AW("V", "P", PARt(SHv("d"), "n")), "n", SHv("d"))))
    k3 = c.st("eqtrd", [k2, gi], "%s = %s" % (AW(Z, "n", SHv("d")), AW("V", "( P +o n )", SHv("d"))))
    k4 = c.st("imaeq1d", [k3], "( %s \" { ( d ` (/) ) } ) = ( %s \" { ( d ` (/) ) } )" % (AW(Z, "n", SHv("d")), AW("V", "( P +o n )", SHv("d"))))
    pn = c.st("syl2anc", [sP, sn, p.st("nnacl", [], "( ( P e. _om /\\ n e. _om ) -> ( P +o n ) e. _om )")], "( P +o n ) e. _om")
    k5 = c.st("syl3anc", [sV, pn, sc, p.st("kawsnoc", [], "( ( V e. _V /\\ ( P +o n ) e. _om /\\ d e. %s ) -> %s = ( %s \" { ( d ` (/) ) } ) )" % (D2, AW("V", "suc ( P +o n )", "d"), AW("V", "( P +o n )", SHv("d"))))],
              "%s = ( %s \" { ( d ` (/) ) } )" % (AW("V", "suc ( P +o n )", "d"), AW("V", "( P +o n )", SHv("d"))))
    k6 = c.st("syl", [c.st("syl2anc", [sP, sn, p.st("nnasuc", [], "( ( P e. _om /\\ n e. _om ) -> ( P +o suc n ) = suc ( P +o n ) )")], "( P +o suc n ) = suc ( P +o n )"),
                      p.st("!cong", [], "( ( P +o suc n ) = suc ( P +o n ) -> %s = %s )" % (AW("V", "( P +o suc n )", "d"), AW("V", "suc ( P +o n )", "d")))], "%s = %s" % (AW("V", "( P +o suc n )", "d"), AW("V", "suc ( P +o n )", "d")))
    g = c.st("eqtr4d", [c.st("eqtrd", [k1, k4], "%s = ( %s \" { ( d ` (/) ) } )" % (AW(Z, "suc n", "d"), AW("V", "( P +o n )", SHv("d")))), c.st("eqtrd", [k6, k5], "%s = ( %s \" { ( d ` (/) ) } )" % (AW("V", "( P +o suc n )", "d"), AW("V", "( P +o n )", SHv("d"))))], G("d", "suc n"))
    r0 = p.st("ralrimiva", [g], "( ( ( n e. _om /\\ %s ) /\\ %s ) -> A. d e. %s %s )" % (PH("n"), H, D2, G("d", "suc n")))
    cbr = p.st("cbvralvw", [p.st("!cong", [], "( d = c -> ( %s <-> %s ) )" % (G("d", "suc n"), G("c", "suc n")))], "( A. d e. %s %s <-> A. c e. %s %s )" % (D2, G("d", "suc n"), D2, G("c", "suc n")))
    r = p.st("sylib", [r0, cbr], "( ( ( n e. _om /\\ %s ) /\\ %s ) -> A. c e. %s %s )" % (PH("n"), H, D2, G("c", "suc n")))
    st = p.st("ex", [p.st("ex", [r], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( Q e. _om -> %s )" % PH("Q"))
    cf = Ctx(p, (("V e. _V", "P e. _om", "Q e. _om"), "C e. %s" % D2))
    al = cf.st("mpd", [cf.st("jca", [cf.get("V e. _V"), cf.get("P e. _om")], H), cf.st("syl", [cf.get("Q e. _om"), fin], PH("Q"))], "A. c e. %s %s" % (D2, G("c", "Q")))
    rsp_at(p, cf, "c", "C", D2, lambda x: G(x, "Q"), al, cf.get("C e. %s" % D2))
    p.done()



# ------------------------------------------------------------------ spines of lifted / instantiated expressions
SPA = lambda x, m: "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (m, x)


def gen_ksptr(name, desc, TR, ctx_t, tr_app):
    p = P(name, desc)
    CTX = tstr(ctx_t)
    ITEM = lambda x, o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (TR(x), o, TR(x), o, TR("( %s KAg %s )" % (x, o)))
    CON = lambda x, m: "( A. o e. %s %s /\\ ( %s KSp %s ) = %s )" % (m, ITEM(x, "o"), TR(x), m, TR("( %s KSp %s )" % (x, m)))
    BOD = lambda x, m: "( %s -> %s )" % (SPA(x, m), CON(x, m))
    PH = lambda m: "( %s -> A. x e. KEx %s )" % (CTX, BOD("x", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "O")]
    # base
    c0 = Ctx(p, ((ctx_t, "x e. KEx"), SPA("x", "(/)")))
    xv = c0.st("elexd", [c0.get("x e. KEx")], "x e. _V")
    s1 = c0.st("a1i", [p.st("ksp0", [p.st("fvex", [], "%s e. _V" % TR("x"))], "( %s KSp (/) ) = %s" % (TR("x"), TR("x")))], "( %s KSp (/) ) = %s" % (TR("x"), TR("x")))
    s2 = c0.st("syl", [c0.st("a1i", [p.st("ksp0", [p.st("vex", [], "x e. _V")], "( x KSp (/) ) = x")], "( x KSp (/) ) = x"), p.st("!cong", [], "( ( x KSp (/) ) = x -> %s = %s )" % (TR("( x KSp (/) )"), TR("x")))],
               "%s = %s" % (TR("( x KSp (/) )"), TR("x")))
    b0 = c0.st("jca", [c0.st("a1i", [p.st("ral0", [], "A. o e. (/) %s" % ITEM("x", "o"))], "A. o e. (/) %s" % ITEM("x", "o")), c0.st("eqtr4d", [s1, s2], "( %s KSp (/) ) = %s" % (TR("x"), TR("( x KSp (/) )")))], CON("x", "(/)"))
    b1 = p.st("ex", [b0], "( ( %s /\\ x e. KEx ) -> %s )" % (CTX, BOD("x", "(/)")))
    base = p.st("ralrimiva", [b1], PH("(/)"))
    # step, through y
    cy_t = ((("n e. _om", PH("n")), ctx_t), "y e. KEx")
    c = Ctx(p, (cy_t, SPA("y", "suc n")))
    sn, sy, spa = c.get("n e. _om"), c.get("y e. KEx"), c.get(SPA("y", "suc n"))
    yv = c.st("elexd", [sy], "y e. _V")
    on = c.st("syl", [sn, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
    z = c.st("syl", [on, p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
    t0 = rsp_at(p, c, "o", "(/)", "suc n", lambda o: "( 1st ` ( y KSp %s ) ) = 3o" % o, spa, z)
    k0y = p.st("ksp0", [p.st("vex", [], "y e. _V")], "( y KSp (/) ) = y")
    t1, _ = rw(p, c, t0, "( 1st ` ( y KSp (/) ) ) = 3o", c.st("a1i", [k0y], "( y KSp (/) ) = y"), "( y KSp (/) )", "y")
    F, A = "( 1st ` ( 2nd ` y ) )", "( 2nd ` ( 2nd ` y ) )"
    Y3 = "<. 3o , <. %s , %s >. >." % (F, A)
    cj = c.st("sylc", [sy, t1, p.st("kex3", [], "( y e. KEx -> ( ( 1st ` y ) = 3o -> ( y = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (Y3, F, A))], "( y = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (Y3, F, A))
    yX, fK = c.st("simpld", [cj], "y = %s" % Y3), c.st("simprld", [cj], "%s e. KEx" % F)
    TA = "<. 3o , <. %s , %s >. >." % (TR(F), TR(A))
    ty = c.st("eqtrd", [c.st("syl", [yX, p.st("!cong", [], "( y = %s -> %s = %s )" % (Y3, TR("y"), TR(Y3)))], "%s = %s" % (TR("y"), TR(Y3))), tr_app(p, c, F, A, TA)], "%s = %s" % (TR("y"), TA))
    vF, vA = p.st("fvex", [], "%s e. _V" % TR(F)), p.st("fvex", [], "%s e. _V" % TR(A))
    v3 = p.st("elexi", [p.st("3on", [], "3o e. On")], "3o e. _V")
    o1 = p.st("op1st", [v3, p.st("opex", [], "<. %s , %s >. e. _V" % (TR(F), TR(A)))], "( 1st ` %s ) = 3o" % TA)
    o2 = p.st("op2nd", [v3, p.st("opex", [], "<. %s , %s >. e. _V" % (TR(F), TR(A)))], "( 2nd ` %s ) = <. %s , %s >." % (TA, TR(F), TR(A)))
    o21 = p.st("eqtri", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , %s >. )" % (TA, TR(F), TR(A))), p.st("op1st", [vF, vA], "( 1st ` <. %s , %s >. ) = %s" % (TR(F), TR(A), TR(F)))],
                    "( 1st ` ( 2nd ` %s ) ) = %s" % (TA, TR(F)))
    o22 = p.st("eqtri", [p.st("fveq2i", [o2], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` <. %s , %s >. )" % (TA, TR(F), TR(A))), p.st("op2nd", [vF, vA], "( 2nd ` <. %s , %s >. ) = %s" % (TR(F), TR(A), TR(A)))],
                    "( 2nd ` ( 2nd ` %s ) ) = %s" % (TA, TR(A)))
    tf = c.st("eqtrd", [c.st("fveq2d", [c.st("fveq2d", [ty], "( 2nd ` %s ) = ( 2nd ` %s )" % (TR("y"), TA))], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` ( 2nd ` %s ) )" % (TR("y"), TA)), c.st("a1i", [o21], "( 1st ` ( 2nd ` %s ) ) = %s" % (TA, TR(F)))],
              "( 1st ` ( 2nd ` %s ) ) = %s" % (TR("y"), TR(F)))
    # successor positions: ( y KSp suc i ) = ( F KSp i ) , ( TR(y) KSp suc i ) = ( TR(F) KSp i )
    def sucs(cc, i, il, chain):
        a = cc.st("syl", [il, p.st("kspsuc", [p.st("vex", [], "y e. _V")], "( %s e. _om -> ( y KSp suc %s ) = ( %s KSp %s ) )" % (i, i, F, i))], "( y KSp suc %s ) = ( %s KSp %s )" % (i, F, i))
        b0 = cc.st("syl", [il, p.st("kspsuc", [p.st("fvex", [], "%s e. _V" % TR("y"))], "( %s e. _om -> ( %s KSp suc %s ) = ( ( 1st ` ( 2nd ` %s ) ) KSp %s ) )" % (i, TR("y"), i, TR("y"), i))],
                   "( %s KSp suc %s ) = ( ( 1st ` ( 2nd ` %s ) ) KSp %s )" % (TR("y"), i, TR("y"), i))
        b1 = cc.st("syl", [up(p, tf, "( 1st ` ( 2nd ` %s ) ) = %s" % (TR("y"), TR(F)), chain), p.st("!cong", [], "( ( 1st ` ( 2nd ` %s ) ) = %s -> ( ( 1st ` ( 2nd ` %s ) ) KSp %s ) = ( %s KSp %s ) )" % (TR("y"), TR(F), TR("y"), i, TR(F), i))],
                   "( ( 1st ` ( 2nd ` %s ) ) KSp %s ) = ( %s KSp %s )" % (TR("y"), i, TR(F), i))
        return a, cc.st("eqtrd", [b0, b1], "( %s KSp suc %s ) = ( %s KSp %s )" % (TR("y"), i, TR(F), i))
    # F's spine hypothesis
    def fsp(c2):
        ch2 = [c.H, c2.H]
        an = c2.get("a e. n")
        ao = c2.st("syl2anc", [an, up(p, sn, "n e. _om", ch2), p.st("elnn", [], "( ( a e. n /\\ n e. _om ) -> a e. _om )")], "a e. _om")
        sa = c2.st("mpbid", [an, c2.st("syl", [up(p, on, "Ord n", ch2), p.st("ordsucelsuc", [], "( Ord n -> ( a e. n <-> suc a e. suc n ) )")], "( a e. n <-> suc a e. suc n )")], "suc a e. suc n")
        g0 = rsp_at(p, c2, "o", "suc a", "suc n", lambda o: "( 1st ` ( y KSp %s ) ) = 3o" % o, up(p, spa, SPA("y", "suc n"), ch2), sa)
        ya, _ = sucs(c2, "a", ao, ch2)
        g1, _ = rw(p, c2, g0, "( 1st ` ( y KSp suc a ) ) = 3o", ya, "( y KSp suc a )", "( %s KSp a )" % F)
        return g1
    fs = ral_intro(p, c, "o", "a", "n", lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (F, o), fsp)
    ih0 = c.st("mpd", [c.get(CTX), c.get(PH("n"))], "A. x e. KEx %s" % BOD("x", "n"))
    ih1 = rsp_at(p, c, "x", F, "KEx", lambda x: BOD(x, "n"), ih0, fK)
    ih = c.st("mpd", [fs, ih1], CON(F, "n"))
    ihi, ihs = c.st("simpld", [ih], "A. o e. n %s" % ITEM(F, "o")), c.st("simprd", [ih], "( %s KSp n ) = %s" % (TR(F), TR("( %s KSp n )" % F)))
    ya, tya = sucs(c, "n", sn, [c.H])
    sp1 = c.st("eqtrd", [tya, ihs], "( %s KSp suc n ) = %s" % (TR("y"), TR("( %s KSp n )" % F)))
    sp2 = c.st("syl", [ya, p.st("!cong", [], "( ( y KSp suc n ) = ( %s KSp n ) -> %s = %s )" % (F, TR("( y KSp suc n )"), TR("( %s KSp n )" % F)))], "%s = %s" % (TR("( y KSp suc n )"), TR("( %s KSp n )" % F)))
    spn = c.st("eqtr4d", [sp1, sp2], "( %s KSp suc n ) = %s" % (TR("y"), TR("( y KSp suc n )")))
    KAGV = lambda E, M: p.st("kagval", [], "( ( %s e. _V /\\ %s e. _om ) -> ( %s KAg %s ) = ( 2nd ` ( 2nd ` ( %s KSp %s ) ) ) )" % (E, M, E, M, E, M))

    def items(c2):
        ch2 = [c.H, c2.H]
        an = c2.get("a e. suc n")
        sno = c2.st("syl", [up(p, sn, "n e. _om", ch2), p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")
        ao = c2.st("syl2anc", [an, sno, p.st("elnn", [], "( ( a e. suc n /\\ suc n e. _om ) -> a e. _om )")], "a e. _om")
        G = ITEM("y", "a")
        # a = (/)
        c3 = Ctx(p, (c2.t, "a = (/)"))
        ch3 = ch2 + [c3.H]
        a0 = c3.get("a = (/)")
        tyu = up(p, ty, "%s = %s" % (TR("y"), TA), ch3)
        s0t = c3.st("a1i", [p.st("ksp0", [p.st("fvex", [], "%s e. _V" % TR("y"))], "( %s KSp (/) ) = %s" % (TR("y"), TR("y")))], "( %s KSp (/) ) = %s" % (TR("y"), TR("y")))
        q1 = c3.st("eqtrd", [c3.st("eqtrd", [c3.st("fveq2d", [c3.st("oveq2d", [a0], "( %s KSp a ) = ( %s KSp (/) )" % (TR("y"), TR("y")))], "( 1st ` ( %s KSp a ) ) = ( 1st ` ( %s KSp (/) ) )" % (TR("y"), TR("y"))),
                                             c3.st("fveq2d", [c3.st("eqtrd", [s0t, tyu], "( %s KSp (/) ) = %s" % (TR("y"), TA))], "( 1st ` ( %s KSp (/) ) ) = ( 1st ` %s )" % (TR("y"), TA))],
                                   "( 1st ` ( %s KSp a ) ) = ( 1st ` %s )" % (TR("y"), TA)), c3.st("a1i", [o1], "( 1st ` %s ) = 3o" % TA)], "( 1st ` ( %s KSp a ) ) = 3o" % TR("y"))
        ag1 = c3.st("syl2anc", [c3.st("a1i", [p.st("fvex", [], "%s e. _V" % TR("y"))], "%s e. _V" % TR("y")), c3.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), KAGV(TR("y"), "(/)")],
                    "( %s KAg (/) ) = ( 2nd ` ( 2nd ` ( %s KSp (/) ) ) )" % (TR("y"), TR("y")))
        ag2 = c3.st("eqtrd", [ag1, c3.st("fveq2d", [c3.st("fveq2d", [c3.st("eqtrd", [s0t, tyu], "( %s KSp (/) ) = %s" % (TR("y"), TA))], "( 2nd ` ( %s KSp (/) ) ) = ( 2nd ` %s )" % (TR("y"), TA))],
                                               "( 2nd ` ( 2nd ` ( %s KSp (/) ) ) ) = ( 2nd ` ( 2nd ` %s ) )" % (TR("y"), TA))], "( %s KAg (/) ) = ( 2nd ` ( 2nd ` %s ) )" % (TR("y"), TA))
        ag3 = c3.st("eqtrd", [ag2, c3.st("a1i", [o22], "( 2nd ` ( 2nd ` %s ) ) = %s" % (TA, TR(A)))], "( %s KAg (/) ) = %s" % (TR("y"), TR(A)))
        yg1 = c3.st("syl2anc", [up(p, yv, "y e. _V", ch3), c3.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), KAGV("y", "(/)")], "( y KAg (/) ) = ( 2nd ` ( 2nd ` ( y KSp (/) ) ) )")
        yg2 = c3.st("eqtrd", [yg1, c3.st("fveq2d", [c3.st("fveq2d", [c3.st("a1i", [k0y], "( y KSp (/) ) = y")], "( 2nd ` ( y KSp (/) ) ) = ( 2nd ` y )")], "( 2nd ` ( 2nd ` ( y KSp (/) ) ) ) = %s" % A)], "( y KAg (/) ) = %s" % A)
        tg = c3.st("syl", [yg2, p.st("!cong", [], "( ( y KAg (/) ) = %s -> %s = %s )" % (A, TR("( y KAg (/) )"), TR(A)))], "%s = %s" % (TR("( y KAg (/) )"), TR(A)))
        q2 = c3.st("eqtr4d", [ag3, tg], "( %s KAg (/) ) = %s" % (TR("y"), TR("( y KAg (/) )")))
        q2a, _ = rw(p, c3, q2, "( %s KAg (/) ) = %s" % (TR("y"), TR("( y KAg (/) )")), c3.st("eqcomd", [a0], "(/) = a"), "(/)", "a")
        g0 = c3.st("jca", [q1, q2a], G)
        # a = suc i
        c4 = Ctx(p, (c2.t, "-. a = (/)"))
        ex = c4.st("syl2anc", [up(p, ao, "a e. _om", [c2.H, c4.H]), c4.st("neqned", [c4.get("-. a = (/)")], "a =/= (/)"), p.st("nnsuc", [], "( ( a e. _om /\\ a =/= (/) ) -> E. i e. _om a = suc i )")], "E. i e. _om a = suc i")
        c4b = Ctx(p, (c4.t, "i e. _om"))
        c5 = Ctx(p, (c4b.t, "a = suc i"))
        ch5 = ch2 + [c4.H, c4b.H, c5.H]
        io, ai = c5.get("i e. _om"), c5.get("a = suc i")
        sin = c5.st("eqeltrrd", [ai, up(p, an, "a e. suc n", ch5[1:])], "suc i e. suc n")
        inn = c5.st("mpbird", [sin, c5.st("syl", [up(p, on, "Ord n", ch5), p.st("ordsucelsuc", [], "( Ord n -> ( i e. n <-> suc i e. suc n ) )")], "( i e. n <-> suc i e. suc n )")], "i e. n")
        it = rsp_at(p, c5, "o", "i", "n", lambda o: ITEM(F, o), up(p, ihi, "A. o e. n %s" % ITEM(F, "o"), ch5), inn)
        yi, tyi = sucs(c5, "i", io, ch5)
        w1 = c5.st("eqtrd", [c5.st("fveq2d", [tyi], "( 1st ` ( %s KSp suc i ) ) = ( 1st ` ( %s KSp i ) )" % (TR("y"), TR(F))), c5.st("simpld", [it], "( 1st ` ( %s KSp i ) ) = 3o" % TR(F))], "( 1st ` ( %s KSp suc i ) ) = 3o" % TR("y"))
        sio = c5.st("syl", [io, p.st("peano2", [], "( i e. _om -> suc i e. _om )")], "suc i e. _om")
        z1 = c5.st("syl2anc", [c5.st("a1i", [p.st("fvex", [], "%s e. _V" % TR("y"))], "%s e. _V" % TR("y")), sio, KAGV(TR("y"), "suc i")], "( %s KAg suc i ) = ( 2nd ` ( 2nd ` ( %s KSp suc i ) ) )" % (TR("y"), TR("y")))
        z2 = c5.st("syl2anc", [c5.st("a1i", [p.st("fvex", [], "%s e. _V" % TR(F))], "%s e. _V" % TR(F)), io, KAGV(TR(F), "i")], "( %s KAg i ) = ( 2nd ` ( 2nd ` ( %s KSp i ) ) )" % (TR(F), TR(F)))
        z3 = c5.st("eqtr4d", [c5.st("eqtrd", [z1, c5.st("fveq2d", [c5.st("fveq2d", [tyi], "( 2nd ` ( %s KSp suc i ) ) = ( 2nd ` ( %s KSp i ) )" % (TR("y"), TR(F)))], "( 2nd ` ( 2nd ` ( %s KSp suc i ) ) ) = ( 2nd ` ( 2nd ` ( %s KSp i ) ) )" % (TR("y"), TR(F)))],
                                       "( %s KAg suc i ) = ( 2nd ` ( 2nd ` ( %s KSp i ) ) )" % (TR("y"), TR(F))), z2], "( %s KAg suc i ) = ( %s KAg i )" % (TR("y"), TR(F)))
        z4 = c5.st("eqtrd", [z3, c5.st("simprd", [it], "( %s KAg i ) = %s" % (TR(F), TR("( %s KAg i )" % F)))], "( %s KAg suc i ) = %s" % (TR("y"), TR("( %s KAg i )" % F)))
        u1 = c5.st("syl2anc", [up(p, yv, "y e. _V", ch5), sio, KAGV("y", "suc i")], "( y KAg suc i ) = ( 2nd ` ( 2nd ` ( y KSp suc i ) ) )")
        u2 = c5.st("syl2anc", [c5.st("a1i", [p.st("fvex", [], "%s e. _V" % F)], "%s e. _V" % F), io, KAGV(F, "i")], "( %s KAg i ) = ( 2nd ` ( 2nd ` ( %s KSp i ) ) )" % (F, F))
        u3 = c5.st("eqtr4d", [c5.st("eqtrd", [u1, c5.st("fveq2d", [c5.st("fveq2d", [yi], "( 2nd ` ( y KSp suc i ) ) = ( 2nd ` ( %s KSp i ) )" % F)], "( 2nd ` ( 2nd ` ( y KSp suc i ) ) ) = ( 2nd ` ( 2nd ` ( %s KSp i ) ) )" % F)],
                                       "( y KAg suc i ) = ( 2nd ` ( 2nd ` ( %s KSp i ) ) )" % F), u2], "( y KAg suc i ) = ( %s KAg i )" % F)
        u4 = c5.st("syl", [u3, p.st("!cong", [], "( ( y KAg suc i ) = ( %s KAg i ) -> %s = %s )" % (F, TR("( y KAg suc i )"), TR("( %s KAg i )" % F)))], "%s = %s" % (TR("( y KAg suc i )"), TR("( %s KAg i )" % F)))
        z5 = c5.st("eqtr4d", [z4, u4], "( %s KAg suc i ) = %s" % (TR("y"), TR("( y KAg suc i )")))
        gs = c5.st("jca", [w1, z5], ITEM("y", "suc i"))
        gs2, _ = rw(p, c5, gs, ITEM("y", "suc i"), c5.st("eqcomd", [ai], "suc i = a"), "suc i", "a")
        r = p.st("rexlimdva", [p.st("ex", [gs2], "( %s -> ( a = suc i -> %s ) )" % (c4b.H, G))], "( %s -> ( E. i e. _om a = suc i -> %s ) )" % (c4.H, G))
        g1 = c4.st("mpd", [ex, r], G)
        return p.st("pm2.61dan", [g0, g1], "( %s -> %s )" % (c2.H, G))
    its = ral_intro(p, c, "o", "a", "suc n", lambda o: ITEM("y", o), items)
    con = c.st("jca", [its, spn], CON("y", "suc n"))
    s1 = p.st("ex", [con], "( %s -> %s )" % (tstr(cy_t), BOD("y", "suc n")))
    s2 = p.st("ralrimiva", [s1], "( %s -> A. y e. KEx %s )" % (tstr(cy_t[0]), BOD("y", "suc n")))
    cbv = p.st("cbvralvw", [p.st("!cong", [], "( y = x -> ( %s <-> %s ) )" % (BOD("y", "suc n"), BOD("x", "suc n")))], "( A. y e. KEx %s <-> A. x e. KEx %s )" % (BOD("y", "suc n"), BOD("x", "suc n")))
    s3 = p.st("sylib", [s2, cbv], "( %s -> A. x e. KEx %s )" % (tstr(cy_t[0]), BOD("x", "suc n")))
    s4 = p.st("ex", [s3], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    st = p.st("ex", [s4], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( O e. _om -> %s )" % PH("O"))
    cf = Ctx(p, (ctx_t, ("X e. KEx", "O e. _om", SPA("X", "O"))))
    al = cf.st("mpd", [cf.get(CTX), cf.st("syl", [cf.get("O e. _om"), fin], PH("O"))], "A. x e. KEx %s" % BOD("x", "O"))
    b = rsp_at(p, cf, "x", "X", "KEx", lambda x: BOD(x, "O"), al, cf.get("X e. KEx"))
    cf.st("mpd", [cf.get(SPA("X", "O")), b], CON("X", "O"))
    p.done()


def gen_kspls():
    TR = lambda x: LIFT(x, "L", "C")

    def tr_app(p, c, F, A, TA):
        return c.st("syl2anc", [c.get("L e. _om"), c.get("C e. _om"), p.st("kliftap", [p.st("fvex", [], "%s e. _V" % F), p.st("fvex", [], "%s e. _V" % A)], "( ( L e. _om /\\ C e. _om ) -> %s = %s )" % (TR("<. 3o , <. %s , %s >. >." % (F, A)), TA))],
                    "%s = %s" % (TR("<. 3o , <. %s , %s >. >." % (F, A)), TA))
    gen_ksptr("kspls", "The application spine of a lifted expression.", TR, ("L e. _om", "C e. _om"), tr_app)


def gen_kspis():
    TR = lambda x: INSL(x, "U")

    def tr_app(p, c, F, A, TA):
        uL = c.st("syl", [c.get("U e. %s" % UL), p.st("sseli", [p.st("kulvmap", [], "%s C_ ( LW ^m _om )" % UL)], "( U e. %s -> U e. ( LW ^m _om ) )" % UL)], "U e. ( LW ^m _om )")
        return c.st("syl", [uL, p.st("kinslav", [p.st("fvex", [], "%s e. _V" % F), p.st("fvex", [], "%s e. _V" % A)], "( U e. ( LW ^m _om ) -> %s = %s )" % (TR("<. 3o , <. %s , %s >. >." % (F, A)), TA))],
                    "%s = %s" % (TR("<. 3o , <. %s , %s >. >." % (F, A)), TA))
    gen_ksptr("kspis", "The application spine of an expression with instantiated level parameters.", TR, "U e. %s" % UL, tr_app)



# ------------------------------------------------------------------ KRs at zero, closure, value
def gen_krs0():
    F, dom, val = "KRs", "LW", "X"
    PH = lambda w: "( ( %s ` %s ) ` <. (/) , X >. ) = %s" % (F, w, val)
    ka = "X e. %s" % dom

    def case(p, c, w, hs):
        t = tag_of(w)
        lem = "%s%sp" % (F.lower(), SUFT[t])
        alt = "<. 3o , <. ( ( KRs ` a ) ` <. U. (/) , X >. ) , b >. >." if t == "3o" else "(/)"
        stmt = "( ( (/) e. _om /\\ X e. %s ) -> ( ( %s ` %s ) ` <. (/) , X >. ) = if ( (/) = (/) , %s , %s ) )" % (dom, F, w, val, alt)
        e = p.st(lem, hs, stmt)
        z = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
        e2 = c.st("syl2anc", [z, c.get(ka), e], "( ( %s ` %s ) ` <. (/) , X >. ) = if ( (/) = (/) , %s , %s )" % (F, w, val, alt))
        i = p.st("iftrue", [], "( (/) = (/) -> if ( (/) = (/) , %s , %s ) = %s )" % (val, alt, val))
        i2 = p.st("ax-mp", [p.st("eqid", [], "(/) = (/)"), i], "if ( (/) = (/) , %s , %s ) = %s" % (val, alt, val))
        return c.st("eqtrdi", [e2, i2], PH(w))
    p, r = cases("krs0", "Replacing the head of an application spine after no arguments gives the replacement.", ka, PH, case)
    p.done()


RS = lambda e, n, h: "( ( KRs ` %s ) ` <. %s , %s >. )" % (e, n, h)
ARGSw = lambda b, r: "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (b, KI("( %s KAg w )" % b, W("S", r, "T")))


def gen_kirs():
    """value and closure of a spine with replaced head"""
    p = P("kirs", "An application spine whose head (after ` Q ` arguments) is replaced by ` H ` is an expression, with the value of ` H ` applied to the values of the ` Q ` arguments.")
    CTX_t = (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), "H e. KEx")
    CTX = tstr(CTX_t)
    CON = lambda x, m: "( %s e. KEx /\\ %s = %s )" % (RS(x, m, "H"), KI(RS(x, m, "H"), W("S", "R", "T")), AW(KI("H", W("S", "R", "T")), m, ARGSw(x, "R")))
    BOD = lambda x, m: "( %s -> %s )" % (SPA(x, m), CON(x, m))
    PH = lambda m: "( %s -> A. x e. KEx %s )" % (CTX, BOD("x", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "Q")]
    WR = W("S", "R", "T")
    # base
    c0 = Ctx(p, ((CTX_t, "x e. KEx"), SPA("x", "(/)")))
    hL = c0.st("syl", [c0.get("H e. KEx"), p.st("sseli", [p.st("kexss", [], "KEx C_ LW")], "( H e. KEx -> H e. LW )")], "H e. LW")
    r0 = c0.st("syl2anc", [hL, c0.get("x e. KEx"), p.st("krs0", [], "( ( H e. LW /\\ x e. KEx ) -> %s = H )" % RS("x", "(/)", "H"))], "%s = H" % RS("x", "(/)", "H"))
    ad = args_d2_w(p, c0, "x", "R", c0.get("R e. %s" % D2))
    a0 = c0.st("syl2anc", [c0.st("a1i", [p.st("fvex", [], "%s e. _V" % KI("H", WR))], "%s e. _V" % KI("H", WR)), ad,
                           p.st("kaw0", [], "( ( %s e. _V /\\ %s e. %s ) -> %s = %s )" % (KI("H", WR), ARGSw("x", "R"), D2, AW(KI("H", WR), "(/)", ARGSw("x", "R")), KI("H", WR)))],
               "%s = %s" % (AW(KI("H", WR), "(/)", ARGSw("x", "R")), KI("H", WR)))
    v0 = c0.st("eqtr4d", [c0.st("fveq1d", [c0.st("fveq2d", [r0], "( KI ` %s ) = ( KI ` H )" % RS("x", "(/)", "H"))], "%s = %s" % (KI(RS("x", "(/)", "H"), WR), KI("H", WR))), a0], "%s = %s" % (KI(RS("x", "(/)", "H"), WR), AW(KI("H", WR), "(/)", ARGSw("x", "R"))))
    b0 = c0.st("jca", [c0.st("eqeltrd", [r0, c0.get("H e. KEx")], "%s e. KEx" % RS("x", "(/)", "H")), v0], CON("x", "(/)"))
    base = p.st("ralrimiva", [p.st("ex", [b0], "( ( %s /\\ x e. KEx ) -> %s )" % (CTX, BOD("x", "(/)")))], PH("(/)"))
    # step through y
    cy_t = ((("n e. _om", PH("n")), CTX_t), "y e. KEx")
    c = Ctx(p, (cy_t, SPA("y", "suc n")))
    sn, sy, spa = c.get("n e. _om"), c.get("y e. KEx"), c.get(SPA("y", "suc n"))
    on = c.st("syl", [sn, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
    z = c.st("syl", [on, p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
    t0 = rsp_at(p, c, "o", "(/)", "suc n", lambda o: "( 1st ` ( y KSp %s ) ) = 3o" % o, spa, z)
    k0y = p.st("ksp0", [p.st("vex", [], "y e. _V")], "( y KSp (/) ) = y")
    t1, _ = rw(p, c, t0, "( 1st ` ( y KSp (/) ) ) = 3o", c.st("a1i", [k0y], "( y KSp (/) ) = y"), "( y KSp (/) )", "y")
    F, A = "( 1st ` ( 2nd ` y ) )", "( 2nd ` ( 2nd ` y ) )"
    Y3 = "<. 3o , <. %s , %s >. >." % (F, A)
    cj = c.st("sylc", [c.get("y e. KEx"), t1, p.st("kex3", [], "( y e. KEx -> ( ( 1st ` y ) = 3o -> ( y = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (Y3, F, A))], "( y = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (Y3, F, A))
    yX, fK, aK = c.st("simpld", [cj], "y = %s" % Y3), c.st("simprld", [cj], "%s e. KEx" % F), c.st("simprrd", [cj], "%s e. KEx" % A)
    hL = c.st("syl", [c.get("H e. KEx"), p.st("sseli", [p.st("kexss", [], "KEx C_ LW")], "( H e. KEx -> H e. LW )")], "H e. LW")
    sno = c.st("syl", [sn, p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")
    RSn = RS(F, "n", "H")
    NODE = "<. 3o , <. %s , %s >. >." % (RSn, A)
    r1 = c.st("syl", [yX, p.st("!cong", [], "( y = %s -> %s = %s )" % (Y3, RS("y", "suc n", "H"), RS(Y3, "suc n", "H")))], "%s = %s" % (RS("y", "suc n", "H"), RS(Y3, "suc n", "H")))
    IFT = "if ( suc n = (/) , H , <. 3o , <. %s , %s >. >. )" % (RS(F, "U. suc n", "H"), A)
    r2 = c.st("syl2anc", [sno, hL, p.st("krsap", [p.st("fvex", [], "%s e. _V" % F), p.st("fvex", [], "%s e. _V" % A)], "( ( suc n e. _om /\\ H e. LW ) -> %s = %s )" % (RS(Y3, "suc n", "H"), IFT))], "%s = %s" % (RS(Y3, "suc n", "H"), IFT))
    r3 = c.st("a1i", [p.st("ifnefalse", [], "( suc n =/= (/) -> %s = <. 3o , <. %s , %s >. >. )" % (IFT, RS(F, "U. suc n", "H"), A))], "( suc n =/= (/) -> %s = <. 3o , <. %s , %s >. >. )" % (IFT, RS(F, "U. suc n", "H"), A))
    r3b = c.st("mpi", [r3, p.st("nsuceq0", [], "suc n =/= (/)")], "%s = <. 3o , <. %s , %s >. >." % (IFT, RS(F, "U. suc n", "H"), A))
    un = c.st("syl", [on, p.st("ordunisuc", [], "( Ord n -> U. suc n = n )")], "U. suc n = n")
    r4 = c.st("syl", [un, p.st("!cong", [], "( U. suc n = n -> <. 3o , <. %s , %s >. >. = %s )" % (RS(F, "U. suc n", "H"), A, NODE))], "<. 3o , <. %s , %s >. >. = %s" % (RS(F, "U. suc n", "H"), A, NODE))
    rr = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [r1, r2], "%s = %s" % (RS("y", "suc n", "H"), IFT)), r3b], "%s = <. 3o , <. %s , %s >. >." % (RS("y", "suc n", "H"), RS(F, "U. suc n", "H"), A)), r4],
               "%s = %s" % (RS("y", "suc n", "H"), NODE))
    # F's spine
    def fsp(c2):
        ch2 = [c.H, c2.H]
        an = c2.get("a e. n")
        ao = c2.st("syl2anc", [an, up(p, sn, "n e. _om", ch2), p.st("elnn", [], "( ( a e. n /\\ n e. _om ) -> a e. _om )")], "a e. _om")
        sa = c2.st("mpbid", [an, c2.st("syl", [up(p, on, "Ord n", ch2), p.st("ordsucelsuc", [], "( Ord n -> ( a e. n <-> suc a e. suc n ) )")], "( a e. n <-> suc a e. suc n )")], "suc a e. suc n")
        g0 = rsp_at(p, c2, "o", "suc a", "suc n", lambda o: "( 1st ` ( y KSp %s ) ) = 3o" % o, up(p, spa, SPA("y", "suc n"), ch2), sa)
        ya = c2.st("syl", [ao, p.st("kspsuc", [p.st("vex", [], "y e. _V")], "( a e. _om -> ( y KSp suc a ) = ( %s KSp a ) )" % F)], "( y KSp suc a ) = ( %s KSp a )" % F)
        g1, _ = rw(p, c2, g0, "( 1st ` ( y KSp suc a ) ) = 3o", ya, "( y KSp suc a )", "( %s KSp a )" % F)
        return g1
    fs = ral_intro(p, c, "o", "a", "n", lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (F, o), fsp)
    ih0 = c.st("mpd", [c.get(CTX), c.get(PH("n"))], "A. x e. KEx %s" % BOD("x", "n"))
    ih1 = rsp_at(p, c, "x", F, "KEx", lambda x: BOD(x, "n"), ih0, fK)
    ih = c.st("mpd", [fs, ih1], CON(F, "n"))
    ihK, ihV = c.st("simpld", [ih], "%s e. KEx" % RSn), c.st("simprd", [ih], "%s = %s" % (KI(RSn, WR), AW(KI("H", WR), "n", ARGSw(F, "R"))))
    exK = c.st("eqeltrd", [rr, c.st("simp1d", [c.st("syl2anc", [ihK, aK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> ( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx ) )" % (RSn, A, NODE, RSn, A, RSn, A))],
                                                                       "( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (NODE, RSn, A, RSn, A))], "%s e. KEx" % NODE)], "%s e. KEx" % RS("y", "suc n", "H"))
    srt = c.get("( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3))
    v1 = c.st("eqtrd", [c.st("fveq1d", [c.st("fveq2d", [rr], "( KI ` %s ) = ( KI ` %s )" % (RS("y", "suc n", "H"), NODE))], "%s = %s" % (KI(RS("y", "suc n", "H"), WR), KI(NODE, WR))),
                        c.st("syl", [srt, p.st("kiat", [p.st("fvex", [], "%s e. _V" % RSn), p.st("fvex", [], "%s e. _V" % A)], "( ( S e. %s /\\ R e. %s /\\ T e. %s ) -> %s = ( %s \" { %s } ) )" % (D1, D2, D3, KI(NODE, WR), KI(RSn, WR), KI(A, WR)))],
                             "%s = ( %s \" { %s } )" % (KI(NODE, WR), KI(RSn, WR), KI(A, WR)))], "%s = ( %s \" { %s } )" % (KI(RS("y", "suc n", "H"), WR), KI(RSn, WR), KI(A, WR)))
    v2 = c.st("imaeq1d", [ihV], "( %s \" { %s } ) = ( %s \" { %s } )" % (KI(RSn, WR), KI(A, WR), AW(KI("H", WR), "n", ARGSw(F, "R")), KI(A, WR)))
    # the arguments of y : position (/) is A , position suc v is F's position v
    ady = args_d2_w(p, c, "y", "R", c.get("R e. %s" % D2))
    kw = c.st("syl3anc", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KI("H", WR))], "%s e. _V" % KI("H", WR)), sn, ady,
                          p.st("kawsnoc", [], "( ( %s e. _V /\\ n e. _om /\\ %s e. %s ) -> %s = ( %s \" { ( %s ` (/) ) } ) )" % (KI("H", WR), ARGSw("y", "R"), D2, AW(KI("H", WR), "suc n", ARGSw("y", "R")), AW(KI("H", WR), "n", SHv(ARGSw("y", "R"))), ARGSw("y", "R")))],
              "%s = ( %s \" { ( %s ` (/) ) } )" % (AW(KI("H", WR), "suc n", ARGSw("y", "R")), AW(KI("H", WR), "n", SHv(ARGSw("y", "R"))), ARGSw("y", "R")))
    ITy = lambda o: "if ( ( y KAg %s ) e. KEx , %s , (/) )" % (o, KI("( y KAg %s )" % o, WR))
    KAGV = lambda E, M: p.st("kagval", [], "( ( %s e. _V /\\ %s e. _om ) -> ( %s KAg %s ) = ( 2nd ` ( 2nd ` ( %s KSp %s ) ) ) )" % (E, M, E, M, E, M))
    yg = c.st("eqtrd", [c.st("syl2anc", [c.st("elexd", [sy], "y e. _V"), c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), KAGV("y", "(/)")], "( y KAg (/) ) = ( 2nd ` ( 2nd ` ( y KSp (/) ) ) )"),
                        c.st("fveq2d", [c.st("fveq2d", [c.st("a1i", [k0y], "( y KSp (/) ) = y")], "( 2nd ` ( y KSp (/) ) ) = ( 2nd ` y )")], "( 2nd ` ( 2nd ` ( y KSp (/) ) ) ) = %s" % A)], "( y KAg (/) ) = %s" % A)
    ag0 = c.st("syl", [c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"),
                       p.st("fvmpt", [p.st("!cong", [], "( w = (/) -> %s = %s )" % (ITy("w"), ITy("(/)"))), p.st("eqid", [], "%s = %s" % (ARGSw("y", "R"), ARGSw("y", "R"))), p.st("ifex", [p.st("fvex", [], "%s e. _V" % KI("( y KAg (/) )", WR)), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITy("(/)"))],
                            "( (/) e. _om -> ( %s ` (/) ) = %s )" % (ARGSw("y", "R"), ITy("(/)")))], "( %s ` (/) ) = %s" % (ARGSw("y", "R"), ITy("(/)")))
    ag1 = c.st("eqtrd", [ag0, c.st("iftrued", [c.st("eqeltrd", [yg, aK], "( y KAg (/) ) e. KEx")], "%s = %s" % (ITy("(/)"), KI("( y KAg (/) )", WR)))], "( %s ` (/) ) = %s" % (ARGSw("y", "R"), KI("( y KAg (/) )", WR)))
    ag2 = c.st("eqtrd", [ag1, c.st("fveq1d", [c.st("fveq2d", [yg], "( KI ` ( y KAg (/) ) ) = ( KI ` %s )" % A)], "%s = %s" % (KI("( y KAg (/) )", WR), KI(A, WR)))], "( %s ` (/) ) = %s" % (ARGSw("y", "R"), KI(A, WR)))
    # shifted arguments
    cv = Ctx(p, (c.t, "v e. _om"))
    chv = [c.H, cv.H]
    vo = cv.get("v e. _om")
    svo = cv.st("syl", [vo, p.st("peano2", [], "( v e. _om -> suc v e. _om )")], "suc v e. _om")
    yv2 = cv.st("eqtrd", [cv.st("syl2anc", [cv.st("a1i", [p.st("vex", [], "y e. _V")], "y e. _V"), svo, KAGV("y", "suc v")], "( y KAg suc v ) = ( 2nd ` ( 2nd ` ( y KSp suc v ) ) )"),
                          cv.st("fveq2d", [cv.st("fveq2d", [cv.st("syl", [vo, p.st("kspsuc", [p.st("vex", [], "y e. _V")], "( v e. _om -> ( y KSp suc v ) = ( %s KSp v ) )" % F)], "( y KSp suc v ) = ( %s KSp v )" % F)],
                                                 "( 2nd ` ( y KSp suc v ) ) = ( 2nd ` ( %s KSp v ) )" % F)], "( 2nd ` ( 2nd ` ( y KSp suc v ) ) ) = ( 2nd ` ( 2nd ` ( %s KSp v ) ) )" % F)],
                "( y KAg suc v ) = ( 2nd ` ( 2nd ` ( %s KSp v ) ) )" % F)
    fv2 = cv.st("syl2anc", [cv.st("a1i", [p.st("fvex", [], "%s e. _V" % F)], "%s e. _V" % F), vo, KAGV(F, "v")], "( %s KAg v ) = ( 2nd ` ( 2nd ` ( %s KSp v ) ) )" % (F, F))
    yfv = cv.st("eqtr4d", [yv2, fv2], "( y KAg suc v ) = ( %s KAg v )" % F)
    ITF = lambda o: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (F, o, KI("( %s KAg %s )" % (F, o), WR))
    s1 = cv.st("syl", [svo, p.st("fvmpt", [p.st("!cong", [], "( w = suc v -> %s = %s )" % (ITy("w"), ITy("suc v"))), p.st("eqid", [], "%s = %s" % (ARGSw("y", "R"), ARGSw("y", "R"))),
                                           p.st("ifex", [p.st("fvex", [], "%s e. _V" % KI("( y KAg suc v )", WR)), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITy("suc v"))],
                                    "( suc v e. _om -> ( %s ` suc v ) = %s )" % (ARGSw("y", "R"), ITy("suc v")))], "( %s ` suc v ) = %s" % (ARGSw("y", "R"), ITy("suc v")))
    s2 = cv.st("syl", [yfv, p.st("!cong", [], "( ( y KAg suc v ) = ( %s KAg v ) -> %s = %s )" % (F, ITy("suc v"), ITF("v")))], "%s = %s" % (ITy("suc v"), ITF("v")))
    s3 = cv.st("syl", [vo, p.st("fvmpt", [p.st("!cong", [], "( w = v -> %s = %s )" % (ITF("w"), ITF("v"))), p.st("eqid", [], "%s = %s" % (ARGSw(F, "R"), ARGSw(F, "R"))),
                                          p.st("ifex", [p.st("fvex", [], "%s e. _V" % KI("( %s KAg v )" % F, WR)), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITF("v"))],
                                   "( v e. _om -> ( %s ` v ) = %s )" % (ARGSw(F, "R"), ITF("v")))], "( %s ` v ) = %s" % (ARGSw(F, "R"), ITF("v")))
    s4 = cv.st("eqtr4d", [cv.st("eqtrd", [s1, s2], "( %s ` suc v ) = %s" % (ARGSw("y", "R"), ITF("v"))), s3], "( %s ` suc v ) = ( %s ` v )" % (ARGSw("y", "R"), ARGSw(F, "R")))
    sm = p.st("mpteq2dva", [s4], "( %s -> %s = ( v e. _om |-> ( %s ` v ) ) )" % (c.H, SHv(ARGSw("y", "R")), ARGSw(F, "R")))
    adF = args_d2_w(p, c, F, "R", c.get("R e. %s" % D2))
    sf = c.st("feqmptd", [c.st("syl", [adF, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (ARGSw(F, "R"), D2, ARGSw(F, "R")))], "%s : _om --> LW" % ARGSw(F, "R"))], "%s = ( v e. _om |-> ( %s ` v ) )" % (ARGSw(F, "R"), ARGSw(F, "R")))
    shf = c.st("eqtr4d", [sm, sf], "%s = %s" % (SHv(ARGSw("y", "R")), ARGSw(F, "R")))
    kw2 = c.st("syl", [shf, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SHv(ARGSw("y", "R")), ARGSw(F, "R"), AW(KI("H", WR), "n", SHv(ARGSw("y", "R"))), AW(KI("H", WR), "n", ARGSw(F, "R"))))],
               "%s = %s" % (AW(KI("H", WR), "n", SHv(ARGSw("y", "R"))), AW(KI("H", WR), "n", ARGSw(F, "R"))))
    kw3 = c.st("eqtrd", [kw, c.st("imaeq1d", [kw2], "( %s \" { ( %s ` (/) ) } ) = ( %s \" { ( %s ` (/) ) } )" % (AW(KI("H", WR), "n", SHv(ARGSw("y", "R"))), ARGSw("y", "R"), AW(KI("H", WR), "n", ARGSw(F, "R")), ARGSw("y", "R")))],
               "%s = ( %s \" { ( %s ` (/) ) } )" % (AW(KI("H", WR), "suc n", ARGSw("y", "R")), AW(KI("H", WR), "n", ARGSw(F, "R")), ARGSw("y", "R")))
    kw4 = c.st("eqtrd", [kw3, c.st("imaeq2d", [c.st("sneqd", [ag2], "{ ( %s ` (/) ) } = { %s }" % (ARGSw("y", "R"), KI(A, WR)))], "( %s \" { ( %s ` (/) ) } ) = ( %s \" { %s } )" % (AW(KI("H", WR), "n", ARGSw(F, "R")), ARGSw("y", "R"), AW(KI("H", WR), "n", ARGSw(F, "R")), KI(A, WR)))],
               "%s = ( %s \" { %s } )" % (AW(KI("H", WR), "suc n", ARGSw("y", "R")), AW(KI("H", WR), "n", ARGSw(F, "R")), KI(A, WR)))
    vv = c.st("eqtr4d", [c.st("eqtrd", [v1, v2], "%s = ( %s \" { %s } )" % (KI(RS("y", "suc n", "H"), WR), AW(KI("H", WR), "n", ARGSw(F, "R")), KI(A, WR))), kw4],
              "%s = %s" % (KI(RS("y", "suc n", "H"), WR), AW(KI("H", WR), "suc n", ARGSw("y", "R"))))
    con = c.st("jca", [exK, vv], CON("y", "suc n"))
    s1 = p.st("ex", [con], "( %s -> %s )" % (tstr(cy_t), BOD("y", "suc n")))
    s2 = p.st("ralrimiva", [s1], "( %s -> A. y e. KEx %s )" % (tstr(cy_t[0]), BOD("y", "suc n")))
    cbv = p.st("cbvralvw", [p.st("!cong", [], "( y = x -> ( %s <-> %s ) )" % (BOD("y", "suc n"), BOD("x", "suc n")))], "( A. y e. KEx %s <-> A. x e. KEx %s )" % (BOD("y", "suc n"), BOD("x", "suc n")))
    s3 = p.st("sylib", [s2, cbv], "( %s -> A. x e. KEx %s )" % (tstr(cy_t[0]), BOD("x", "suc n")))
    s4 = p.st("ex", [s3], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    st = p.st("ex", [s4], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( Q e. _om -> %s )" % PH("Q"))
    cf = Ctx(p, (CTX_t, ("X e. KEx", "Q e. _om", SPA("X", "Q"))))
    al = cf.st("mpd", [cf.get(CTX), cf.st("syl", [cf.get("Q e. _om"), fin], PH("Q"))], "A. x e. KEx %s" % BOD("x", "Q"))
    b = rsp_at(p, cf, "x", "X", "KEx", lambda x: BOD(x, "Q"), al, cf.get("X e. KEx"))
    cf.st("mpd", [cf.get(SPA("X", "Q")), b], CON("X", "Q"))
    p.done()


def args_d2_w(p, c, b, r, rlab):
    """( H -> ARGSw(b, r) e. D2 ) (needs S e. D1 , T e. D3 in the context)"""
    return c.st("syl2anc", [c.st("3jca", [c.get("S e. %s" % D1), rlab, c.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, r, D2, D3)), c.st("a1i", [p.st("fvex" if b.startswith("(") else "vex", [], "%s e. _V" % b)], "%s e. _V" % b),
                            p.st("kargsd2", [], "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ %s e. _V ) -> %s e. %s )" % (D1, r, D2, D3, b, ARGSw(b, r), D2))], "%s e. %s" % (ARGSw(b, r), D2))


if __name__ == "__main__":
    gen_kbdlift()
    gen_kbdinsl()
    gen_krcex()
    gen_kpstail()
    gen_kbdrc()
    gen_kdmrc()
    gen_kdmlift()
    gen_kdminsl()
    gen_kawcmp()
    gen_kspls()
    gen_kspis()
    gen_krs0()
    gen_kirs()
    open("k16a.msrc", "w").write("\n".join(kh.L) + "\n")
