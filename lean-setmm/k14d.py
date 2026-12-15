#!/usr/bin/env python3
"""Step 4a (k14, instantiation along a telescope): closedness of the body
after ` M ` binders ( kclbd ), instantiation commutes with taking the body
( kbdinst ), the value of an instantiation at depth ` M ` ( kiinsd ), and
the types of the arguments of an application as the kernel computes them
( KTy ): if each argument has the instantiated domain as its type, the
values of the arguments form a valuation reached through the binders of
the type of the head ( kity ).  Writes k14d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, W, KI, KPS, trep, rw, eq_sub, up, vexl
from k13c import XT, TInd, Pi, opg, rewrite, ral_intro, rsp_at
from k14b import kps_sub
from k14c import KPV, INS, pvcl, pv0, pvsuc, ppdrop_at

CL = lambda e, k: "( ( KCl ` %s ) ` %s ) = 1o" % (e, k)
BD = lambda e, k: "( ( KBd ` %s ) ` %s )" % (e, k)
INST = lambda e, Y, k: "( ( KInst ` %s ) ` <. %s , %s >. )" % (e, Y, k)


def gen_kclbd():
    p = P("kclbd", "The body after ` N ` binder types of an expression closed below ` i ` is closed below ` i + N ` .")
    ante = lambda e, i, N: (KPS(e, N), CL(e, i))
    concl = lambda e, i, N: CL(BD(e, N), "( %s +o %s )" % (i, N))
    ti = TInd(p, None, ante, concl, vs=("e", "i"), ivs=("s", "t"), doms=("KEx", "_om"))
    c = ti.base_ctx()
    sE, si = c.get("e e. KEx"), c.get("i e. _om")
    kb0 = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> %s = e )" % BD("e", "(/)"))], "%s = e" % BD("e", "(/)"))
    n0 = c.st("syl", [si, p.st("nna0", [], "( i e. _om -> ( i +o (/) ) = i )")], "( i +o (/) ) = i")
    a, at = rw(p, c, c.get(CL("e", "i")), CL("e", "i"), c.st("eqcomd", [n0], "i = ( i +o (/) )"), "i", "( i +o (/) )")
    # careful: replace only the head e
    e1 = c.st("fveq1d", [c.st("fveq2d", [kb0], "( KCl ` %s ) = ( KCl ` e )" % BD("e", "(/)"))], "( ( KCl ` %s ) ` ( i +o (/) ) ) = ( ( KCl ` e ) ` ( i +o (/) ) )" % BD("e", "(/)"))
    b2 = ti.base_close(c.st("eqtrd", [e1, a], concl("e", "i", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    si = c.get("i e. _om")
    ce = c.get(CL("e", "i"))
    e0, cX = pi.eqX("( ( KCl ` e ) ` i )", "KCl")
    cl1 = c.st("eqtr3d", [e0, ce], "%s = 1o" % cX)
    fv = c.st("syl", [si, p.st("kclfv", [pi.vA, pi.vB], "( i e. _om -> %s = if ( ( %s /\\ %s ) , 1o , (/) ) )" % (cX, CL(pi.A1, "i"), CL(pi.B1, "suc i")))],
              "%s = if ( ( %s /\\ %s ) , 1o , (/) )" % (cX, CL(pi.A1, "i"), CL(pi.B1, "suc i")))
    cj = c.st("sylib", [c.st("eqtr3d", [fv, cl1], "if ( ( %s /\\ %s ) , 1o , (/) ) = 1o" % (CL(pi.A1, "i"), CL(pi.B1, "suc i"))),
                        p.st("kuif1o2", [], "( if ( ( %s /\\ %s ) , 1o , (/) ) = 1o <-> ( %s /\\ %s ) )" % (CL(pi.A1, "i"), CL(pi.B1, "suc i"), CL(pi.A1, "i"), CL(pi.B1, "suc i")))],
              "( %s /\\ %s )" % (CL(pi.A1, "i"), CL(pi.B1, "suc i")))
    cB = c.st("simprd", [cj], CL(pi.B1, "suc i"))
    ssi = c.st("syl", [si, p.st("peano2", [], "( i e. _om -> suc i e. _om )")], "suc i e. _om")
    ihl = pi.ih(c, [c.H], "suc i", ssi, [cB])
    # ihl: CL( BD(B1, n), ( suc i +o n ) )
    ad = c.st("syl2anc", [si, pi.sN, p.st("nnsucadd", [], "( ( i e. _om /\\ n e. _om ) -> ( suc i +o n ) = ( i +o suc n ) )")], "( suc i +o n ) = ( i +o suc n )")
    h1, h1t = rw(p, c, ihl, concl(pi.B1, "suc i", "n"), ad, "( suc i +o n )", "( i +o suc n )")
    kbe = pi.kbe()
    h2 = c.st("fveq1d", [c.st("fveq2d", [kbe], "( KCl ` %s ) = ( KCl ` %s )" % (BD("e", "suc n"), BD(pi.B1, "n")))],
              "( ( KCl ` %s ) ` ( i +o suc n ) ) = ( ( KCl ` %s ) ` ( i +o suc n ) )" % (BD("e", "suc n"), BD(pi.B1, "n")))
    st = c.st("eqtrd", [h2, h1], concl("e", "i", "suc n"))
    fin = ti.finish(b2, ti.step_close(st), "N")
    # corollary at i = 0 with the binder domains
    c = Ctx(p, ("E e. KEx", ("N e. _om", KPS("E", "N")), CL("E", "(/)")))
    al = c.st("syl", [c.get("N e. _om"), fin], ti.PH("N"))
    z = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (ti.body("e", "i", "N"), ti.body("E", "i", "N"))),
                          p.st("!cong", [], "( i = (/) -> ( %s <-> %s ) )" % (ti.body("E", "i", "N"), ti.body("E", "(/)", "N")))],
               "( ( E e. KEx /\\ (/) e. _om ) -> ( %s -> %s ) )" % (ti.PH("N"), ti.body("E", "(/)", "N")))
    b = c.st("sylc", [c.st("jca", [c.get("E e. KEx"), z], "( E e. KEx /\\ (/) e. _om )"), al, r2s], ti.body("E", "(/)", "N"))
    r = c.st("mpd", [c.st("jca", [c.get(KPS("E", "N")), c.get(CL("E", "(/)"))], "( %s /\\ %s )" % (KPS("E", "N"), CL("E", "(/)"))), b], concl("E", "(/)", "N"))
    n0 = c.st("syl", [c.get("N e. _om"), p.st("nna0r", [], "( N e. _om -> ( (/) +o N ) = N )")], "( (/) +o N ) = N")
    rw(p, c, r, concl("E", "(/)", "N"), n0, "( (/) +o N )", "N")
    p.done()


def gen_kcldom():
    p = P("kcldom", "The domain of the binder after ` N ` binder types of a closed expression is closed below ` N ` .")
    c = Ctx(p, ("E e. KEx", ("N e. _om", KPS("E", "suc N")), CL("E", "(/)")))
    sE, sN, kp = c.get("E e. KEx"), c.get("N e. _om"), c.get(KPS("E", "suc N"))
    kps = kps_sub(p, c, "E", "N", kp)
    cb = c.st("syl3anc", [sE, c.st("jca", [sN, kps], "( N e. _om /\\ %s )" % KPS("E", "N")), c.get(CL("E", "(/)")),
                          p.st("kclbd", [], "( ( E e. KEx /\\ ( N e. _om /\\ %s ) /\\ %s ) -> %s )" % (KPS("E", "N"), CL("E", "(/)"), CL(BD("E", "N"), "N")))], CL(BD("E", "N"), "N"))
    from k14b import bd_pi
    bp = bd_pi(p, c, "E", sE, "N", sN, kp)
    e1 = c.st("fveq1d", [c.st("fveq2d", [bp["eq"]], "( KCl ` %s ) = ( KCl ` %s )" % (bp["BK"], bp["X5"]))], "( ( KCl ` %s ) ` N ) = ( ( KCl ` %s ) ` N )" % (bp["BK"], bp["X5"]))
    c1 = c.st("eqtr3d", [e1, cb], "( ( KCl ` %s ) ` N ) = 1o" % bp["X5"])
    va, vb = p.st("fvex", [], "%s e. _V" % bp["A"]), p.st("fvex", [], "%s e. _V" % bp["B"])
    fv = c.st("syl", [sN, p.st("kclfv", [va, vb], "( N e. _om -> ( ( KCl ` %s ) ` N ) = if ( ( %s /\\ %s ) , 1o , (/) ) )" % (bp["X5"], CL(bp["A"], "N"), CL(bp["B"], "suc N")))],
              "( ( KCl ` %s ) ` N ) = if ( ( %s /\\ %s ) , 1o , (/) )" % (bp["X5"], CL(bp["A"], "N"), CL(bp["B"], "suc N")))
    cj = c.st("sylib", [c.st("eqtr3d", [fv, c1], "if ( ( %s /\\ %s ) , 1o , (/) ) = 1o" % (CL(bp["A"], "N"), CL(bp["B"], "suc N"))),
                        p.st("kuif1o2", [], "( if ( ( %s /\\ %s ) , 1o , (/) ) = 1o <-> ( %s /\\ %s ) )" % (CL(bp["A"], "N"), CL(bp["B"], "suc N"), CL(bp["A"], "N"), CL(bp["B"], "suc N")))],
              "( %s /\\ %s )" % (CL(bp["A"], "N"), CL(bp["B"], "suc N")))
    c.st("simpld", [cj], CL(bp["A"], "N"))
    p.done()


def gen_kbdinst():
    p = P("kbdinst", "Instantiating a bound variable commutes with taking the body after ` N ` binder types.")
    ctx_t = "Y e. KEx"
    concl = lambda e, i, N: "%s = %s" % (BD(INST(e, "Y", i), N), INST(BD(e, N), "Y", "( %s +o %s )" % (i, N)))
    ti = TInd(p, ctx_t, lambda e, i, N: KPS(e, N), concl, vs=("e", "i"), ivs=("s", "t"), doms=("KEx", "_om"))
    c = ti.base_ctx()
    sE, si, sY = c.get("e e. KEx"), c.get("i e. _om"), c.get("Y e. KEx")
    ie = c.st("syl3anc", [sE, sY, si, p.st("kinstex", [], "( ( e e. KEx /\\ Y e. KEx /\\ i e. _om ) -> %s e. KEx )" % INST("e", "Y", "i"))], "%s e. KEx" % INST("e", "Y", "i"))
    l = c.st("syl", [ie, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (INST("e", "Y", "i"), BD(INST("e", "Y", "i"), "(/)"), INST("e", "Y", "i")))], "%s = %s" % (BD(INST("e", "Y", "i"), "(/)"), INST("e", "Y", "i")))
    kb0 = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> %s = e )" % BD("e", "(/)"))], "%s = e" % BD("e", "(/)"))
    n0 = c.st("syl", [si, p.st("nna0", [], "( i e. _om -> ( i +o (/) ) = i )")], "( i +o (/) ) = i")
    r1 = c.st("fveq1d", [c.st("fveq2d", [kb0], "( KInst ` %s ) = ( KInst ` e )" % BD("e", "(/)"))], "%s = ( ( KInst ` e ) ` <. Y , ( i +o (/) ) >. )" % INST(BD("e", "(/)"), "Y", "( i +o (/) )"))
    r2, r2t = eq_sub(p, c, n0, "( i +o (/) )", "i", "( ( KInst ` e ) ` <. Y , ( i +o (/) ) >. )")
    b2 = ti.base_close(c.st("eqtr4d", [l, c.st("eqtrd", [r1, r2], "%s = %s" % (INST(BD("e", "(/)"), "Y", "( i +o (/) )"), r2t))], concl("e", "i", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    si, sY = c.get("i e. _om"), c.get("Y e. KEx")
    yL = c.st("syl", [sY, p.st("sseli", [p.st("kexss", [], "KEx C_ LW")], "( Y e. KEx -> Y e. LW )")], "Y e. LW")
    e0, iX = pi.eqX(INST("e", "Y", "i"), "KInst")
    IA, IB = INST(pi.A1, "Y", "i"), INST(pi.B1, "Y", "suc i")
    PIX = "<. 5o , <. %s , %s >. >." % (IA, IB)
    kf = c.st("syl2anc", [yL, si, p.st("kinstfp", [pi.vA, pi.vB], "( ( Y e. LW /\\ i e. _om ) -> %s = %s )" % (iX, PIX))], "%s = %s" % (iX, PIX))
    ki = c.st("eqtrd", [e0, kf], "%s = %s" % (INST("e", "Y", "i"), PIX))
    l1 = c.st("fveq1d", [c.st("fveq2d", [ki], "( KBd ` %s ) = ( KBd ` %s )" % (INST("e", "Y", "i"), PIX))], "%s = %s" % (BD(INST("e", "Y", "i"), "suc n"), BD(PIX, "suc n")))
    l2 = c.st("syl", [pi.sN, p.st("kbdsuc", [p.st("fvex", [], "%s e. _V" % IA), p.st("fvex", [], "%s e. _V" % IB)], "( n e. _om -> %s = %s )" % (BD(PIX, "suc n"), BD(IB, "n")))],
              "%s = %s" % (BD(PIX, "suc n"), BD(IB, "n")))
    ssi = c.st("syl", [si, p.st("peano2", [], "( i e. _om -> suc i e. _om )")], "suc i e. _om")
    ihl = pi.ih(c, [c.H], "suc i", ssi, [])
    ad = c.st("syl2anc", [si, pi.sN, p.st("nnsucadd", [], "( ( i e. _om /\\ n e. _om ) -> ( suc i +o n ) = ( i +o suc n ) )")], "( suc i +o n ) = ( i +o suc n )")
    l3, l3t = rw(p, c, ihl, concl(pi.B1, "suc i", "n"), ad, "( suc i +o n )", "( i +o suc n )")
    kbe = pi.kbe()
    r1 = c.st("fveq1d", [c.st("fveq2d", [kbe], "( KInst ` %s ) = ( KInst ` %s )" % (BD("e", "suc n"), BD(pi.B1, "n")))],
              "%s = %s" % (INST(BD("e", "suc n"), "Y", "( i +o suc n )"), INST(BD(pi.B1, "n"), "Y", "( i +o suc n )")))
    t = c.st("eqtrd", [c.st("eqtrd", [l1, l2], "%s = %s" % (BD(INST("e", "Y", "i"), "suc n"), BD(IB, "n"))), l3], "%s = %s" % (BD(INST("e", "Y", "i"), "suc n"), INST(BD(pi.B1, "n"), "Y", "( i +o suc n )")))
    st = c.st("eqtr4d", [t, r1], concl("e", "i", "suc n"))
    ti.finish(b2, ti.step_close(st), "N")
    p.done()


def gen_kiinsd():
    p = P("kiinsd", "The value of an instantiation at depth ` M ` : the instantiated value is inserted below the first ` M ` values.")
    c = Ctx(p, (("D e. KEx", "Y e. KEx", "M e. _om"), ("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3)))
    sD, sY, sM = c.get("D e. KEx"), c.get("Y e. KEx"), c.get("M e. _om")
    srt = c.get("( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3))
    WW = W("S", "R", "T")
    LV = KI("( ( KLift ` Y ) ` <. M , (/) >. )", WW)
    INS0 = "( v e. _om |-> if ( v e. M , ( R ` v ) , if ( v = M , %s , ( R ` U. v ) ) ) )" % LV
    a = c.st("syl3anc", [sD, c.st("jca", [sY, sM], "( Y e. KEx /\\ M e. _om )"), srt,
                         p.st("kiinst", [], "( ( D e. KEx /\\ ( Y e. KEx /\\ M e. _om ) /\\ ( S e. %s /\\ R e. %s /\\ T e. %s ) ) -> %s = %s )" % (D1, D2, D3, KI(INST("D", "Y", "M"), WW), KI("D", W("S", INS0, "T"))))],
             "%s = %s" % (KI(INST("D", "Y", "M"), WW), KI("D", W("S", INS0, "T"))))
    z = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    SH0 = "( v e. _om |-> ( R ` if ( v e. (/) , v , ( M +o v ) ) ) )"
    b = c.st("syl3anc", [sY, c.st("jca", [sM, z], "( M e. _om /\\ (/) e. _om )"), srt,
                         p.st("kilift", [], "( ( Y e. KEx /\\ ( M e. _om /\\ (/) e. _om ) /\\ ( S e. %s /\\ R e. %s /\\ T e. %s ) ) -> %s = %s )" % (D1, D2, D3, LV, KI("Y", W("S", SH0, "T"))))],
             "%s = %s" % (LV, KI("Y", W("S", SH0, "T"))))
    SHz = "( z e. _om |-> ( R ` ( M +o z ) ) )"
    i0 = p.st("ax-mp", [p.st("noel", [], "-. v e. (/)"), p.st("iffalse", [], "( -. v e. (/) -> if ( v e. (/) , v , ( M +o v ) ) = ( M +o v ) )")], "if ( v e. (/) , v , ( M +o v ) ) = ( M +o v )")
    m1 = p.st("mpteq2i", [p.st("fveq2i", [i0], "( R ` if ( v e. (/) , v , ( M +o v ) ) ) = ( R ` ( M +o v ) )")], "%s = ( v e. _om |-> ( R ` ( M +o v ) ) )" % SH0)
    m2 = p.st("cbvmptv", [p.st("!cong", [], "( v = z -> ( R ` ( M +o v ) ) = ( R ` ( M +o z ) ) )")], "( v e. _om |-> ( R ` ( M +o v ) ) ) = %s" % SHz)
    m3 = c.st("a1i", [p.st("eqtri", [m1, m2], "%s = %s" % (SH0, SHz))], "%s = %s" % (SH0, SHz))
    b2, b2t = eq_sub(p, c, m3, SH0, SHz, KI("Y", W("S", SH0, "T")))
    lv = c.st("eqtrd", [b, b2], "%s = %s" % (LV, b2t))
    a2, a2t = eq_sub(p, c, lv, LV, b2t, KI("D", W("S", INS0, "T")))
    assert a2t == KI("D", W("S", INS("R", "M", b2t), "T")), a2t
    c.st("eqtrd", [a, a2], "%s = %s" % (KI(INST("D", "Y", "M"), WW), a2t))
    p.done()


if __name__ == "__main__":
    gen_kclbd()
    gen_kcldom()
    gen_kbdinst()
    gen_kiinsd()
    open("k14d.msrc", "w").write("\n".join(kh.L) + "\n")
