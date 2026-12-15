#!/usr/bin/env python3
"""Step 4e (k57, tenth part): lemmas for the entries of a structure.
kfpcv: the body of projection ` K ` at the parameters' valuation extended
by the constructor's value at ` q ` is the field value of ` q ` .  ktlpi:
the telescope ` forall ( first N binders of E ) ( x : Y ) , X ` is the
telescope ending in any ` B ` with its body after ` N + 1 ` binders
replaced by ` X ` .  kxtnmc: valuations reached through the constructor's
parameters and fields do not depend on the constants outside the names
its binder types mention.  ksps1: the former applied to the parameters
under one more binder, at a valuation extended by a value, is the former
applied to the parameters at the valuation.  Writes k57j.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import FD, W, KI, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, RC
from k16b import Pp, As, Is, US1
from k16c import XTl
from k56a import FPf, CMP
import k57a
import k57d
import k57e as K8
from k57c import C0, NF, BC, SPS, EVU, CV
from kasm import apply, tinst
del kh.L[:]

NPk = k57d.NPk
NPF = NPk(NF)
KSB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)
QKC = "( Q KCons %s )" % CV("q")
KFPCV_H = ((("S e. %s" % D1, "T e. %s" % D3), ("%s e. KEx" % C0, "%s e. _om" % Pp, "%s e. _om" % NF)), (KPS(C0, NPF), k57d.UZ, "Q e. %s" % D2),
           ("q e. %s" % XTl(C0, NPF, R0, "S", "T"), "K e. %s" % NF))
KFPCV = "( %s ` %s ) = ( q ` %s )" % (FPf("K"), QKC, KSB(NF, "suc K"))


def gen_kfpcv():
    p = P("kfpcv", "The body of projection ` K ` at a valuation of the parameters extended by the constructor's value at ` q ` is the field value ` ( q ` ( f - ( K + 1 ) ) ) ` .")
    c = Ctx(p, KFPCV_H)
    g = c.get
    sS, sT, sC, sP, sF, kpC, uz, qD2, qX, kN = [g(x) for x in k57a.leaves_of(KFPCV_H)]
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    pn = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPF))], "%s e. _om" % NPF)
    SRT = "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, C0, NPF, KPS(C0, NPF))
    srt = c.st("jca", [c.st("3jca", [sS, r0, sT], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [sC, pn, kpC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (C0, NPF, KPS(C0, NPF)))], SRT)
    qd = c.st("simpld", [c.st("syl2anc", [srt, qX, p.st("kxtshr", [], "( ( %s /\\ q e. %s ) -> ( q e. %s /\\ A. v e. _om ( q ` ( %s +o v ) ) = ( %s ` v ) ) )" % (SRT, XTl(C0, NPF, R0, "S", "T"), D2, NPF, R0))],
                                  "( q e. %s /\\ A. v e. _om ( q ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NPF, R0))], "q e. %s" % D2)
    ko = c.st("syl2anc", [kN, sF, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (NF, NF))], "K e. _om")
    M = KSB(NF, "suc K")
    rg = c.st("syl2anc", [sF, kN, p.st("ksbreg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. %s /\\ %s = K ) )" % (NF, NF, M, NF, KSB(NF, "suc %s" % M)))], "( %s e. %s /\\ %s = K )" % (M, NF, KSB(NF, "suc %s" % M)))
    mN = c.st("simpld", [rg], "%s e. %s" % (M, NF))
    mo = c.st("syl2anc", [mN, sF, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (M, NF, NF, M))], "%s e. _om" % M)
    PROP = "%s = (/)" % EVU
    TQ = "( q KTu %s )" % NF
    OPT = "<. (/) , %s >." % TQ
    tl = c.st("syl2anc", [qd, sF, p.st("ktulw", [], "( ( q e. %s /\\ %s e. _om ) -> %s e. LW )" % (D2, NF, TQ))], "%s e. LW" % TQ)
    ol = c.st("syl2anc", [c.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), tl, p.st("lwop", [], "( ( (/) e. LW /\\ %s e. LW ) -> %s e. LW )" % (TQ, OPT))], "%s e. LW" % OPT)
    cvL = p.st("ifclda", [p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ %s ) -> (/) e. LW )" % (c.H, PROP)), p.st("adantr", [ol], "( ( %s /\\ -. %s ) -> %s e. LW )" % (c.H, PROP, OPT))],
               "( %s -> %s e. LW )" % (c.H, CV("q")))
    qkc = c.st("syl2anc", [qD2, cvL, p.st("kconscl", [], "( ( Q e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, CV("q"), QKC, D2))], "%s e. %s" % (QKC, D2))
    k0 = c.st("syl2anc", [qD2, cvL, p.st("kconsv0", [], "( ( Q e. %s /\\ %s e. LW ) -> ( %s ` (/) ) = %s )" % (D2, CV("q"), QKC, CV("q")))], "( %s ` (/) ) = %s" % (QKC, CV("q")))
    I0 = "( 2nd ` ( %s ` (/) ) )" % QKC
    i1 = c.st("fveq2d", [k0], "%s = ( 2nd ` %s )" % (I0, CV("q")))
    CB = CMP(QKC, "K")
    assert CB == "( 1st ` %s )" % k57a.SQ2(I0, "K")
    IFB = "if ( %s e. LW , %s , (/) )" % (CB, CB)
    IFz = lambda z: "if ( %s e. LW , %s , (/) )" % (CMP(z, "K"), CMP(z, "K"))
    fv = c.st("syl", [qkc, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> %s = %s )" % (QKC, IFz("z"), IFB)), p.st("eqid", [], "%s = %s" % (FPf("K"), FPf("K"))),
                                          p.st("ifex", [p.st("fvex", [], "%s e. _V" % CB), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % IFB)], "( %s e. %s -> ( %s ` %s ) = %s )" % (QKC, D2, FPf("K"), QKC, IFB))],
              "( %s ` %s ) = %s" % (FPf("K"), QKC, IFB))
    # Type
    c5 = Ctx(p, (c.t, "-. %s" % PROP))
    L5 = lambda lab, st: up(p, lab, st, [c.H, c5.H])
    x2 = c5.st("iffalsed", [c5.get("-. %s" % PROP)], "%s = %s" % (CV("q"), OPT))
    s2 = c5.st("eqtrd", [c5.st("fveq2d", [x2], "( 2nd ` %s ) = ( 2nd ` %s )" % (CV("q"), OPT)), c5.st("a1i", [p.st("op2nd", [p.st("0ex", [], "(/) e. _V"), p.st("ovex", [], "%s e. _V" % TQ)], "( 2nd ` %s ) = %s" % (OPT, TQ))], "( 2nd ` %s ) = %s" % (OPT, TQ))],
               "( 2nd ` %s ) = %s" % (CV("q"), TQ))
    i2 = c5.st("eqtrd", [L5(i1, "%s = ( 2nd ` %s )" % (I0, CV("q"))), s2], "%s = %s" % (I0, TQ))
    sq = K8.k57sq(p, c5, i2, I0, TQ, "K")
    HT = "( ( q e. _V /\\ %s e. _om ) /\\ ( K e. _om /\\ K e. %s ) )" % (NF, NF)
    ct = c5.st("syl", [c5.st("jca", [c5.st("jca", [c5.st("a1i", [p.st("vex", [], "q e. _V")], "q e. _V"), L5(sF, "%s e. _om" % NF)], "( q e. _V /\\ %s e. _om )" % NF),
                                     c5.st("jca", [L5(ko, "K e. _om"), L5(kN, "K e. %s" % NF)], "( K e. _om /\\ K e. %s )" % NF)], HT),
                       p.st("ktucmp", [], "( %s -> ( 1st ` %s ) = ( q ` %s ) )" % (HT, k57a.SQ2(TQ, "K"), M))], "( 1st ` %s ) = ( q ` %s )" % (k57a.SQ2(TQ, "K"), M))
    cmv = c5.st("eqtrd", [c5.st("fveq2d", [sq], "%s = ( 1st ` %s )" % (CB, k57a.SQ2(TQ, "K"))), ct], "%s = ( q ` %s )" % (CB, M))
    qf = c.st("syl", [qd, p.st("elmapi", [], "( q e. %s -> q : _om --> LW )" % D2)], "q : _om --> LW")
    lw = c5.st("syl2anc", [L5(qf, "q : _om --> LW"), L5(mo, "%s e. _om" % M), p.st("ffvelcdm", [], "( ( q : _om --> LW /\\ %s e. _om ) -> ( q ` %s ) e. LW )" % (M, M))], "( q ` %s ) e. LW" % M)
    cl = c5.st("eqeltrd", [cmv, lw], "%s e. LW" % CB)
    tres = c5.st("eqtrd", [c5.st("eqtrd", [L5(fv, "( %s ` %s ) = %s" % (FPf("K"), QKC, IFB)), c5.st("iftrued", [cl], "%s = %s" % (IFB, CB))], "( %s ` %s ) = %s" % (FPf("K"), QKC, CB)), cmv], KFPCV)
    # Prop
    c6 = Ctx(p, (c.t, PROP))
    L6 = lambda lab, st: up(p, lab, st, [c.H, c6.H])
    x0 = c6.st("iftrued", [c6.get(PROP)], "%s = (/)" % CV("q"))
    s0 = c6.st("eqtrd", [c6.st("fveq2d", [x0], "( 2nd ` %s ) = ( 2nd ` (/) )" % CV("q")), c6.st("a1i", [p.st("2nd0", [], "( 2nd ` (/) ) = (/)")], "( 2nd ` (/) ) = (/)")], "( 2nd ` %s ) = (/)" % CV("q"))
    i0 = c6.st("eqtrd", [L6(i1, "%s = ( 2nd ` %s )" % (I0, CV("q"))), s0], "%s = (/)" % I0)
    sq0 = K8.k57sq(p, c6, i0, I0, "(/)", "K")
    c0v = c6.st("syl", [L6(ko, "K e. _om"), p.st("ktucmp0", [], "( K e. _om -> ( 1st ` %s ) = (/) )" % k57a.SQ2("(/)", "K"))], "( 1st ` %s ) = (/)" % k57a.SQ2("(/)", "K"))
    cm0 = c6.st("eqtrd", [c6.st("fveq2d", [sq0], "%s = ( 1st ` %s )" % (CB, k57a.SQ2("(/)", "K"))), c0v], "%s = (/)" % CB)
    cl0 = c6.st("eqeltrd", [cm0, c6.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "%s e. LW" % CB)
    r1 = c6.st("eqtrd", [c6.st("eqtrd", [L6(fv, "( %s ` %s ) = %s" % (FPf("K"), QKC, IFB)), c6.st("iftrued", [cl0], "%s = %s" % (IFB, CB))], "( %s ` %s ) = %s" % (FPf("K"), QKC, CB)), cm0],
               "( %s ` %s ) = (/)" % (FPf("K"), QKC))
    HZ = tinst(k57d.KSTZ_H, {"X": "q"})
    zz = apply(p, c6, "kstz", HZ, "A. j e. %s ( q ` j ) = (/)" % NF, {})
    zm = rsp_at(p, c6, "j", M, NF, lambda j: "( q ` %s ) = (/)" % j, zz, L6(mN, "%s e. %s" % (M, NF)))
    pres = c6.st("eqtr4d", [r1, zm], KFPCV)
    p.st("pm2.61dan", [pres, tres], "( %s -> %s )" % (c.H, KFPCV))
    p.done()


ZB, ZX = "<. 5o , <. Y , B >. >.", "<. 5o , <. Y , X >. >."
TLB = RC("E", "N", ZB)
KTLPI_H = (("E e. KEx", "N e. _om", KPS("E", "N")), ("Y e. KEx", "B e. KEx", "X e. KEx"))
KTLPI = "%s = %s" % (RC(TLB, "suc N", "X"), RC("E", "N", ZX))


def gen_ktlpi():
    p = P("ktlpi", "The telescope ` forall ( first N binders of E ) ( x : Y ) , X ` is the one ending in ` B ` with its body after ` N + 1 ` binders replaced by ` X ` .")
    c = Ctx(p, KTLPI_H)
    g = c.get
    sE, sN, kpE, sY, sB, sX = [g(x) for x in k57a.leaves_of(KTLPI_H)]
    BIN = lambda b: "( <. 3o , <. Y , %s >. >. e. KEx /\\ <. 4o , <. Y , %s >. >. e. KEx /\\ <. 5o , <. Y , %s >. >. e. KEx )" % (b, b, b)
    zbK = c.st("simp3d", [c.st("syl2anc", [sY, sB, p.st("kexbin", [], "( ( Y e. KEx /\\ B e. KEx ) -> %s )" % BIN("B"))], BIN("B"))], "%s e. KEx" % ZB)
    zxK = c.st("simp3d", [c.st("syl2anc", [sY, sX, p.st("kexbin", [], "( ( Y e. KEx /\\ X e. KEx ) -> %s )" % BIN("X"))], BIN("X"))], "%s e. KEx" % ZX)
    RCD = "( ( %s e. KEx /\\ %s ) /\\ ( A. k e. N %s = %s /\\ %s = %s ) )" % (TLB, KPS(TLB, "N"), DM(TLB, "k"), DM("E", "k"), BD(TLB, "N"), ZB)
    rd = apply(p, c, "krcdm", (("E e. KEx", "N e. _om"), (KPS("E", "N"), "%s e. KEx" % ZB)), RCD, {"%s e. KEx" % ZB: zbK})
    r1 = c.st("simpld", [rd], "( %s e. KEx /\\ %s )" % (TLB, KPS(TLB, "N")))
    tK, kpT = c.st("simpld", [r1], "%s e. KEx" % TLB), c.st("simprd", [r1], KPS(TLB, "N"))
    bdN = c.st("simprd", [c.st("simprd", [rd], "( A. k e. N %s = %s /\\ %s = %s )" % (DM(TLB, "k"), DM("E", "k"), BD(TLB, "N"), ZB))], "%s = %s" % (BD(TLB, "N"), ZB))
    v5 = p.st("elexi", [p.st("5on", [], "5o e. On")], "5o e. _V")
    # KPS ( ZB , 1o )
    bz0 = c.st("syl", [zbK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (ZB, BD(ZB, "(/)"), ZB))], "%s = %s" % (BD(ZB, "(/)"), ZB))
    t0 = c.st("eqtrd", [c.st("fveq2d", [bz0], "( 1st ` %s ) = ( 1st ` %s )" % (BD(ZB, "(/)"), ZB)), c.st("a1i", [p.st("op1st", [v5, p.st("opex", [], "<. Y , B >. e. _V")], "( 1st ` %s ) = 5o" % ZB)], "( 1st ` %s ) = 5o" % ZB)],
               "( 1st ` %s ) = 5o" % BD(ZB, "(/)"))
    body = "( 1st ` %s ) = 5o" % BD(ZB, "k")
    a = p.st("raleqi", [p.st("df1o2", [], "1o = { (/) }")], "( A. k e. 1o %s <-> A. k e. { (/) } %s )" % (body, body))
    sn = p.st("ralsn", [p.st("0ex", [], "(/) e. _V"), p.st("!cong", [], "( k = (/) -> ( %s <-> ( 1st ` %s ) = 5o ) )" % (body, BD(ZB, "(/)")))], "( A. k e. { (/) } %s <-> ( 1st ` %s ) = 5o )" % (body, BD(ZB, "(/)")))
    kp1 = c.st("mpbird", [t0, c.st("a1i", [p.st("bitri", [a, sn], "( A. k e. 1o %s <-> ( 1st ` %s ) = 5o )" % (body, BD(ZB, "(/)")))], "( A. k e. 1o %s <-> ( 1st ` %s ) = 5o )" % (body, BD(ZB, "(/)")))], KPS(ZB, "1o"))
    kp1b, _ = rw(p, c, kp1, KPS(ZB, "1o"), c.st("eqcomd", [bdN], "%s = %s" % (ZB, BD(TLB, "N"))), ZB, BD(TLB, "N"))
    HR = "( ( %s e. KEx /\\ N e. _om /\\ %s ) /\\ ( 1o e. _om /\\ %s /\\ X e. KEx ) )" % (TLB, KPS(TLB, "N"), KPS(BD(TLB, "N"), "1o"))
    hr = c.st("jca", [c.st("3jca", [tK, sN, kpT], "( %s e. KEx /\\ N e. _om /\\ %s )" % (TLB, KPS(TLB, "N"))), c.st("3jca", [c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"), kp1b, sX], "( 1o e. _om /\\ %s /\\ X e. KEx )" % KPS(BD(TLB, "N"), "1o"))], HR)
    e1 = c.st("syl", [hr, p.st("krcrc", [], "( %s -> %s = %s )" % (HR, RC(TLB, "( N +o 1o )", "X"), RC(TLB, "N", RC(BD(TLB, "N"), "1o", "X"))))], "%s = %s" % (RC(TLB, "( N +o 1o )", "X"), RC(TLB, "N", RC(BD(TLB, "N"), "1o", "X"))))
    e2, e2t = rw(p, c, e1, "%s = %s" % (RC(TLB, "( N +o 1o )", "X"), RC(TLB, "N", RC(BD(TLB, "N"), "1o", "X"))), bdN, BD(TLB, "N"), ZB)
    s1 = c.st("syl", [c.st("syl", [sN, p.st("nnon", [], "( N e. _om -> N e. On )")], "N e. On"), p.st("oa1suc", [], "( N e. On -> ( N +o 1o ) = suc N )")], "( N +o 1o ) = suc N")
    e3, e3t = rw(p, c, e2, e2t, s1, "( N +o 1o )", "suc N")
    # RC ( ZB , 1o , X ) = ZX
    A1, B1 = "( 1st ` <. Y , B >. )", "( 2nd ` <. Y , B >. )"
    ZQ = "<. 5o , <. %s , %s >. >." % (A1, B1)
    xL = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), sX], "X e. LW")
    f1 = c.st("syl2anc", [c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), xL, p.st("krcsuc", [p.st("fvex", [], "%s e. _V" % A1), p.st("fvex", [], "%s e. _V" % B1)],
                                                                                                    "( ( (/) e. _om /\\ X e. LW ) -> %s = <. 5o , <. %s , %s >. >. )" % (RC(ZQ, "suc (/)", "X"), A1, RC(B1, "(/)", "X")))],
              "%s = <. 5o , <. %s , %s >. >." % (RC(ZQ, "suc (/)", "X"), A1, RC(B1, "(/)", "X")))
    yV, bV = c.st("elexd", [sY], "Y e. _V"), c.st("elexd", [sB], "B e. _V")
    o1 = c.st("syl2anc", [yV, bV, p.st("op1stg", [], "( ( Y e. _V /\\ B e. _V ) -> %s = Y )" % A1)], "%s = Y" % A1)
    o2 = c.st("syl2anc", [yV, bV, p.st("op2ndg", [], "( ( Y e. _V /\\ B e. _V ) -> %s = B )" % B1)], "%s = B" % B1)
    f2, f2t = rw(p, c, f1, "%s = <. 5o , <. %s , %s >. >." % (RC(ZQ, "suc (/)", "X"), A1, RC(B1, "(/)", "X")), o1, A1, "Y")
    f3, f3t = rw(p, c, f2, f2t, o2, B1, "B")
    assert f3t == "%s = <. 5o , <. Y , %s >. >." % (RC(ZB, "suc (/)", "X"), RC("B", "(/)", "X")), f3t
    k0 = c.st("syl2anc", [xL, sB, p.st("krc0", [], "( ( X e. LW /\\ B e. KEx ) -> %s = X )" % RC("B", "(/)", "X"))], "%s = X" % RC("B", "(/)", "X"))
    f4, f4t = rw(p, c, f3, f3t, k0, RC("B", "(/)", "X"), "X")
    f5 = c.st("eqtrd", [c.st("a1i", [p.st("fveq2i", [p.st("opeq1i", [p.st("df-1o", [], "1o = suc (/)")], "<. 1o , X >. = <. suc (/) , X >.")], "%s = %s" % (RC(ZB, "1o", "X"), RC(ZB, "suc (/)", "X")))],
                                      "%s = %s" % (RC(ZB, "1o", "X"), RC(ZB, "suc (/)", "X"))), f4], "%s = %s" % (RC(ZB, "1o", "X"), ZX))
    e4, e4t = rw(p, c, e3, e3t, f5, RC(ZB, "1o", "X"), ZX)
    zxL = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), zxK], "%s e. LW" % ZX)
    ide = c.st("syl2anc", [c.st("3jca", [sE, sN, kpE], "( E e. KEx /\\ N e. _om /\\ %s )" % KPS("E", "N")), c.st("jca", [zbK, zxL], "( %s e. KEx /\\ %s e. LW )" % (ZB, ZX)),
                           p.st("krcidem", [], "( ( ( E e. KEx /\\ N e. _om /\\ %s ) /\\ ( %s e. KEx /\\ %s e. LW ) ) -> %s = %s )" % (KPS("E", "N"), ZB, ZX, RC(TLB, "N", ZX), RC("E", "N", ZX)))],
               "%s = %s" % (RC(TLB, "N", ZX), RC("E", "N", ZX)))
    assert e4t == "%s = %s" % (RC(TLB, "suc N", "X"), RC(TLB, "N", ZX)), e4t
    c.st("eqtrd", [e4, ide], KTLPI)
    p.done()


KXTNMC_H = ((("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3), ("%s e. KEx" % C0, "%s e. _om" % Pp, "%s e. _om" % NF), KPS(C0, NPF)),
            (("Y e. ~P _om", "A. o e. Y ( T ` o ) = ( U ` o )"), ("A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (Pp, DM(As, "k")), "A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (NF, DM(BC, "k"))),
             "A. k e. %s %s = %s" % (Pp, DM(C0, "k"), DM(As, "k"))))
KXTNMC = "%s = %s" % (XTl(C0, NPF, R0, "S", "T"), XTl(C0, NPF, R0, "S", "U"))


def gen_kxtnmc():
    p = P("kxtnmc", "Valuations reached through the parameters and fields of a constructor depend only on the constants its parameters' and fields' types mention.")
    c = Ctx(p, KXTNMC_H)
    g = c.get
    sS, sT, sU, sC, sP, sF, kpC, sY, agr, nma, nmb, un = [g(x) for x in k57a.leaves_of(KXTNMC_H)]
    pn = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPF))], "%s e. _om" % NPF)
    NMB_ = lambda e, k: "( ( KNm ` %s ) ` Y ) = 1o" % DM(e, k)

    def pb(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bN = c2.get("b e. %s" % NPF)
        bo = c2.st("syl2anc", [bN, L(pn, "%s e. _om" % NPF), p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NPF, NPF))], "b e. _om")
        c3 = Ctx(p, (c2.t, "b e. %s" % Pp))
        ch3 = ch + [c3.H]
        bP = c3.get("b e. %s" % Pp)
        u1 = rsp_at(p, c3, "k", "b", Pp, lambda k: "%s = %s" % (DM(C0, k), DM(As, k)), up(p, un, KXTNMC_H[1][2], ch3), bP)
        n1 = rsp_at(p, c3, "k", "b", Pp, lambda k: NMB_(As, k), up(p, nma, KXTNMC_H[1][1][0], ch3), bP)
        r1, _ = rw(p, c3, n1, NMB_(As, "b"), c3.st("eqcomd", [u1], "%s = %s" % (DM(As, "b"), DM(C0, "b"))), DM(As, "b"), DM(C0, "b"))
        c4 = Ctx(p, (c2.t, "-. b e. %s" % Pp))
        ch4 = ch + [c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        M = KSB("b", Pp)
        ge = c4.st("syl3anc", [L4(sP, "%s e. _om" % Pp), up(p, bo, "b e. _om", [c2.H, c4.H]), c4.get("-. b e. %s" % Pp),
                               p.st("ksbge", [], "( ( %s e. _om /\\ b e. _om /\\ -. b e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = b ) )" % (Pp, Pp, M, Pp, M))], "( %s e. _om /\\ ( %s +o %s ) = b )" % (M, Pp, M))
        mo, pm = c4.st("simpld", [ge], "%s e. _om" % M), c4.st("simprd", [ge], "( %s +o %s ) = b" % (Pp, M))
        pmN = c4.st("eqeltrd", [pm, up(p, bN, "b e. %s" % NPF, [c2.H, c4.H])], "( %s +o %s ) e. %s" % (Pp, M, NPF))
        mN = c4.st("mpbird", [pmN, c4.st("syl3anc", [mo, L4(sF, "%s e. _om" % NF), L4(sP, "%s e. _om" % Pp), p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. %s ) )" % (M, NF, Pp, M, NF, Pp, M, NPF))],
                                             "( %s e. %s <-> ( %s +o %s ) e. %s )" % (M, NF, Pp, M, NPF))], "%s e. %s" % (M, NF))
        n2 = rsp_at(p, c4, "k", M, NF, lambda k: NMB_(BC, k), L4(nmb, KXTNMC_H[1][1][1]), mN)
        pss = c4.st("syl2anc", [L4(sP, "%s e. _om" % Pp), L4(sF, "%s e. _om" % NF), p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, NF, Pp, NPF))], "%s C_ %s" % (Pp, NPF))
        kpP = c4.st("mpd", [L4(kpC, KPS(C0, NPF)), c4.st("syl", [pss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NPF, KPS(C0, NPF), KPS(C0, Pp)))], "( %s -> %s )" % (KPS(C0, NPF), KPS(C0, Pp)))], KPS(C0, Pp))
        HBC = "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s = %s )" % (C0, KPS(C0, Pp), Pp, M, BD(BC, M), BD(C0, "( %s +o %s )" % (Pp, M)))
        bc = c4.st("syl", [c4.st("jca", [c4.st("jca", [L4(sC, "%s e. KEx" % C0), kpP], "( %s e. KEx /\\ %s )" % (C0, KPS(C0, Pp))), c4.st("jca", [L4(sP, "%s e. _om" % Pp), mo], "( %s e. _om /\\ %s e. _om )" % (Pp, M))],
                                         HBC.split(" -> ")[0][2:]), p.st("kbdcmp", [], HBC)], "%s = %s" % (BD(BC, M), BD(C0, "( %s +o %s )" % (Pp, M))))
        bcb = c4.st("eqtrd", [bc, c4.st("fveq2d", [pm], "%s = %s" % (BD(C0, "( %s +o %s )" % (Pp, M)), BD(C0, "b")))], "%s = %s" % (BD(BC, M), BD(C0, "b")))
        r2, _ = rw(p, c4, n2, NMB_(BC, M), bcb, BD(BC, M), BD(C0, "b"))
        return p.st("pm2.61dan", [r1, r2], "( %s -> %s )" % (c2.H, NMB_(C0, "b")))
    al = ral_intro(p, c, "k", "b", NPF, lambda k: NMB_(C0, k), pb)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    HNM = "( ( ( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ A. k e. %s %s ) ) ) -> %s )" % (
        D1, R0, D2, D3, D3, C0, NPF, KPS(C0, NPF), KXTNMC_H[1][0][1], NPF, NMB_(C0, "k"), KXTNMC)
    hl = HNM.split(" -> %s )" % KXTNMC)[0][2:]
    h = c.st("jca", [c.st("jca", [c.st("jca", [sS, r0], "( S e. %s /\\ %s e. %s )" % (D1, R0, D2)), c.st("jca", [sT, sU], "( T e. %s /\\ U e. %s )" % (D3, D3))], "( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (D1, R0, D2, D3, D3)),
                     c.st("jca", [c.st("3jca", [sC, pn, kpC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (C0, NPF, KPS(C0, NPF))), c.st("3jca", [sY, agr, al], "( Y e. ~P _om /\\ %s /\\ A. k e. %s %s )" % (KXTNMC_H[1][0][1], NPF, NMB_(C0, "k")))],
                          "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ A. k e. %s %s ) )" % (C0, NPF, KPS(C0, NPF), KXTNMC_H[1][0][1], NPF, NMB_(C0, "k")))], hl)
    c.st("syl", [h, p.st("kxtnm", [], HNM)], KXTNMC)
    p.done()


IC = "<. 2o , <. %s , %s >. >." % (Is, US1)
SPS1 = "( ( KBa ` <. %s , %s >. ) ` 1o )" % (IC, Pp)
KSPS1_H = (("S e. %s" % D1, "U e. %s" % D3), ("G e. %s" % D2, "X e. LW", "%s e. _om" % Pp))
KSPS1 = "%s = %s" % (KI(SPS1, W("S", "( G KCons X )", "U")), KI(SPS, W("S", "G", "U")))


def gen_ksps1():
    p = P("ksps1", "The former applied to the parameters under one more binder, at a valuation extended by a value, is the former applied to the parameters at the valuation.")
    c = Ctx(p, KSPS1_H)
    g = c.get
    sS, sU, sG, sX, sP = [g(x) for x in k57a.leaves_of(KSPS1_H)]
    import k16d as V
    GK = "( G KCons X )"
    gk = c.st("syl2anc", [sG, sX, p.st("kconscl", [], "( ( G e. %s /\\ X e. LW ) -> %s e. %s )" % (D2, GK, D2))], "%s e. %s" % (GK, D2))
    o1 = c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
    o0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    icV = p.st("opex", [], "%s e. _V" % IC)
    e1 = V.kiba_inst(p, c, IC, icV, Pp, sP, "1o", o1, GK, gk)
    e0 = V.kiba_inst(p, c, IC, icV, Pp, sP, "(/)", o0, "G", sG)
    us1V = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % US1)
    LV = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) )" % US1
    kc = lambda r, rl: c.st("syl", [c.st("3jca", [sS, rl, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, r, D2, D3)),
                                    p.st("kict", [p.st("fvex", [], "%s e. _V" % Is), us1V], "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) -> %s = ( ( U ` %s ) ` %s ) )" % (D1, r, D2, D3, KI(IC, W("S", r, "U")), Is, LV))],
                         "%s = ( ( U ` %s ) ` %s )" % (KI(IC, W("S", r, "U")), Is, LV))
    k1, k0 = kc(GK, gk), kc("G", sG)
    HV = "( ( U ` %s ) ` %s )" % (Is, LV)
    W1 = "( w e. _om |-> ( %s ` ( 1o +o w ) ) )" % GK
    W0 = "( w e. _om |-> ( G ` ( (/) +o w ) ) )"
    hv = c.st("a1i", [p.st("fvex", [], "%s e. _V" % HV)], "%s e. _V" % HV)
    w1d = c.st("syl2anc", [gk, o1, p.st("kshncl", [], "( ( %s e. %s /\\ 1o e. _om ) -> %s e. %s )" % (GK, D2, W1, D2))], "%s e. %s" % (W1, D2))
    w0d = c.st("syl2anc", [sG, o0, p.st("kshncl", [], "( ( G e. %s /\\ (/) e. _om ) -> %s e. %s )" % (D2, W0, D2))], "%s e. %s" % (W0, D2))

    def q1(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bP = c2.get("b e. %s" % Pp)
        bo = c2.st("syl2anc", [bP, L(sP, "%s e. _om" % Pp), p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (Pp, Pp))], "b e. _om")
        f1 = V.fvmpt_at(p, c2, "w", W1, lambda w: "( %s ` ( 1o +o %s ) )" % (GK, w), "b", bo, p.st("fvex", [], "( %s ` ( 1o +o b ) ) e. _V" % GK))
        cm = c2.st("syl2anc", [c2.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"), bo, p.st("nnacom", [], "( ( 1o e. _om /\\ b e. _om ) -> ( 1o +o b ) = ( b +o 1o ) )")], "( 1o +o b ) = ( b +o 1o )")
        sb = c2.st("eqtrd", [cm, c2.st("syl", [c2.st("syl", [bo, p.st("nnon", [], "( b e. _om -> b e. On )")], "b e. On"), p.st("oa1suc", [], "( b e. On -> ( b +o 1o ) = suc b )")], "( b +o 1o ) = suc b")], "( 1o +o b ) = suc b")
        f2 = c2.st("fveq2d", [sb], "( %s ` ( 1o +o b ) ) = ( %s ` suc b )" % (GK, GK))
        f3 = c2.st("syl3anc", [L(sG, "G e. %s" % D2), L(sX, "X e. LW"), bo, p.st("kconsvs", [], "( ( G e. %s /\\ X e. LW /\\ b e. _om ) -> ( %s ` suc b ) = ( G ` b ) )" % (D2, GK))], "( %s ` suc b ) = ( G ` b )" % GK)
        f4 = V.fvmpt_at(p, c2, "w", W0, lambda w: "( G ` ( (/) +o %s ) )" % w, "b", bo, p.st("fvex", [], "( G ` ( (/) +o b ) ) e. _V"))
        f5 = c2.st("fveq2d", [c2.st("syl", [bo, p.st("nna0r", [], "( b e. _om -> ( (/) +o b ) = b )")], "( (/) +o b ) = b")], "( G ` ( (/) +o b ) ) = ( G ` b )")
        a = c2.st("eqtrd", [c2.st("eqtrd", [f1, f2], "( %s ` b ) = ( %s ` suc b )" % (W1, GK)), f3], "( %s ` b ) = ( G ` b )" % W1)
        return c2.st("eqtr4d", [a, c2.st("eqtrd", [f4, f5], "( %s ` b ) = ( G ` b )" % W0)], "( %s ` b ) = ( %s ` b )" % (W1, W0))
    pr = ral_intro(p, c, "o", "b", Pp, lambda o: "( %s ` %s ) = ( %s ` %s )" % (W1, o, W0, o), q1)
    x = V.kawext_inst(p, c, Pp, sP, W0, w0d, HV, hv, W1, w1d, pr)
    e1b = c.st("eqtrd", [e1, c.st("syl", [k1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KI(IC, W("S", GK, "U")), HV, "( KAw ` <. %s , <. %s , %s >. >. )" % (KI(IC, W("S", GK, "U")), Pp, W1), "( KAw ` <. %s , <. %s , %s >. >. )" % (HV, Pp, W1)))],
                                  "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(IC, W("S", GK, "U")), Pp, W1, HV, Pp, W1))],
               "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(SPS1, W("S", GK, "U")), HV, Pp, W1))
    e0b = c.st("eqtrd", [e0, c.st("syl", [k0, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KI(IC, W("S", "G", "U")), HV, "( KAw ` <. %s , <. %s , %s >. >. )" % (KI(IC, W("S", "G", "U")), Pp, W0), "( KAw ` <. %s , <. %s , %s >. >. )" % (HV, Pp, W0)))],
                                  "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(IC, W("S", "G", "U")), Pp, W0, HV, Pp, W0))],
               "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(SPS, W("S", "G", "U")), HV, Pp, W0))
    c.st("eqtr4d", [c.st("eqtrd", [e1b, x], "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(SPS1, W("S", GK, "U")), HV, Pp, W0)), e0b], KSPS1)
    p.done()


if __name__ == "__main__":
    gen_kfpcv()
    gen_ktlpi()
    gen_kxtnmc()
    gen_ksps1()
    open("k57j.msrc", "w").write("\n".join(kh.L) + "\n")
