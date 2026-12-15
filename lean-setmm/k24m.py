#!/usr/bin/env python3
"""Step 4b (k24, thirteenth part): helpers for constructor typing.
` kxtfld ` : the value at position ` K ` of a valuation reached through
` N ` binders lies in the domain of binder ` K ` at the valuation of the
earlier ones; ` kvibs ` , ` kfibfd ` : the former's value at a level
valuation and its body; ` kpvpos ` : the valuation of the arguments of a
spine has the value of the argument at each position; ` kutagr ` : ` T `
and ` KUt ` agree off the former's name.  Writes k24m.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, FD, KPS, up
from k13c import rsp_at
from k14c import KPV
from k15b import R0
from k15c import lw1o
from k15d import KIg
from k24a import KXT, SH, KSB, BDy, TF, UT, UTbody, CY, PAR, WT, FIb, VIB, VIBbody
from k24b import Aa, Pp, Qq, Mm, I_, NN, G3, G3R
from k24c import HD, WTH
from k15c import EVu

DMe = lambda e, k: "( 1st ` ( 2nd ` %s ) )" % BDy(e, k)
KXTFLD_H = (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("E e. KEx", "N e. _om", KPS("E", "N")), ("X e. %s" % KXT("E", "N", "S", "R", "T"), "K e. N"))
KXTFLD_C = "( X ` %s ) e. %s" % (KSB("N", "suc K"), KIg(DMe("E", "K"), SH("X", KSB("N", "K")), "T"))


def gen_clsver(name, new, PH, desc):
    """class version of a lemma ( ( N e. _om /\\ o e. N ) -> PH(o) ) with setvar o"""
    p = P(new, desc)
    c = Ctx(p, ("N e. _om", "A e. N"))
    c1 = Ctx(p, "N e. _om")
    c2 = Ctx(p, (c1.t, "o e. N"))
    k = c2.st(name, [], PH("o"))
    al = p.st("ralrimiva", [k], "( N e. _om -> A. o e. N %s )" % PH("o"))
    rsp_at(p, c, "o", "A", "N", PH, c.st("syl", [c.get("N e. _om"), al], "A. o e. N %s" % PH("o")), c.get("A e. N"))
    p.done()


def gen_kxtfld():
    p = P("kxtfld", "The value at position ` K ` of a valuation reached through ` N ` binders lies in the domain of binder ` K ` at the valuation of the earlier binders.")
    c = Ctx(p, KXTFLD_H)
    g = c.get
    sS, sR, sT, eK, nN, kp, xX, kN = (g("S e. %s" % D1), g("R e. %s" % D2), g("T e. %s" % D3), g("E e. KEx"), g("N e. _om"), g(KPS("E", "N")),
                                      g("X e. %s" % KXT("E", "N", "S", "R", "T")), g("K e. N"))
    O = KSB("N", "suc K")
    sre = c.st("syl2anc", [nN, kN, p.st("ksbreg", [], "( ( N e. _om /\\ K e. N ) -> ( %s e. N /\\ %s = K ) )" % (O, KSB("N", "suc %s" % O)))], "( %s e. N /\\ %s = K )" % (O, KSB("N", "suc %s" % O)))
    oN = c.st("simpld", [sre], "%s e. N" % O)
    oo = c.st("syl2anc", [oN, nN, p.st("elnn", [], "( ( %s e. N /\\ N e. _om ) -> %s e. _om )" % (O, O))], "%s e. _om" % O)
    ko = c.st("syl2anc", [kN, nN, p.st("elnn", [], "( ( K e. N /\\ N e. _om ) -> K e. _om )")], "K e. _om")
    sko = c.st("syl", [ko, p.st("peano2", [], "( K e. _om -> suc K e. _om )")], "suc K e. _om")
    inv = c.st("syl2anc", [nN, kN, p.st("ksbinvg", [], "( ( N e. _om /\\ K e. N ) -> ( suc K +o %s ) = N )" % O)], "( suc K +o %s ) = N" % O)
    cm = c.st("syl2anc", [oo, sko, p.st("nnacom", [], "( ( %s e. _om /\\ suc K e. _om ) -> ( %s +o suc K ) = ( suc K +o %s ) )" % (O, O, O))], "( %s +o suc K ) = ( suc K +o %s )" % (O, O))
    osk = c.st("eqtrd", [cm, inv], "( %s +o suc K ) = N" % O)
    HX = "( ( ( S e. %s /\\ R e. %s /\\ T e. %s ) /\\ ( E e. KEx /\\ N e. _om /\\ %s ) ) /\\ ( X e. %s /\\ ( %s e. _om /\\ K e. _om ) /\\ ( %s +o suc K ) = N ) )" % (
        D1, D2, D3, KPS("E", "N"), KXT("E", "N", "S", "R", "T"), O, O)
    SHO = "( w e. _om |-> ( X ` ( suc %s +o w ) ) )" % O
    pt = c.st("syl2anc", [c.st("jca", [c.st("3jca", [sS, sR, sT], "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)), c.st("3jca", [eK, nN, kp], "( E e. KEx /\\ N e. _om /\\ %s )" % KPS("E", "N"))],
                                       "( ( S e. %s /\\ R e. %s /\\ T e. %s ) /\\ ( E e. KEx /\\ N e. _om /\\ %s ) )" % (D1, D2, D3, KPS("E", "N"))),
                          c.st("3jca", [xX, c.st("jca", [oo, ko], "( %s e. _om /\\ K e. _om )" % O), osk], "( X e. %s /\\ ( %s e. _om /\\ K e. _om ) /\\ ( %s +o suc K ) = N )" % (KXT("E", "N", "S", "R", "T"), O, O)),
                          p.st("kxtpt", [], "( %s -> ( X ` %s ) e. ( %s i^i LW ) )" % (HX, O, KIg(DMe("E", "K"), SHO, "T")))], "( X ` %s ) e. ( %s i^i LW )" % (O, KIg(DMe("E", "K"), SHO, "T")))
    p1 = c.st("elin1d", [pt], "( X ` %s ) e. %s" % (O, KIg(DMe("E", "K"), SHO, "T")))
    # KSb ( N , K ) = suc O
    a1 = c.st("syl2anc", [ko, oo, p.st("nnasuc", [], "( ( K e. _om /\\ %s e. _om ) -> ( K +o suc %s ) = suc ( K +o %s ) )" % (O, O, O))], "( K +o suc %s ) = suc ( K +o %s )" % (O, O))
    a2 = c.st("syl2anc", [ko, oo, p.st("nnacom", [], "( ( K e. _om /\\ %s e. _om ) -> ( K +o %s ) = ( %s +o K ) )" % (O, O, O))], "( K +o %s ) = ( %s +o K )" % (O, O))
    a3 = c.st("syl2anc", [oo, ko, p.st("nnasuc", [], "( ( %s e. _om /\\ K e. _om ) -> ( %s +o suc K ) = suc ( %s +o K ) )" % (O, O, O))], "( %s +o suc K ) = suc ( %s +o K )" % (O, O))
    a4 = c.st("eqtr4d", [c.st("eqtrd", [a1, c.st("suceqd", [a2], "suc ( K +o %s ) = suc ( %s +o K )" % (O, O))], "( K +o suc %s ) = suc ( %s +o K )" % (O, O)), a3], "( K +o suc %s ) = ( %s +o suc K )" % (O, O))
    kson = c.st("eqtrd", [a4, osk], "( K +o suc %s ) = N" % O)
    so = c.st("syl", [oo, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (O, O))], "suc %s e. _om" % O)
    ad = c.st("syl2anc", [ko, so, p.st("ksbadd", [], "( ( K e. _om /\\ suc %s e. _om ) -> ( KSb ` <. ( K +o suc %s ) , K >. ) = suc %s )" % (O, O, O))], "( KSb ` <. ( K +o suc %s ) , K >. ) = suc %s" % (O, O))
    kk = c.st("eqtr3d", [c.st("syl", [kson, p.st("!cong", [], "( ( K +o suc %s ) = N -> ( KSb ` <. ( K +o suc %s ) , K >. ) = %s )" % (O, O, KSB("N", "K")))],
                                 "( KSb ` <. ( K +o suc %s ) , K >. ) = %s" % (O, KSB("N", "K"))), ad], "%s = suc %s" % (KSB("N", "K"), O))
    SHv = "( v e. _om |-> ( X ` ( suc %s +o v ) ) )" % O
    e1 = c.st("syl", [kk, p.st("!cong", [], "( %s = suc %s -> %s = %s )" % (KSB("N", "K"), O, SH("X", KSB("N", "K")), SHv))], "%s = %s" % (SH("X", KSB("N", "K")), SHv))
    e2 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = w -> ( X ` ( suc %s +o v ) ) = ( X ` ( suc %s +o w ) ) )" % (O, O))], "%s = %s" % (SHv, SHO))], "%s = %s" % (SHv, SHO))
    e3 = c.st("eqtrd", [e1, e2], "%s = %s" % (SH("X", KSB("N", "K")), SHO))
    i1 = c.st("syl", [e3, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SH("X", KSB("N", "K")), SHO, KIg(DMe("E", "K"), SH("X", KSB("N", "K")), "T"), KIg(DMe("E", "K"), SHO, "T")))],
              "%s = %s" % (KIg(DMe("E", "K"), SH("X", KSB("N", "K")), "T"), KIg(DMe("E", "K"), SHO, "T")))
    c.st("eleqtrrd", [p1, i1], KXTFLD_C)
    p.done()


FI = FIb("D", "S", "T")
CUS = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (Aa, NN, FI, R0)


def gen_kvibs():
    p = P("kvibs", "The value of the type former at a level valuation.")
    c = Ctx(p, ("S e. %s" % D1, "D e. _V", "T e. _V"))
    sS, sD, tV = c.get("S e. %s" % D1), c.get("D e. _V"), c.get("T e. _V")
    vi = c.st("syl2anc", [sD, tV, p.st("kvibval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (VIB("D", "T"), VIBbody("D", "T")))], "%s = %s" % (VIB("D", "T"), VIBbody("D", "T")))
    body_s = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , T >. >. >. >. )" % (Aa, NN, FIb("D", "s", "T"), R0)
    f1 = c.st("fveq1d", [vi], "( %s ` S ) = ( %s ` S )" % (VIB("D", "T"), VIBbody("D", "T")))
    f2 = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (body_s, CUS)), p.st("eqid", [], "%s = %s" % (VIBbody("D", "T"), VIBbody("D", "T"))), p.st("fvex", [], "%s e. _V" % CUS)],
                                  "( S e. %s -> ( %s ` S ) = %s )" % (D1, VIBbody("D", "T"), CUS))], "( %s ` S ) = %s" % (VIBbody("D", "T"), CUS))
    c.st("eqtrd", [f1, f2], "( %s ` S ) = %s" % (VIB("D", "T"), CUS))
    p.done()


KFIBFD_H = (HD[0], HD[1], ((G3, G3R), "%s e. _om" % Mm))


def gen_kfibfd():
    p = P("kfibfd", "The body of the type former's value is a function from valuations to ` LW ` .")
    c = Ctx(p, KFIBFD_H)
    CYz = lambda z: CY("D", "S", "T", z)
    FV = lambda z: "if ( %s = (/) , if ( %s = (/) , (/) , 1o ) , %s )" % (EVu, CYz(z), CYz(z))
    c2 = Ctx(p, (c.t, "z e. %s" % D2))
    zD = c2.get("z e. %s" % D2)
    pz = c2.st("syl2anc", [zD, c2.get("%s e. _om" % Qq), p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, Qq, PAR("D", "z"), D2))], "%s e. %s" % (PAR("D", "z"), D2))
    wlw = kasm.apply(p, c2, "kwtlw", tinst(WTH, {"Z": PAR("D", "z")}), "%s e. LW" % WT("D", "S", "T", PAR("D", "z")), {"%s e. %s" % (PAR("D", "z"), D2): pz})
    ss = kasm.apply(p, c2, "kcyss", (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), "z e. %s" % D2), "%s C_ %s" % (CYz("z"), WT("D", "S", "T", PAR("D", "z"))), {"z e. %s" % D2: zD})
    fl = c2.st("syl3anc", [c2.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ"), wlw, ss,
                           p.st("gruss", [], "( ( LW e. Univ /\\ %s e. LW /\\ %s C_ %s ) -> %s e. LW )" % (WT("D", "S", "T", PAR("D", "z")), CYz("z"), WT("D", "S", "T", PAR("D", "z")), CYz("z")))],
               "%s e. LW" % CYz("z"))
    i1 = c2.st("a1i", [p.st("ifcli", [p.st("lw0", [], "(/) e. LW"), lw1o(p)], "if ( %s = (/) , (/) , 1o ) e. LW" % CYz("z"))], "if ( %s = (/) , (/) , 1o ) e. LW" % CYz("z"))
    fvl = c2.st("ifcld", [i1, fl], "%s e. LW" % FV("z"))
    ff = p.st("fmptd", [fvl, p.st("eqid", [], "%s = %s" % (FI, FI))], "( %s -> %s : %s --> LW )" % (c.H, FI, D2))
    m = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FI, FD, FI, D2))], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FI, FD, FI, D2))
    m2 = c.st("mp2ani", [m, p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2)], "( %s e. %s <-> %s : %s --> LW )" % (FI, FD, FI, D2))
    c.st("mpbird", [ff, m2], "%s e. %s" % (FI, FD))
    p.done()


VVg = "( k e. _om |-> if ( ( G ` k ) e. KEx , %s , (/) ) )" % KIg("( G ` k )", "R", "T")
Z0g = KPV(R0, VVg, "N")
SHGg = "A. o e. N A. k e. N ( ( o +o suc k ) = N -> ( B KAg o ) = ( G ` k ) )"
GKXg = "A. k e. N ( G ` k ) e. KEx"
KPVPOS_H = (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("N e. _om", "G e. _V"), ((SHGg, GKXg), "C e. N"))
KPVPOS_C = "( %s ` C ) = %s" % (Z0g, KIg("( B KAg C )", "R", "T"))


def gen_kpvpos():
    p = P("kpvpos", "The valuation of the arguments of a spine has the value of the argument at each position.")
    c = Ctx(p, KPVPOS_H)
    g = c.get
    sS, sR, sT, nN, sG, shg, gK, cN = g("S e. %s" % D1), g("R e. %s" % D2), g("T e. %s" % D3), g("N e. _om"), g("G e. _V"), g(SHGg), g(GKXg), g("C e. N")
    ex = c.st("syl2anc", [nN, cN, p.st("nnsubsuc", [], "( ( N e. _om /\\ C e. N ) -> E. j e. N ( C +o suc j ) = N )")], "E. j e. N ( C +o suc j ) = N")
    c45 = Ctx(p, (c.t, "j e. N"))
    c5 = Ctx(p, (c45.t, "( C +o suc j ) = N"))
    ch5 = [c.H, c45.H, c5.H]
    M5 = lambda lab, st: up(p, lab, st, ch5)
    jN, cj = c5.get("j e. N"), c5.get("( C +o suc j ) = N")
    nN5 = M5(nN, "N e. _om")
    jo = c5.st("syl2anc", [jN, nN5, p.st("elnn", [], "( ( j e. N /\\ N e. _om ) -> j e. _om )")], "j e. _om")
    co = c5.st("syl2anc", [M5(cN, "C e. N"), nN5, p.st("elnn", [], "( ( C e. N /\\ N e. _om ) -> C e. _om )")], "C e. _om")
    SB = lambda o, k: "( ( %s +o suc %s ) = N -> ( B KAg %s ) = ( G ` %s ) )" % (o, k, o, k)
    r2 = p.st("rspc2v", [p.st("!cong", [], "( o = C -> ( %s <-> %s ) )" % (SB("o", "k"), SB("C", "k"))), p.st("!cong", [], "( k = j -> ( %s <-> %s ) )" % (SB("C", "k"), SB("C", "j")))],
               "( ( C e. N /\\ j e. N ) -> ( %s -> %s ) )" % (SHGg, SB("C", "j")))
    sg = c5.st("mpd", [cj, c5.st("sylc", [c5.st("jca", [M5(cN, "C e. N"), jN], "( C e. N /\\ j e. N )"), M5(shg, SHGg), r2], SB("C", "j"))], "( B KAg C ) = ( G ` j )")
    gj = rsp_at(p, c5, "k", "j", "N", lambda k: "( G ` %s ) e. KEx" % k, M5(gK, GKXg), jN)
    ITk = lambda k: "if ( ( G ` %s ) e. KEx , %s , (/) )" % (k, KIg("( G ` %s )" % k, "R", "T"))
    vv1 = c5.st("syl", [jo, p.st("fvmpt", [p.st("!cong", [], "( k = j -> %s = %s )" % (ITk("k"), ITk("j"))), p.st("eqid", [], "%s = %s" % (VVg, VVg)),
                                           p.st("ifex", [p.st("fvex", [], "%s e. _V" % KIg("( G ` j )", "R", "T")), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITk("j"))],
                                    "( j e. _om -> ( %s ` j ) = %s )" % (VVg, ITk("j")))], "( %s ` j ) = %s" % (VVg, ITk("j")))
    vvj = c5.st("eqtrd", [vv1, c5.st("iftrued", [gj], "%s = %s" % (ITk("j"), KIg("( G ` j )", "R", "T")))], "( %s ` j ) = %s" % (VVg, KIg("( G ` j )", "R", "T")))
    vvD = c5.st("syl2anc", [c5.st("3jca", [M5(sS, "S e. %s" % D1), M5(sR, "R e. %s" % D2), M5(sT, "T e. %s" % D3)], "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)), M5(sG, "G e. _V"),
                            p.st("kvvd2", [], "( ( ( S e. %s /\\ R e. %s /\\ T e. %s ) /\\ G e. _V ) -> %s e. %s )" % (D1, D2, D3, VVg, D2))], "%s e. %s" % (VVg, D2))
    r0 = c5.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    zj = c5.st("syl3anc", [c5.st("jca", [r0, vvD], "( %s e. %s /\\ %s e. %s )" % (R0, D2, VVg, D2)), c5.st("3jca", [nN5, co, jo], "( N e. _om /\\ C e. _om /\\ j e. _om )"), cj,
                           p.st("kppat", [], "( ( ( %s e. %s /\\ %s e. %s ) /\\ ( N e. _om /\\ C e. _om /\\ j e. _om ) /\\ ( C +o suc j ) = N ) -> ( %s ` C ) = ( %s ` j ) )" % (R0, D2, VVg, D2, Z0g, VVg))],
               "( %s ` C ) = ( %s ` j )" % (Z0g, VVg))
    kia = c5.st("fveq1d", [c5.st("fveq2d", [sg], "( KI ` ( B KAg C ) ) = ( KI ` ( G ` j ) )")], "%s = %s" % (KIg("( B KAg C )", "R", "T"), KIg("( G ` j )", "R", "T")))
    pc = c5.st("eqtr4d", [c5.st("eqtrd", [zj, vvj], "( %s ` C ) = %s" % (Z0g, KIg("( G ` j )", "R", "T"))), kia], KPVPOS_C)
    r = p.st("rexlimdva", [p.st("ex", [pc], "( %s -> ( ( C +o suc j ) = N -> %s ) )" % (c45.H, KPVPOS_C))], "( %s -> ( E. j e. N ( C +o suc j ) = N -> %s ) )" % (c.H, KPVPOS_C))
    c.st("mpd", [ex, r], KPVPOS_C)
    p.done()


UTt = UT("D", "T")


def gen_kutagr():
    p = P("kutagr", "The constant values ` T ` and ` KUt ` agree on a set of names without the former's name.")
    c = Ctx(p, (("D e. _V", "T e. _V"), ("Y e. ~P _om", "-. %s e. Y" % I_)))
    sD, tV, sY, nI = c.get("D e. _V"), c.get("T e. _V"), c.get("Y e. ~P _om"), c.get("-. %s e. Y" % I_)
    uv = c.st("syl2anc", [sD, tV, p.st("kutval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (UTt, UTbody("D", "T")))], "%s = %s" % (UTt, UTbody("D", "T")))
    c2 = Ctx(p, (c.t, "o e. Y"))
    ch = [c.H, c2.H]
    oY = c2.get("o e. Y")
    oo = c2.st("sseldd", [c2.st("syl", [up(p, sY, "Y e. ~P _om", ch), p.st("elpwi", [], "( Y e. ~P _om -> Y C_ _om )")], "Y C_ _om"), oY], "o e. _om")
    ne = c2.st("syl2anc", [oY, up(p, nI, "-. %s e. Y" % I_, ch), p.st("nelneq", [], "( ( o e. Y /\\ -. %s e. Y ) -> -. o = %s )" % (I_, I_))], "-. o = %s" % I_)
    IT = lambda n: "if ( %s = %s , %s , ( T ` %s ) )" % (n, I_, TF("D", "T"), n)
    f1 = c2.st("fveq1d", [up(p, uv, "%s = %s" % (UTt, UTbody("D", "T")), ch)], "( %s ` o ) = ( %s ` o )" % (UTt, UTbody("D", "T")))
    f2 = c2.st("syl", [oo, p.st("fvmpt", [p.st("!cong", [], "( n = o -> %s = %s )" % (IT("n"), IT("o"))), p.st("eqid", [], "%s = %s" % (UTbody("D", "T"), UTbody("D", "T"))),
                                          p.st("ifex", [p.st("fvex", [], "%s e. _V" % TF("D", "T")), p.st("fvex", [], "( T ` o ) e. _V")], "%s e. _V" % IT("o"))],
                                   "( o e. _om -> ( %s ` o ) = %s )" % (UTbody("D", "T"), IT("o")))], "( %s ` o ) = %s" % (UTbody("D", "T"), IT("o")))
    f3 = c2.st("iffalsed", [ne], "%s = ( T ` o )" % IT("o"))
    e = c2.st("eqtr2d", [c2.st("eqtrd", [f1, f2], "( %s ` o ) = %s" % (UTt, IT("o"))), f3], "( T ` o ) = ( %s ` o )" % UTt)
    p.st("ralrimiva", [e], "( %s -> A. o e. Y ( T ` o ) = ( %s ` o ) )" % (c.H, UTt))
    p.done()


if __name__ == "__main__":
    gen_clsver("ksbre", "ksbreg", lambda o: "( %s e. N /\\ %s = %s )" % (KSB("N", "suc %s" % o), KSB("N", "suc %s" % KSB("N", "suc %s" % o)), o), "Removing ` A + 1 ` from ` N ` and then the rest gives ` A ` back.")
    gen_clsver("ksbinv", "ksbinvg", lambda o: "( suc %s +o %s ) = N" % (o, KSB("N", "suc %s" % o)), "Adding back what remains after removing ` A + 1 ` from ` N ` .")
    gen_kxtfld()
    gen_kvibs()
    gen_kfibfd()
    gen_kpvpos()
    gen_kutagr()
    open("k24m.msrc", "w").write("\n".join(kh.L) + "\n")
    print("wrote k24m.msrc")
