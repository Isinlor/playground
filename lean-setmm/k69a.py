#!/usr/bin/env python3
"""Step 4d (k69, first part): helpers for KTo's onto direction (v1).
krbsh (a valuation rebased onto ` R ` after ` N ` values is a valuation with
shift ` R ` ), krbrb (rebasing twice after ` N ` values, onto the original's
shift, gives back the original), kpfsh (the valuation of the first ` K `
binders read off a valuation whose shift by ` N ` is ` R ` has shift ` R `
by ` K ` ), kmrx0 (with formers without indices, a label's root index value
is its former with no index values), konpre (` KTo ` 's preimage among the
coherent trees of an auxiliary former, by ` ktoinj ` : the restricted
description of the unique tree).  Writes k69a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from k13b import D2, up
from k13c import ral_intro, rsp_at
from k40a import MRX
from k41h import Os
from k63b import PF
from k64b import RB
from k66b import KTOIN_H, COt, RF, RXt, KTO
from k24a import ROOT
from k67c import MINJ, HI, HIP, KTOINJ_H, KTOINJ_C
del kh.L[:]

VNI = "A. e e. dom ( 1st ` D ) ( 2nd ` ( 2nd ` ( ( 1st ` D ) ` e ) ) ) = (/)"
RBV = RB("V", "N", "R")
KRBSH_C = "( %s e. %s /\\ A. w e. _om ( %s ` ( N +o w ) ) = ( R ` w ) /\\ A. x e. N ( %s ` x ) = ( V ` x ) )" % (RBV, D2, RBV, RBV)
SHV = "A. w e. _om ( V ` ( N +o w ) ) = ( R ` w )"
AGW = "A. x e. N ( W ` x ) = ( V ` x )"
KRBRB_H = (("V e. %s" % D2, "N e. _om"), (SHV, AGW))
KRBRB_C = "%s = V" % RB("W", "N", "R")
PFK = PF("K")
SHZ = "A. w e. _om ( Z ` ( N +o w ) ) = ( R ` w )"
KPFSH_C = "( %s e. %s /\\ A. w e. _om ( %s ` ( K +o w ) ) = ( R ` w ) )" % (PFK, D2, PFK)
RXA = MRX("D", "S", "T", "Z", "A")
KMRX0_H = ((("D e. _V", "S e. _V"), ("T e. _V", "Z e. _V", "A e. _V")), (VNI, "( 1st ` %s ) e. dom ( 1st ` D )" % RXA))
KMRX0_C = "%s = <. ( 1st ` %s ) , (/) >." % (RXA, RXA)
PHI = lambda t: "( %s = B /\\ %s = P )" % (RF(t), KTO(t))
PIV = "( iota_ t' e. %s %s )" % (COt, PHI("t'"))
KONPRE_H = (KTOIN_H, MINJ, ("-. B e. N", "E. v e. %s %s" % (COt, PHI("v"))))
KONPRE_C = "( %s e. %s /\\ %s )" % (PIV, COt, PHI(PIV))


def gen_krbsh():
    p = P("krbsh", "A valuation rebased onto ` R ` after its first ` N ` values is a valuation whose shift by ` N ` is ` R ` .")
    c = Ctx(p, ("V e. %s" % D2, "R e. %s" % D2, "N e. _om"))
    g = c.get
    vD, rD, nO = g("V e. %s" % D2), g("R e. %s" % D2), g("N e. _om")
    IFu = "if ( u e. N , ( V ` u ) , ( R ` ( KSb ` <. u , N >. ) ) )"
    cu = Ctx(p, (c.t, "u e. _om"))
    il = cu.st("ifcld", [cu.st("syl", [up(p, vD, "V e. %s" % D2, [c.H, cu.H]), p.st("kfvlw", [], "( V e. %s -> ( V ` u ) e. LW )" % D2)], "( V ` u ) e. LW"),
                         cu.st("syl", [up(p, rD, "R e. %s" % D2, [c.H, cu.H]), p.st("kfvlw", [], "( R e. %s -> ( R ` ( KSb ` <. u , N >. ) ) e. LW )" % D2)], "( R ` ( KSb ` <. u , N >. ) ) e. LW")],
                 "%s e. LW" % IFu)
    fm = p.st("fmptd", [il, p.st("eqid", [], "%s = %s" % (RBV, RBV))], "( %s -> %s : _om --> LW )" % (c.H, RBV))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"),
                        p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (RBV, D2, RBV))], "( %s e. %s <-> %s : _om --> LW )" % (RBV, D2, RBV))
    rbd = c.st("mpbird", [fm, c.st("a1i", [em], "( %s e. %s <-> %s : _om --> LW )" % (RBV, D2, RBV))], "%s e. %s" % (RBV, D2))
    NW = "( N +o w )"
    IFn = "if ( %s e. N , ( V ` %s ) , ( R ` ( KSb ` <. %s , N >. ) ) )" % (NW, NW, NW)

    def sh(cw):
        L = lambda lab, st: up(p, lab, st, [c.H, cw.H])
        wO = cw.get("w e. _om")
        nwO = cw.st("syl2anc", [L(nO, "N e. _om"), wO, p.st("nnacl", [], "( ( N e. _om /\\ w e. _om ) -> %s e. _om )" % NW)], "%s e. _om" % NW)
        fv = cw.st("syl2anc", [nwO, cw.st("a1i", [p.st("ifex", [p.st("fvex", [], "( V ` %s ) e. _V" % NW), p.st("fvex", [], "( R ` ( KSb ` <. %s , N >. ) ) e. _V" % NW)], "%s e. _V" % IFn)], "%s e. _V" % IFn),
                               p.st("fvmptg", [p.st("!cong", [], "( u = %s -> %s = %s )" % (NW, IFu, IFn)), p.st("eqid", [], "%s = %s" % (RBV, RBV))],
                                    "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (NW, IFn, RBV, NW, IFn))], "( %s ` %s ) = %s" % (RBV, NW, IFn))
        ss = cw.st("syl2anc", [L(nO, "N e. _om"), wO, p.st("nnaword1", [], "( ( N e. _om /\\ w e. _om ) -> N C_ %s )" % NW)], "N C_ %s" % NW)
        ni = cw.st("mpbid", [ss, cw.st("syl2anc", [cw.st("syl", [L(nO, "N e. _om"), p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"),
                                                   cw.st("syl", [nwO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NW, NW))], "Ord %s" % NW),
                                                   p.st("ordtri1", [], "( ( Ord N /\\ Ord %s ) -> ( N C_ %s <-> -. %s e. N ) )" % (NW, NW, NW))], "( N C_ %s <-> -. %s e. N )" % (NW, NW))], "-. %s e. N" % NW)
        f2 = cw.st("iffalsed", [ni], "%s = ( R ` ( KSb ` <. %s , N >. ) )" % (IFn, NW))
        ka = cw.st("fveq2d", [cw.st("syl2anc", [L(nO, "N e. _om"), wO, p.st("ksbadd", [], "( ( N e. _om /\\ w e. _om ) -> ( KSb ` <. %s , N >. ) = w )" % NW)], "( KSb ` <. %s , N >. ) = w" % NW)],
                   "( R ` ( KSb ` <. %s , N >. ) ) = ( R ` w )" % NW)
        return cw.st("eqtrd", [cw.st("eqtrd", [fv, f2], "( %s ` %s ) = ( R ` ( KSb ` <. %s , N >. ) )" % (RBV, NW, NW)), ka], "( %s ` %s ) = ( R ` w )" % (RBV, NW))
    shl = ral_intro(p, c, "w", "w", "_om", lambda w: "( %s ` ( N +o %s ) ) = ( R ` %s )" % (RBV, w, w), sh)
    IFx = "if ( x e. N , ( V ` x ) , ( R ` ( KSb ` <. x , N >. ) ) )"

    def ag(cx):
        xN = cx.get("x e. N")
        xO = cx.st("syl2anc", [xN, up(p, nO, "N e. _om", [c.H, cx.H]), p.st("elnn", [], "( ( x e. N /\\ N e. _om ) -> x e. _om )")], "x e. _om")
        fv = cx.st("syl2anc", [xO, cx.st("a1i", [p.st("ifex", [p.st("fvex", [], "( V ` x ) e. _V"), p.st("fvex", [], "( R ` ( KSb ` <. x , N >. ) ) e. _V")], "%s e. _V" % IFx)], "%s e. _V" % IFx),
                               p.st("fvmptg", [p.st("!cong", [], "( u = x -> %s = %s )" % (IFu, IFx)), p.st("eqid", [], "%s = %s" % (RBV, RBV))],
                                    "( ( x e. _om /\\ %s e. _V ) -> ( %s ` x ) = %s )" % (IFx, RBV, IFx))], "( %s ` x ) = %s" % (RBV, IFx))
        return cx.st("eqtrd", [fv, cx.st("iftrued", [xN], "%s = ( V ` x )" % IFx)], "( %s ` x ) = ( V ` x )" % RBV)
    agl = ral_intro(p, c, "x", "x", "N", lambda x: "( %s ` %s ) = ( V ` %s )" % (RBV, x, x), ag)
    c.st("3jca", [rbd, shl, agl], KRBSH_C)
    p.done()


def gen_krbrb():
    p = P("krbrb", "A valuation agreeing with ` V ` below ` N ` , rebased after ` N ` values onto the shift of ` V ` by ` N ` , is ` V ` .")
    c = Ctx(p, KRBRB_H)
    g = c.get
    vD, nO, shv, agw = g("V e. %s" % D2), g("N e. _om"), g(SHV), g(AGW)
    RB2 = RB("W", "N", "R")
    IF2 = "if ( u e. N , ( W ` u ) , ( R ` ( KSb ` <. u , N >. ) ) )"
    cu = Ctx(p, (c.t, "u e. _om"))
    uO = cu.get("u e. _om")
    # u e. N
    ci = Ctx(p, (cu.t, "u e. N"))
    uN = ci.get("u e. N")
    wv = rsp_at(p, ci, "x", "u", "N", lambda x: "( W ` %s ) = ( V ` %s )" % (x, x), up(p, agw, AGW, [c.H, cu.H, ci.H]), uN)
    t1 = ci.st("eqtrd", [ci.st("iftrued", [uN], "%s = ( W ` u )" % IF2), wv], "%s = ( V ` u )" % IF2)
    # -. u e. N : u = N + x
    cn = Ctx(p, (cu.t, "-. u e. N"))
    Ln = lambda lab, st: up(p, lab, st, [c.H, cu.H, cn.H])
    nu = cn.get("-. u e. N")
    uOn = up(p, uO, "u e. _om", [cu.H, cn.H])
    nss = cn.st("mpbird", [nu, cn.st("syl2anc", [cn.st("syl", [Ln(nO, "N e. _om"), p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), cn.st("syl", [uOn, p.st("nnord", [], "( u e. _om -> Ord u )")], "Ord u"),
                                                 p.st("ordtri1", [], "( ( Ord N /\\ Ord u ) -> ( N C_ u <-> -. u e. N ) )")], "( N C_ u <-> -. u e. N )")], "N C_ u")
    ex = cn.st("mpbid", [nss, cn.st("syl2anc", [Ln(nO, "N e. _om"), uOn, p.st("nnawordex", [], "( ( N e. _om /\\ u e. _om ) -> ( N C_ u <-> E. y e. _om ( N +o y ) = u ) )")], "( N C_ u <-> E. y e. _om ( N +o y ) = u )")],
               "E. y e. _om ( N +o y ) = u")
    cx = Ctx(p, ((cn.t, "y e. _om"), "( N +o y ) = u"))
    Lx = lambda lab, st: up(p, lab, st, [c.H, cu.H, cn.H, cx.H])
    xO, nxu = cx.get("y e. _om"), cx.get("( N +o y ) = u")
    kx = cx.st("eqtr3d", [cx.st("fveq2d", [cx.st("opeq1d", [nxu], "<. ( N +o y ) , N >. = <. u , N >.")], "( KSb ` <. ( N +o y ) , N >. ) = ( KSb ` <. u , N >. )"),
                          cx.st("syl2anc", [Lx(nO, "N e. _om"), xO, p.st("ksbadd", [], "( ( N e. _om /\\ y e. _om ) -> ( KSb ` <. ( N +o y ) , N >. ) = y )")], "( KSb ` <. ( N +o y ) , N >. ) = y")],
               "( KSb ` <. u , N >. ) = y")
    rx = rsp_at(p, cx, "w", "y", "_om", lambda w: "( V ` ( N +o %s ) ) = ( R ` %s )" % (w, w), Lx(shv, SHV), xO)
    vx = cx.st("eqtr4d", [cx.st("fveq2d", [kx], "( R ` ( KSb ` <. u , N >. ) ) = ( R ` y )"), rx], "( R ` ( KSb ` <. u , N >. ) ) = ( V ` ( N +o y ) )")
    vu = cx.st("eqtrd", [vx, cx.st("fveq2d", [nxu], "( V ` ( N +o y ) ) = ( V ` u )")], "( R ` ( KSb ` <. u , N >. ) ) = ( V ` u )")
    rl = p.st("rexlimdva", [p.st("ex", [vu], "( ( %s /\\ y e. _om ) -> ( ( N +o y ) = u -> ( R ` ( KSb ` <. u , N >. ) ) = ( V ` u ) ) )" % cn.H)],
              "( %s -> ( E. y e. _om ( N +o y ) = u -> ( R ` ( KSb ` <. u , N >. ) ) = ( V ` u ) ) )" % cn.H)
    t2 = cn.st("eqtrd", [cn.st("iffalsed", [nu], "%s = ( R ` ( KSb ` <. u , N >. ) )" % IF2), cn.st("mpd", [ex, rl], "( R ` ( KSb ` <. u , N >. ) ) = ( V ` u )")], "%s = ( V ` u )" % IF2)
    t = p.st("pm2.61dan", [t1, t2], "( %s -> %s = ( V ` u ) )" % (cu.H, IF2))
    mq = p.st("mpteq2dva", [t], "( %s -> %s = ( u e. _om |-> ( V ` u ) ) )" % (c.H, RB2))
    vf = c.st("syl", [vD, p.st("elmapi", [], "( V e. %s -> V : _om --> LW )" % D2)], "V : _om --> LW")
    v5 = c.st("sylib", [c.st("ffnd", [vf], "V Fn _om"), p.st("dffn5", [], "( V Fn _om <-> V = ( u e. _om |-> ( V ` u ) ) )")], "V = ( u e. _om |-> ( V ` u ) )")
    c.st("eqtr4d", [mq, v5], KRBRB_C)
    p.done()


def gen_kpfsh():
    p = P("kpfsh", "The valuation of the first ` K ` binders read off a valuation whose shift by ` N ` is ` R ` is a valuation whose shift by ` K ` is ` R ` .")
    c = Ctx(p, (("Z e. %s" % D2, "N e. _om"), ("K e. N", SHZ)))
    g = c.get
    zD, nO, kN, shz = g("Z e. %s" % D2), g("N e. _om"), g("K e. N"), g(SHZ)
    KG = "( KSb ` <. N , K >. )"
    kg = c.st("syl2anc", [nO, kN, p.st("ksbkg", [], "( ( N e. _om /\\ K e. N ) -> ( %s e. _om /\\ ( K +o %s ) = N ) )" % (KG, KG))], "( %s e. _om /\\ ( K +o %s ) = N )" % (KG, KG))
    kgO = c.st("simpld", [kg], "%s e. _om" % KG)
    kO = c.st("syl2anc", [kN, nO, p.st("elnn", [], "( ( K e. N /\\ N e. _om ) -> K e. _om )")], "K e. _om")
    PW = "( w e. _om |-> ( Z ` ( %s +o w ) ) )" % KG
    pw = c.st("syl2anc", [zD, kgO, p.st("kshncl", [], "( ( Z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, KG, PW, D2))], "%s e. %s" % (PW, D2))
    cbw = p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( Z ` ( %s +o w ) ) = ( Z ` ( %s +o v ) ) )" % (KG, KG))], "%s = %s" % (PW, PFK))
    pfd = c.st("eqeltrrd", [c.st("a1i", [cbw], "%s = %s" % (PW, PFK)), pw], "%s e. %s" % (PFK, D2))
    KW = "( K +o s )"
    ZV = lambda x: "( Z ` ( %s +o %s ) )" % (KG, x)

    def sh(cw):
        L = lambda lab, st: up(p, lab, st, [c.H, cw.H])
        wO = cw.get("s e. _om")
        kwO = cw.st("syl2anc", [L(kO, "K e. _om"), wO, p.st("nnacl", [], "( ( K e. _om /\\ s e. _om ) -> %s e. _om )" % KW)], "%s e. _om" % KW)
        f1 = cw.st("syl2anc", [kwO, cw.st("a1i", [p.st("fvex", [], "%s e. _V" % ZV(KW))], "%s e. _V" % ZV(KW)),
                               p.st("fvmptg", [p.st("!cong", [], "( v = %s -> %s = %s )" % (KW, ZV("v"), ZV(KW))), p.st("eqid", [], "%s = %s" % (PFK, PFK))],
                                    "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (KW, ZV(KW), PFK, KW, ZV(KW)))], "( %s ` %s ) = %s" % (PFK, KW, ZV(KW)))
        a1 = cw.st("syl3anc", [L(kgO, "%s e. _om" % KG), L(kO, "K e. _om"), wO, p.st("nnaass", [], "( ( %s e. _om /\\ K e. _om /\\ s e. _om ) -> ( ( %s +o K ) +o s ) = ( %s +o %s ) )" % (KG, KG, KG, KW))],
                   "( ( %s +o K ) +o s ) = ( %s +o %s )" % (KG, KG, KW))
        a2 = cw.st("eqtrd", [cw.st("syl2anc", [L(kgO, "%s e. _om" % KG), L(kO, "K e. _om"), p.st("nnacom", [], "( ( %s e. _om /\\ K e. _om ) -> ( %s +o K ) = ( K +o %s ) )" % (KG, KG, KG))], "( %s +o K ) = ( K +o %s )" % (KG, KG)),
                             L(c.st("simprd", [kg], "( K +o %s ) = N" % KG), "( K +o %s ) = N" % KG)], "( %s +o K ) = N" % KG)
        a3 = cw.st("eqtr3d", [a1, cw.st("oveq1d", [a2], "( ( %s +o K ) +o s ) = ( N +o s )" % KG)], "( %s +o %s ) = ( N +o s )" % (KG, KW))
        zs = rsp_at(p, cw, "w", "s", "_om", lambda w: "( Z ` ( N +o %s ) ) = ( R ` %s )" % (w, w), L(shz, SHZ), wO)
        f2 = cw.st("eqtrd", [cw.st("fveq2d", [a3], "%s = ( Z ` ( N +o s ) )" % ZV(KW)), zs], "%s = ( R ` s )" % ZV(KW))
        return cw.st("eqtrd", [f1, f2], "( %s ` %s ) = ( R ` s )" % (PFK, KW))
    shl = ral_intro(p, c, "w", "s", "_om", lambda w: "( %s ` ( K +o %s ) ) = ( R ` %s )" % (PFK, w, w), sh)
    c.st("jca", [pfd, shl], KPFSH_C)
    p.done()


def gen_kmrx0():
    p = P("kmrx0", "When no former of a mutual block has indices, a label's root index value is its former with no index values.")
    c = Ctx(p, KMRX0_H)
    g = c.get
    OA = Os("( 1st ` A )")
    QA = "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) )" % OA
    rv = c.st("syl23anc", [g("D e. _V"), g("S e. _V"), g("T e. _V"), g("Z e. _V"), g("A e. _V"),
                           p.st("kmrxval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ A e. _V ) ) -> %s = %s )" % (RXA, k40a_body()))], "%s = %s" % (RXA, k40a_body()))
    BODY = k40a_body()
    MP = BODY[len("<. %s , " % OA):-3]
    assert BODY == "<. %s , %s >." % (OA, MP) and MP.startswith("( i e. %s |-> " % QA)
    o1 = c.st("eqtrd", [c.st("fveq2d", [rv], "( 1st ` %s ) = ( 1st ` %s )" % (RXA, BODY)),
                        c.st("a1i", [p.st("op1st", [p.st("fvex", [], "%s e. _V" % OA), kh.mptex(p, MP)], "( 1st ` %s ) = %s" % (BODY, OA))], "( 1st ` %s ) = %s" % (BODY, OA))],
               "( 1st ` %s ) = %s" % (RXA, OA))
    oD = c.st("eqeltrrd", [o1, g("( 1st ` %s ) e. dom ( 1st ` D )" % RXA)], "%s e. dom ( 1st ` D )" % OA)
    q0 = rsp_at(p, c, "e", OA, "dom ( 1st ` D )", lambda e: "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) ) = (/)" % e, g(VNI), oD)
    MP0 = MP.replace(QA, "(/)")
    assert MP0.startswith("( i e. (/) |-> ")
    m0 = c.st("eqtrd", [c.st("syl", [q0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (QA, MP, MP0))], "%s = %s" % (MP, MP0)), c.st("a1i", [p.st("mpt0", [], "%s = (/)" % MP0)], "%s = (/)" % MP0)],
               "%s = (/)" % MP)
    b0 = c.st("syl", [m0, p.st("!cong", [], "( %s = (/) -> %s = <. %s , (/) >. )" % (MP, BODY, OA))], "%s = <. %s , (/) >." % (BODY, OA))
    b1 = c.st("syl", [o1, p.st("!cong", [], "( ( 1st ` %s ) = %s -> <. ( 1st ` %s ) , (/) >. = <. %s , (/) >. )" % (RXA, OA, RXA, OA))], "<. ( 1st ` %s ) , (/) >. = <. %s , (/) >." % (RXA, OA))
    c.st("eqtr4d", [c.st("eqtrd", [rv, b0], "%s = <. %s , (/) >." % (RXA, OA)), b1], KMRX0_C)
    p.done()


def k40a_body():
    from k40a import MRXbody
    return MRXbody("D", "S", "T", "Z", "A")


def gen_konpre():
    p = P("konpre", "v1: when some coherent tree of the auxiliary former ` B ` converts to ` P ` , the unique one does.")
    c = Ctx(p, KONPRE_H)
    g = c.get
    assert "t'" not in set(tstr(KTOIN_H).split()) | set(MINJ.split()) and "r'" not in set(tstr(KTOIN_H).split()) | set(MINJ.split())
    kin = kasm.apply(p, c, "ktoinj", KTOINJ_H, KTOINJ_C, {})
    nB = g("-. B e. N")
    ex = c.st("sylib", [g("E. v e. %s %s" % (COt, PHI("v"))), p.st("cbvrexvw", [p.st("!cong", [], "( v = t' -> ( %s <-> %s ) )" % (PHI("v"), PHI("t'")))],
                                                                          "( E. v e. %s %s <-> E. t' e. %s %s )" % (COt, PHI("v"), COt, PHI("t'")))], "E. t' e. %s %s" % (COt, PHI("t'")))
    # at most one
    ca = Ctx(p, (c.t, ("t' e. %s" % COt, "r' e. %s" % COt)))
    La = lambda lab, st: up(p, lab, st, [c.H, ca.H])
    cb = Ctx(p, (ca.t, (PHI("t'"), PHI("r'"))))
    Lb = lambda lab, st: up(p, lab, st, [c.H, ca.H, cb.H])
    tC = up(p, ca.get("t' e. %s" % COt), "t' e. %s" % COt, [ca.H, cb.H])
    sC = up(p, ca.get("r' e. %s" % COt), "r' e. %s" % COt, [ca.H, cb.H])
    pt, ps = cb.get(PHI("t'")), cb.get(PHI("r'"))
    tH = cb.st("sseldd", [Lb(kin, KTOINJ_C), tC], "t' e. %s" % HI)
    el = p.st("elabg", [p.st("!cong", [], "( w = t' -> ( %s <-> %s ) )" % (HIP("w"), HIP("t'")))], "( t' e. _V -> ( t' e. %s <-> %s ) )" % (HI, HIP("t'")))
    hp = cb.st("mpbid", [tH, cb.st("a1i", [p.st("ax-mp", [p.st("vex", [], "t' e. _V"), el], "( t' e. %s <-> %s )" % (HI, HIP("t'")))], "( t' e. %s <-> %s )" % (HI, HIP("t'")))], HIP("t'"))
    rfB = cb.st("simpld", [pt], "%s = B" % RF("t'"))
    nR = cb.st("mtbird", [Lb(nB, "-. B e. N"), cb.st("eleq1d", [rfB], "( %s e. N <-> B e. N )" % RF("t'"))], "-. %s e. N" % RF("t'"))
    AV = "A. v e. %s ( ( %s = %s /\\ %s = %s ) -> v = t' )" % (COt, RF("v"), RF("t'"), KTO("v"), KTO("t'"))
    av = cb.st("mpd", [nR, hp], AV)
    sv = rsp_at(p, cb, "v", "r'", COt, lambda v: "( ( %s = %s /\\ %s = %s ) -> %s = t' )" % (RF(v), RF("t'"), KTO(v), KTO("t'"), v), av, sC)
    e1 = cb.st("eqtr4d", [cb.st("simpld", [ps], "%s = B" % RF("r'")), rfB], "%s = %s" % (RF("r'"), RF("t'")))
    e2 = cb.st("eqtr4d", [cb.st("simprd", [ps], "%s = P" % KTO("r'")), cb.st("simprd", [pt], "%s = P" % KTO("t'"))], "%s = %s" % (KTO("r'"), KTO("t'")))
    st = cb.st("mpd", [cb.st("jca", [e1, e2], "( %s = %s /\\ %s = %s )" % (RF("r'"), RF("t'"), KTO("r'"), KTO("t'"))), sv], "r' = t'")
    ts = cb.st("eqcomd", [st], "t' = r'")
    im = p.st("ex", [ts], "( %s -> ( ( %s /\\ %s ) -> t' = r' ) )" % (ca.H, PHI("t'"), PHI("r'")))
    r2 = p.st("ralrimivva", [im], "( %s -> A. t' e. %s A. r' e. %s ( ( %s /\\ %s ) -> t' = r' ) )" % (c.H, COt, COt, PHI("t'"), PHI("r'")))
    mo = p.st("rmo4", [p.st("!cong", [], "( t' = r' -> ( %s <-> %s ) )" % (PHI("t'"), PHI("r'")))],
              "( E* t' e. %s %s <-> A. t' e. %s A. r' e. %s ( ( %s /\\ %s ) -> t' = r' ) )" % (COt, PHI("t'"), COt, COt, PHI("t'"), PHI("r'")))
    rmo = c.st("sylibr", [r2, mo], "E* t' e. %s %s" % (COt, PHI("t'")))
    reu = c.st("sylibr", [c.st("jca", [ex, rmo], "( E. t' e. %s %s /\\ E* t' e. %s %s )" % (COt, PHI("t'"), COt, PHI("t'"))),
                          p.st("reu5", [], "( E! t' e. %s %s <-> ( E. t' e. %s %s /\\ E* t' e. %s %s ) )" % (COt, PHI("t'"), COt, PHI("t'"), COt, PHI("t'")))], "E! t' e. %s %s" % (COt, PHI("t'")))
    RAB = "{ t' e. %s | %s }" % (COt, PHI("t'"))
    RAB2 = "{ r' e. %s | %s }" % (COt, PHI("r'"))
    rc = c.st("syl", [reu, p.st("riotacl2", [], "( E! t' e. %s %s -> %s e. %s )" % (COt, PHI("t'"), PIV, RAB))], "%s e. %s" % (PIV, RAB))
    cr = p.st("cbvrabv", [p.st("!cong", [], "( t' = r' -> ( %s <-> %s ) )" % (PHI("t'"), PHI("r'")))], "%s = %s" % (RAB, RAB2))
    rc2 = c.st("eleqtrd", [rc, c.st("a1i", [cr], "%s = %s" % (RAB, RAB2))], "%s e. %s" % (PIV, RAB2))
    er = p.st("elrab", [p.st("!cong", [], "( r' = %s -> ( %s <-> %s ) )" % (PIV, PHI("r'"), PHI(PIV)))], "( %s e. %s <-> %s )" % (PIV, RAB2, KONPRE_C))
    c.st("sylib", [rc2, er], KONPRE_C)
    p.done()


if __name__ == "__main__":
    gen_krbsh()
    gen_krbrb()
    gen_kpfsh()
    gen_kmrx0()
    gen_konpre()
    open("k69a.msrc", "w").write("\n".join(kh.L) + "\n")
