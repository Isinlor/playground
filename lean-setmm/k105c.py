#!/usr/bin/env python3
"""v3 (k105, third part): the conversion of a minor premise with
parameters (k95b's ` krcvnxw ` , ` krcvnw ` ): the hypotheses on the
fields' domains ( ` A1 ` , ` A2 ` ) and on the induction hypotheses'
motives ( ` B2 ` ) are asked only at valuations whose shift by the binder
holds the parameters' valuation ` Z ` from ` I ` on ( ` SHI ` ), as the
bases do ( ` A ` at ` U ` , ` B ` at ` V ` , from ` I ` on).  Writes k105c.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, up, trep
from k13c import rsp_at, ral_intro
from k16a import BD
from k63a import D1, D2, D3, CV, DM_
from k63b import PF
from k64b import RB, KXTCNVR_H, KXTCNVR_C
from k71a import KCUCONV_H, KCUCONV_C
del kh.L[:]

KTW = k92b.KTW

KIa = lambda e, r, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, r, X)
XTa = lambda r, X: "( ( KXt ` E ) ` <. H , <. s , <. %s , %s >. >. >. )" % (r, X)
DMk = lambda k: DM_("E", k)
GJ = "( l' e. _om |-> ( p' e. LW |-> if ( l' e. X , %s , p' ) ) )" % KTW("p'")
CVJ = lambda K, z: trep(CV(K, z), "G", GJ)
PFw = lambda K: trep(trep(PF(K), "N", "H"), "Z", "w0")
WRk = lambda K: RB(CVJ(K, PFw(K)), K, "B")
CJ = "( q0 e. %s |-> %s )" % (D2, RB(CVJ("H", "q0"), "H", "B"))
APP = lambda a, k: "( ( %s ` ( %s +o ( P ` %s ) ) ) \" { ( %s ` ( KSb ` <. %s , suc ( W ` %s ) >. ) ) } )" % (a, k, k, a, k, k)
C3X = "A. c e. X A. l e. F ( c e. l -> l e. X )"
KPSo = "A. o e. H ( 1st ` ( ( KBd ` E ) ` o ) ) = 5o"
SHI = lambda a, c_: "A. w e. _om ( %s ` ( ( %s +o I ) +o w ) ) = ( Z ` w )" % (a, c_)
SHA = SHI
SHB = SHI
SHZ = lambda r: "A. w e. _om ( %s ` ( I +o w ) ) = ( Z ` w )" % r
A1 = "A. c e. ( F \\ X ) A. a e. %s A. b e. %s ( ( A. y e. c ( a ` y ) = ( b ` y ) /\\ %s /\\ %s ) -> %s = %s )" % (D2, D2, SHA("a", "c"), SHB("b", "c"), KIa(DMk("c"), "a", "U"), KIa(DMk("c"), "b", "V"))
A2 = "A. c e. X A. a e. %s A. b e. %s ( ( %s /\\ %s ) -> A. x e. ( %s i^i LW ) %s e. ( %s i^i LW ) )" % (D2, D2, SHA("a", "c"), SHB("b", "c"), KIa(DMk("c"), "a", "U"), KTW("x"), KIa(DMk("c"), "b", "V"))
B1 = "A. c e. ( H \\ F ) ( ( W ` c ) e. F /\\ ( P ` c ) e. _om /\\ A. a e. %s ( %s = %s /\\ %s = %s ) )" % (D2, KIa(DMk("c"), "a", "U"), APP("a", "c"), KIa(DMk("c"), "a", "V"), APP("a", "c"))
B2 = ("A. c e. ( H \\ F ) ( ( ( W ` c ) e. X -> A. a e. %s ( %s -> A. x e. ( %s i^i LW ) ( ( A ` ( P ` c ) ) \" { x } ) = ( ( B ` ( P ` c ) ) \" { %s } ) ) ) /\\ ( -. ( W ` c ) e. X -> ( A ` ( P ` c ) ) = ( B ` ( P ` c ) ) ) )"
      % (D2, SHA("a", "( W ` c )"), KIa(DMk("( W ` c )"), "a", "U"), KTW("x")))
C1 = "A. d' e. %s %s = %s" % (XTa("A", "U"), KIa(BD("E", "H"), "( %s ` d' )" % CJ, "V"), KIa(BD("E", "H"), "d'", "U"))
G2 = (("E e. KEx", "H e. _om", KPSo), ("F e. _om", "F C_ H", ("X C_ F", C3X)))
KRCVNX_H = ((("s e. %s" % D1, "U e. %s" % D3, "V e. %s" % D3), ("A e. %s" % D2, "B e. %s" % D2), ("I e. _om", SHZ("A"), SHZ("B"))), G2, ((A1, A2), (B1, B2)))
KRCVNX_C = "A. w0 e. %s ( %s ` w0 ) e. %s" % (XTa("A", "U"), CJ, XTa("B", "V"))
KRCVN_H = ((("s e. %s" % D1, "U e. %s" % D3, "V e. %s" % D3), ("A e. %s" % D2, "B e. %s" % D2, "Y e. %s" % KIa("E", "B", "V")), ("I e. _om", SHZ("A"), SHZ("B"))), G2, ((A1, A2), (B1, B2), C1))
BODYJ = "( v0 e. %s |-> if ( ( KAw ` <. Y , <. H , ( %s ` v0 ) >. >. ) e. LW , ( KAw ` <. Y , <. H , ( %s ` v0 ) >. >. ) , (/) ) )" % (D2, CJ, CJ)
NCV = "( ( KCu ` E ) ` <. H , <. %s , <. s , <. A , U >. >. >. >. )" % BODYJ
KRCVN_C = "%s e. ( %s i^i LW )" % (NCV, KIa("E", "A", "U"))



def shi_of(p, cc, q, k, kO, qsh, r, rsh, iO):
    """( cc.H -> SHI ( q , k ) ) from q's shift by k being r and r holding Z from I on"""
    assert "v1" not in cc.H.split()

    def pv(cv):
        L = lambda lab, st: up(p, lab, st, [cc.H, cv.H])
        vO = cv.get("v1 e. _om")
        kl, il = L(kO, "%s e. _om" % k), L(iO, "I e. _om")
        IV = "( I +o v1 )"
        ivO = cv.st("syl2anc", [il, vO, p.st("nnacl", [], "( ( I e. _om /\\ v1 e. _om ) -> %s e. _om )" % IV)], "%s e. _om" % IV)
        a1 = cv.st("syl3anc", [kl, il, vO, p.st("nnaass", [], "( ( %s e. _om /\\ I e. _om /\\ v1 e. _om ) -> ( ( %s +o I ) +o v1 ) = ( %s +o %s ) )" % (k, k, k, IV))], "( ( %s +o I ) +o v1 ) = ( %s +o %s )" % (k, k, IV))
        e1 = cv.st("fveq2d", [a1], "( %s ` ( ( %s +o I ) +o v1 ) ) = ( %s ` ( %s +o %s ) )" % (q, k, q, k, IV))
        e2 = rsp_at(p, cv, "w", IV, "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (q, k, w, r, w), L(qsh, "A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w )" % (q, k, r)), ivO)
        e3 = rsp_at(p, cv, "w", "v1", "_om", lambda w: "( %s ` ( I +o %s ) ) = ( Z ` %s )" % (r, w, w), L(rsh, SHZ(r)), vO)
        return cv.st("3eqtrd", [e1, e2, e3], "( %s ` ( ( %s +o I ) +o v1 ) ) = ( Z ` v1 )" % (q, k))
    return ral_intro(p, cc, "w", "v1", "_om", lambda w: "( %s ` ( ( %s +o I ) +o %s ) ) = ( Z ` %s )" % (q, k, w, w), pv)


def gen_krcvnxwp():
    p = P("krcvnxwp", "The valuations of a telescope of fields and induction hypotheses reached at the auxiliary model ` U ` , with their auxiliary fields converted by ` KTw ` and rebased, are reached at the constant values ` V ` .")
    c = Ctx(p, KRCVNX_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    sD, uD, vD = g("s e. %s" % D1), g("U e. %s" % D3), g("V e. %s" % D3)
    aD, bD = g("A e. %s" % D2), g("B e. %s" % D2)
    eK, hO, kpo = g("E e. KEx"), g("H e. _om"), g(KPSo)
    kpE = c.st("sylib", [kpo, p.st("cbvralvw", [p.st("!cong", [], "( o = k -> ( ( 1st ` ( ( KBd ` E ) ` o ) ) = 5o <-> ( 1st ` ( ( KBd ` E ) ` k ) ) = 5o ) )")], "( %s <-> %s )" % (KPSo, KPS("E", "H")))], KPS("E", "H"))
    fO, fH, xF = g("F e. _om"), g("F C_ H"), g("X C_ F")
    # the source valuation
    cw = Ctx(p, (c.t, "w0 e. %s" % XTa("A", "U")))
    chw = [c.H, cw.H]
    Lw = lambda lab, st: up(p, lab, st, chw)
    wX = cw.get("w0 e. %s" % XTa("A", "U"))
    SH_ = "( w0 e. %s /\\ A. w e. _om ( w0 ` ( H +o w ) ) = ( A ` w ) )" % D2
    XQ = lambda e, r: "A. q e. ( ( KXt ` %s ) ` <. H , <. s , <. %s , U >. >. >. ) ( q e. %s /\\ A. w e. _om ( q ` ( H +o w ) ) = ( %s ` w ) )" % (e, r, D2, r)
    XR = lambda e: "A. r e. %s ( %s -> %s )" % (D2, KPS(e, "H"), XQ(e, "r"))
    k1 = cw.st("mpd", [cw.st("jca", [Lw(sD, "s e. %s" % D1), Lw(uD, "U e. %s" % D3)], "( s e. %s /\\ U e. %s )" % (D1, D3)),
                       cw.st("syl", [Lw(hO, om("H")), p.st("kxtsh", [], "( H e. _om -> ( ( s e. %s /\\ U e. %s ) -> A. e e. KEx %s ) )" % (D1, D3, XR("e")))],
                             "( ( s e. %s /\\ U e. %s ) -> A. e e. KEx %s )" % (D1, D3, XR("e")))], "A. e e. KEx %s" % XR("e"))
    k2 = rsp_at(p, cw, "e", "E", "KEx", XR, k1, Lw(eK, "E e. KEx"))
    k3 = rsp_at(p, cw, "r", "A", D2, lambda r: "( %s -> %s )" % (KPS("E", "H"), XQ("E", r)), k2, Lw(aD, "A e. %s" % D2))
    k4 = cw.st("mpd", [Lw(kpE, KPS("E", "H")), k3], XQ("E", "A"))
    sh = rsp_at(p, cw, "q", "w0", XTa("A", "U"), lambda q: "( %s e. %s /\\ A. w e. _om ( %s ` ( H +o w ) ) = ( A ` w ) )" % (q, D2, q), k4, wX)
    wD = cw.st("simpld", [sh], "w0 e. %s" % D2)
    wsh = cw.st("simprd", [sh], "A. w e. _om ( w0 ` ( H +o w ) ) = ( A ` w )")
    wf = cw.st("syl", [wD, p.st("elmapi", [], "( w0 e. %s -> w0 : _om --> LW )" % D2)], "w0 : _om --> LW")
    # the per-binder hypothesis of kxtcnvr
    KILk = lambda k: "( %s i^i LW )" % KIa(DMk(k), WRk(k), "V")
    XK = lambda k: "( w0 ` ( KSb ` <. H , suc %s >. ) )" % k
    GK = lambda k, x: "( ( %s ` %s ) ` %s )" % (GJ, k, x)
    ck = Ctx(p, ((cw.t, "k e. H"), "%s e. %s" % (CVJ("k", PFw("k")), D2)))
    chk = [c.H, cw.H, ck.H]
    Lk = lambda lab, st: up(p, lab, st, chk)
    kH = ck.get("k e. H")
    hOk = Lk(hO, om("H"))
    kO = ck.st("syl2anc", [kH, hOk, p.st("elnn", [], "( ( k e. H /\\ H e. _om ) -> k e. _om )")], "k e. _om")
    cvD = ck.get("%s e. %s" % (CVJ("k", PFw("k")), D2))
    wDk, wshk, wfk = Lk(wD, "w0 e. %s" % D2), Lk(wsh, "A. w e. _om ( w0 ` ( H +o w ) ) = ( A ` w )"), Lk(wf, "w0 : _om --> LW")

    def ksbre(cc, N, Nl, o, ol):
        st = "( ( KSb ` <. %s , suc %s >. ) e. %s /\\ ( KSb ` <. %s , suc ( KSb ` <. %s , suc %s >. ) >. ) = %s )" % (N, o, N, N, N, o, o)
        return cc.st("syl2anc", [Nl, ol, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (N, o, N, st))], st)

    def elnn(cc, a, al, b, bl):
        return cc.st("syl2anc", [al, bl, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (a, b, b, a))], "%s e. _om" % a)

    def xval(cc, ch, K, Kl):
        """( cc.H -> ( XK ( K ) e. LW /\\ XK ( K ) e. KI ( DM ( K ) ) at its prefix ) ) for K e. H"""
        L = lambda lab, st: up(p, lab, st, ch)
        kr = ksbre(cc, "H", L(hO, om("H")), K, Kl)
        sO = elnn(cc, "( KSb ` <. H , suc %s >. )" % K, cc.st("simpld", [kr], "( KSb ` <. H , suc %s >. ) e. H" % K), "H", L(hO, om("H")))
        xL = cc.st("ffvelcdmd", [L(wf, "w0 : _om --> LW"), sO], "%s e. LW" % XK(K))
        V3 = "( s e. %s /\\ A e. %s /\\ U e. %s )" % (D1, D2, D3)
        FLD = "( ( %s /\\ ( E e. KEx /\\ H e. _om /\\ %s ) /\\ ( w0 e. %s /\\ %s e. H ) ) -> %s e. %s )" % (V3, KPSo, XTa("A", "U"), K, XK(K), KIa(DMk(K), PFw(K), "U"))
        xi = cc.st("syl3anc", [cc.st("3jca", [L(sD, "s e. %s" % D1), L(aD, "A e. %s" % D2), L(uD, "U e. %s" % D3)], V3),
                               cc.st("3jca", [L(eK, "E e. KEx"), L(hO, om("H")), L(kpo, KPSo)], "( E e. KEx /\\ H e. _om /\\ %s )" % KPSo),
                               cc.st("jca", [L(wX, "w0 e. %s" % XTa("A", "U")), Kl], "( w0 e. %s /\\ %s e. H )" % (XTa("A", "U"), K)), p.st("kxtfld", [], FLD)],
                   "%s e. %s" % (XK(K), KIa(DMk(K), PFw(K), "U")))
        return xL, xi

    def gat(cc, K, Kl, x, xL):
        """( cc.H -> GK ( K , x ) = if ( K e. X , KTO ( x ) , x ) ) from K e. _om and x e. LW"""
        GM = "( p' e. LW |-> if ( %s e. X , %s , p' ) )" % (K, KTW("p'"))
        IFx = "if ( %s e. X , %s , %s )" % (K, KTW(x), x)
        g1 = cc.st("syl", [Kl, p.st("fvmpt", [p.st("!cong", [], "( l' = %s -> ( p' e. LW |-> if ( l' e. X , %s , p' ) ) = %s )" % (K, KTW("p'"), GM)), p.st("eqid", [], "%s = %s" % (GJ, GJ)),
                                                  p.st("mptex", [p.st("lwex", [], "LW e. _V")], "%s e. _V" % GM)], "( %s e. _om -> ( %s ` %s ) = %s )" % (K, GJ, K, GM))],
                   "( %s ` %s ) = %s" % (GJ, K, GM))
        ifV = cc.st("ifcld", [cc.st("a1i", [p.st("fvex", [], "%s e. _V" % KTW(x))], "%s e. _V" % KTW(x)), cc.st("elexd", [xL], "%s e. _V" % x)], "%s e. _V" % IFx)
        g2 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (GM, GM)), p.st("!cong", [], "( p' = %s -> if ( %s e. X , %s , p' ) = %s )" % (x, K, KTW("p'"), IFx)), xL, ifV], "( %s ` %s ) = %s" % (GM, x, IFx))
        return cc.st("eqtrd", [cc.st("fveq1d", [g1], "%s = ( %s ` %s )" % (GK(K, x), GM, x)), g2], "%s = %s" % (GK(K, x), IFx))

    def cvat(cc, K, Kl, z, zD, o, ol):
        """( cc.H -> ( CVJ ( K , z ) ` o ) = GK ( KSb <. K , suc o >. , ( z ` o ) ) ) for o e. K"""
        oO = elnn(cc, o, ol, K, Kl)
        KSo = "( KSb ` <. %s , suc %s >. )" % (K, o)
        T1 = GK(KSo, "( %s ` %s )" % (z, o))
        IFo = "if ( %s e. %s , %s , ( %s ` %s ) )" % (o, K, T1, z, o)
        ifV = cc.st("ifcld", [cc.st("a1i", [p.st("fvex", [], "%s e. _V" % T1)], "%s e. _V" % T1), cc.st("a1i", [p.st("fvex", [], "( %s ` %s ) e. _V" % (z, o))], "( %s ` %s ) e. _V" % (z, o))], "%s e. _V" % IFo)
        IFi = "if ( i e. %s , %s , ( %s ` i ) )" % (K, GK("( KSb ` <. %s , suc i >. )" % K, "( %s ` i )" % z), z)
        e1 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (CVJ(K, z), CVJ(K, z))), p.st("!cong", [], "( i = %s -> %s = %s )" % (o, IFi, IFo)), oO, ifV], "( %s ` %s ) = %s" % (CVJ(K, z), o, IFo))
        return cc.st("eqtrd", [e1, cc.st("iftrued", [ol], "%s = %s" % (IFo, T1))], "( %s ` %s ) = %s" % (CVJ(K, z), o, T1))

    def pfat(cc, ch, K, Kl):
        """( cc.H -> ( PFw ( K ) e. D2 /\\ A. w e. _om ( PFw ( K ) ` ( K +o w ) ) = ( A ` w ) ) ) for K e. H"""
        L = lambda lab, st: up(p, lab, st, ch)
        st = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( A ` w ) )" % (PFw(K), D2, PFw(K), K)
        return cc.st("syl22anc", [L(wD, "w0 e. %s" % D2), L(hO, om("H")), Kl, L(wsh, "A. w e. _om ( w0 ` ( H +o w ) ) = ( A ` w )"),
                                  p.st("kpfsh", [], "( ( ( w0 e. %s /\\ H e. _om ) /\\ ( %s e. H /\\ A. w e. _om ( w0 ` ( H +o w ) ) = ( A ` w ) ) ) -> %s )" % (D2, K, st))], st)

    pfk = pfat(ck, chk, "k", kH)
    pD = ck.st("simpld", [pfk], "%s e. %s" % (PFw("k"), D2))
    WS = "( %s e. %s /\\ A. w e. _om ( %s ` ( k +o w ) ) = ( B ` w ) /\\ A. x e. k ( %s ` x ) = ( %s ` x ) )" % (WRk("k"), D2, WRk("k"), WRk("k"), CVJ("k", PFw("k")))
    wrk = ck.st("syl3anc", [cvD, Lk(bD, "B e. %s" % D2), kO, p.st("krbsh", [], "( ( %s e. %s /\\ B e. %s /\\ k e. _om ) -> %s )" % (CVJ("k", PFw("k")), D2, D2, WS))], WS)
    wrD = ck.st("simp1d", [wrk], "%s e. %s" % (WRk("k"), D2))
    iOk, szAk, szBk = Lk(g("I e. _om"), "I e. _om"), Lk(g(SHZ("A")), SHZ("A")), Lk(g(SHZ("B")), SHZ("B"))
    shA = shi_of(p, ck, PFw("k"), "k", kO, ck.st("simprd", [pfk], "A. w e. _om ( %s ` ( k +o w ) ) = ( A ` w )" % PFw("k")), "A", szAk, iOk)
    shB = shi_of(p, ck, WRk("k"), "k", kO, ck.st("simp2d", [wrk], "A. w e. _om ( %s ` ( k +o w ) ) = ( B ` w )" % WRk("k")), "B", szBk, iOk)
    xL, xi = xval(ck, chk, "k", kH)
    xI = ck.st("elind", [xi, xL], "%s e. ( %s i^i LW )" % (XK("k"), KIa(DMk("k"), PFw("k"), "U")))
    RES = "%s e. %s" % (GK("k", XK("k")), KILk("k"))
    gk = gat(ck, "k", kO, XK("k"), xL)
    IFk = "if ( k e. X , %s , %s )" % (KTW(XK("k")), XK("k"))
    # an auxiliary field
    cF = Ctx(p, (ck.t, "k e. F"))
    cx = Ctx(p, (cF.t, "k e. X"))
    Lx = lambda lab, st: up(p, lab, st, [ck.H, cF.H, cx.H])
    kX = cx.get("k e. X")
    gx = cx.st("eqtrd", [Lx(gk, "%s = %s" % (GK("k", XK("k")), IFk)), cx.st("iftrued", [kX], "%s = %s" % (IFk, KTW(XK("k"))))], "%s = %s" % (GK("k", XK("k")), KTW(XK("k"))))
    A2b = lambda c_: "A. a e. %s A. b e. %s ( ( %s /\\ %s ) -> A. x e. ( %s i^i LW ) %s e. ( %s i^i LW ) )" % (D2, D2, SHA("a", c_), SHB("b", c_), KIa(DMk(c_), "a", "U"), KTW("x"), KIa(DMk(c_), "b", "V"))
    A2a = lambda a_: "A. b e. %s ( ( %s /\\ %s ) -> A. x e. ( %s i^i LW ) %s e. ( %s i^i LW ) )" % (D2, SHA(a_, "k"), SHB("b", "k"), KIa(DMk("k"), a_, "U"), KTW("x"), KIa(DMk("k"), "b", "V"))
    A2x = lambda b_: "A. x e. ( %s i^i LW ) %s e. ( %s i^i LW )" % (KIa(DMk("k"), PFw("k"), "U"), KTW("x"), KIa(DMk("k"), b_, "V"))
    a1_ = rsp_at(p, cx, "c", "k", "X", A2b, cx.get(A2), kX)
    a2_ = rsp_at(p, cx, "a", PFw("k"), D2, A2a, a1_, Lx(pD, "%s e. %s" % (PFw("k"), D2)))
    A2y = lambda b_: "( ( %s /\\ %s ) -> %s )" % (SHA(PFw("k"), "k"), SHB(b_, "k"), A2x(b_))
    a3y = rsp_at(p, cx, "b", WRk("k"), D2, A2y, a2_, Lx(wrD, "%s e. %s" % (WRk("k"), D2)))
    SH2 = "( %s /\\ %s )" % (SHA(PFw("k"), "k"), SHB(WRk("k"), "k"))
    a3_ = cx.st("mpd", [cx.st("jca", [Lx(shA, SHA(PFw("k"), "k")), Lx(shB, SHB(WRk("k"), "k"))], SH2), a3y], A2x(WRk("k")))
    a4_ = rsp_at(p, cx, "x", XK("k"), "( %s i^i LW )" % KIa(DMk("k"), PFw("k"), "U"), lambda x: "%s e. %s" % (KTW(x), KILk("k")), a3_, Lx(xI, "%s e. ( %s i^i LW )" % (XK("k"), KIa(DMk("k"), PFw("k"), "U"))))
    rx = cx.st("eqeltrd", [gx, a4_], RES)
    # a field outside X
    cn = Ctx(p, (cF.t, "-. k e. X"))
    Ln = lambda lab, st: up(p, lab, st, [ck.H, cF.H, cn.H])
    nkX = cn.get("-. k e. X")
    gn = cn.st("eqtrd", [Ln(gk, "%s = %s" % (GK("k", XK("k")), IFk)), cn.st("iffalsed", [nkX], "%s = %s" % (IFk, XK("k")))], "%s = %s" % (GK("k", XK("k")), XK("k")))

    def agree(cj):
        L = lambda lab, st: up(p, lab, st, [cn.H, cj.H])
        jk = cj.get("j e. k")
        kOj = up(p, kO, "k e. _om", [ck.H, cF.H, cn.H, cj.H])
        w3 = rsp_at(p, cj, "x", "j", "k", lambda x: "( %s ` %s ) = ( %s ` %s )" % (WRk("k"), x, CVJ("k", PFw("k")), x), cj.st("simp3d", [L(Ln(wrk, WS), WS)], "A. x e. k ( %s ` x ) = ( %s ` x )" % (WRk("k"), CVJ("k", PFw("k")))), jk)
        cvj = cvat(cj, "k", kOj, PFw("k"), L(Ln(pD, "%s e. %s" % (PFw("k"), D2)), "%s e. %s" % (PFw("k"), D2)), "j", jk)
        KSj = "( KSb ` <. k , suc j >. )"
        kr = ksbre(cj, "k", kOj, "j", jk)
        ksk = cj.st("simpld", [kr], "%s e. k" % KSj)
        ksO = elnn(cj, KSj, ksk, "k", kOj)
        ci = Ctx(p, (cj.t, "%s e. X" % KSj))
        c3a = rsp_at(p, ci, "c", KSj, "X", lambda c_: "A. l e. F ( %s e. l -> l e. X )" % c_, ci.get(C3X), ci.get("%s e. X" % KSj))
        c3b = rsp_at(p, ci, "l", "k", "F", lambda l: "( %s e. %s -> %s e. X )" % (KSj, l, l), c3a, ci.get("k e. F"))
        kXi = ci.st("mpd", [up(p, ksk, "%s e. k" % KSj, [cj.H, ci.H]), c3b], "k e. X")
        nks = cj.st("mtod", [L(nkX, "-. k e. X"), p.st("ex", [kXi], "( %s -> ( %s e. X -> k e. X ) )" % (cj.H, KSj))], "-. %s e. X" % KSj)
        pj = cj.st("ffvelcdmd", [cj.st("syl", [L(Ln(pD, "%s e. %s" % (PFw("k"), D2)), "%s e. %s" % (PFw("k"), D2)), p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (PFw("k"), D2, PFw("k")))], "%s : _om --> LW" % PFw("k")),
                                  elnn(cj, "j", jk, "k", kOj)], "( %s ` j ) e. LW" % PFw("k"))
        g2 = gat(cj, KSj, ksO, "( %s ` j )" % PFw("k"), pj)
        IF2 = "if ( %s e. X , %s , ( %s ` j ) )" % (KSj, KTW("( %s ` j )" % PFw("k")), PFw("k"))
        g3 = cj.st("eqtrd", [g2, cj.st("iffalsed", [nks], "%s = ( %s ` j )" % (IF2, PFw("k")))], "%s = ( %s ` j )" % (GK(KSj, "( %s ` j )" % PFw("k")), PFw("k")))
        return cj.st("eqcomd", [cj.st("3eqtrd", [w3, cvj, g3], "( %s ` j ) = ( %s ` j )" % (WRk("k"), PFw("k")))], "( %s ` j ) = ( %s ` j )" % (PFw("k"), WRk("k")))
    ag = ral_intro(p, cn, "y", "j", "k", lambda y: "( %s ` %s ) = ( %s ` %s )" % (PFw("k"), y, WRk("k"), y), agree)
    kFX = cn.st("eldifd", [cn.get("k e. F"), nkX], "k e. ( F \\ X )")
    A1b = lambda c_: "A. a e. %s A. b e. %s ( ( A. y e. %s ( a ` y ) = ( b ` y ) /\\ %s /\\ %s ) -> %s = %s )" % (D2, D2, c_, SHA("a", c_), SHB("b", c_), KIa(DMk(c_), "a", "U"), KIa(DMk(c_), "b", "V"))
    A1a = lambda a_: "A. b e. %s ( ( A. y e. k ( %s ` y ) = ( b ` y ) /\\ %s /\\ %s ) -> %s = %s )" % (D2, a_, SHA(a_, "k"), SHB("b", "k"), KIa(DMk("k"), a_, "U"), KIa(DMk("k"), "b", "V"))
    A1c = lambda b_: "( ( A. y e. k ( %s ` y ) = ( %s ` y ) /\\ %s /\\ %s ) -> %s = %s )" % (PFw("k"), b_, SHA(PFw("k"), "k"), SHB(b_, "k"), KIa(DMk("k"), PFw("k"), "U"), KIa(DMk("k"), b_, "V"))
    n1 = rsp_at(p, cn, "c", "k", "( F \\ X )", A1b, cn.get(A1), kFX)
    n2 = rsp_at(p, cn, "a", PFw("k"), D2, A1a, n1, Ln(pD, "%s e. %s" % (PFw("k"), D2)))
    n3 = rsp_at(p, cn, "b", WRk("k"), D2, A1c, n2, Ln(wrD, "%s e. %s" % (WRk("k"), D2)))
    AG3 = "( A. y e. k ( %s ` y ) = ( %s ` y ) /\\ %s /\\ %s )" % (PFw("k"), WRk("k"), SHA(PFw("k"), "k"), SHB(WRk("k"), "k"))
    n4 = cn.st("mpd", [cn.st("3jca", [ag, Ln(shA, SHA(PFw("k"), "k")), Ln(shB, SHB(WRk("k"), "k"))], AG3), n3], "%s = %s" % (KIa(DMk("k"), PFw("k"), "U"), KIa(DMk("k"), WRk("k"), "V")))
    nI = cn.st("elind", [cn.st("eleqtrd", [Ln(xi, "%s e. %s" % (XK("k"), KIa(DMk("k"), PFw("k"), "U"))), n4], "%s e. %s" % (XK("k"), KIa(DMk("k"), WRk("k"), "V"))), Ln(xL, "%s e. LW" % XK("k"))], "%s e. %s" % (XK("k"), KILk("k")))
    rn = cn.st("eqeltrd", [gn, nI], RES)
    rF = p.st("pm2.61dan", [rx, rn], "( %s -> %s )" % (cF.H, RES))
    # an induction hypothesis
    ch = Ctx(p, (ck.t, "-. k e. F"))
    Lh = lambda lab, st: up(p, lab, st, [ck.H, ch.H])
    nkF = ch.get("-. k e. F")
    khF = ch.st("eldifd", [ch.get("k e. H"), nkF], "k e. ( H \\ F )")
    nkX = ch.st("mpd", [nkF, ch.st("ssneld", [ch.get("X C_ F")], "( -. k e. F -> -. k e. X )")], "-. k e. X")
    gh = ch.st("eqtrd", [Lh(gk, "%s = %s" % (GK("k", XK("k")), IFk)), ch.st("iffalsed", [nkX], "%s = %s" % (IFk, XK("k")))], "%s = %s" % (GK("k", XK("k")), XK("k")))
    E_, PK = "( W ` k )", "( P ` k )"
    B1b = lambda c_: "( ( W ` %s ) e. F /\\ ( P ` %s ) e. _om /\\ A. a e. %s ( %s = %s /\\ %s = %s ) )" % (c_, c_, D2, KIa(DMk(c_), "a", "U"), APP("a", c_), KIa(DMk(c_), "a", "V"), APP("a", c_))
    b1k = rsp_at(p, ch, "c", "k", "( H \\ F )", B1b, ch.get(B1), khF)
    eF = ch.st("simp1d", [b1k], "%s e. F" % E_)
    pO = ch.st("simp2d", [b1k], "%s e. _om" % PK)
    B1a = lambda a_: "( %s = %s /\\ %s = %s )" % (KIa(DMk("k"), a_, "U"), APP(a_, "k"), KIa(DMk("k"), a_, "V"), APP(a_, "k"))
    b1all = ch.st("simp3d", [b1k], "A. a e. %s %s" % (D2, B1a("a")))
    vU = ch.st("simpld", [rsp_at(p, ch, "a", PFw("k"), D2, B1a, b1all, Lh(pD, "%s e. %s" % (PFw("k"), D2)))], "%s = %s" % (KIa(DMk("k"), PFw("k"), "U"), APP(PFw("k"), "k")))
    vV = ch.st("simprd", [rsp_at(p, ch, "a", WRk("k"), D2, B1a, b1all, Lh(wrD, "%s e. %s" % (WRk("k"), D2)))], "%s = %s" % (KIa(DMk("k"), WRk("k"), "V"), APP(WRk("k"), "k")))
    m1 = rsp_at(p, ch, "w", PK, "_om", lambda w: "( %s ` ( k +o %s ) ) = ( A ` %s )" % (PFw("k"), w, w), ch.st("simprd", [Lh(pfk, "( %s e. %s /\\ A. w e. _om ( %s ` ( k +o w ) ) = ( A ` w ) )" % (PFw("k"), D2, PFw("k")))], "A. w e. _om ( %s ` ( k +o w ) ) = ( A ` w )" % PFw("k")), pO)
    m2 = rsp_at(p, ch, "w", PK, "_om", lambda w: "( %s ` ( k +o %s ) ) = ( B ` %s )" % (WRk("k"), w, w), ch.st("simp2d", [Lh(wrk, WS)], "A. w e. _om ( %s ` ( k +o w ) ) = ( B ` w )" % WRk("k")), pO)
    kOh, hOh = Lh(kO, "k e. _om"), ch.get("H e. _om")
    fOn = ch.st("syl", [ch.get("F e. _om"), p.st("nnon", [], "( F e. _om -> F e. On )")], "F e. On")
    kOn = ch.st("syl", [kOh, p.st("nnon", [], "( k e. _om -> k e. On )")], "k e. On")
    fk = ch.st("mpbird", [nkF, ch.st("syl2anc", [fOn, kOn, p.st("ontri1", [], "( ( F e. On /\\ k e. On ) -> ( F C_ k <-> -. k e. F ) )")], "( F C_ k <-> -. k e. F )")], "F C_ k")
    ek = ch.st("sseldd", [fk, eF], "%s e. k" % E_)
    eH = ch.st("sseldd", [ch.get("F C_ H"), eF], "%s e. H" % E_)
    kr = ksbre(ch, "k", kOh, E_, ek)
    KS = "( KSb ` <. k , suc %s >. )" % E_
    ksk = ch.st("simpld", [kr], "%s e. k" % KS)
    ksO = elnn(ch, KS, ksk, "k", kOh)
    # ( KSb <. H , k >. +o KS ) = KSb <. H , suc E_ >.
    a_, c_ = "( KSb ` <. H , k >. )", "( KSb ` <. H , suc %s >. )" % E_
    se = "suc %s" % E_
    kHh = ch.get("k e. H")
    kg = ch.st("syl2anc", [hOh, kHh, p.st("ksbkg", [], "( ( H e. _om /\\ k e. H ) -> ( %s e. _om /\\ ( k +o %s ) = H ) )" % (a_, a_))], "( %s e. _om /\\ ( k +o %s ) = H )" % (a_, a_))
    aO, ka = ch.st("simpld", [kg], "%s e. _om" % a_), ch.st("simprd", [kg], "( k +o %s ) = H" % a_)
    eO = elnn(ch, E_, ek, "k", kOh)
    seO = ch.st("syl", [eO, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (E_, se))], "%s e. _om" % se)
    iv1 = ch.st("syl2anc", [kOh, ek, p.st("ksbinvg", [], "( ( k e. _om /\\ %s e. k ) -> ( %s +o %s ) = k )" % (E_, se, KS))], "( %s +o %s ) = k" % (se, KS))
    iv2 = ch.st("syl2anc", [hOh, eH, p.st("ksbinvg", [], "( ( H e. _om /\\ %s e. H ) -> ( %s +o %s ) = H )" % (E_, se, c_))], "( %s +o %s ) = H" % (se, c_))
    krH = ksbre(ch, "H", hOh, E_, eH)
    cO = elnn(ch, c_, ch.st("simpld", [krH], "%s e. H" % c_), "H", hOh)
    SA = "( %s +o %s )" % (KS, a_)
    as_ = ch.st("syl3anc", [seO, ksO, aO, p.st("nnaass", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( %s +o %s ) +o %s ) = ( %s +o %s ) )" % (se, KS, a_, se, KS, a_, se, SA))],
                "( ( %s +o %s ) +o %s ) = ( %s +o %s )" % (se, KS, a_, se, SA))
    x1 = ch.st("eqtr3d", [as_, ch.st("eqtrd", [ch.st("oveq1d", [iv1], "( ( %s +o %s ) +o %s ) = ( k +o %s )" % (se, KS, a_, a_)), ka], "( ( %s +o %s ) +o %s ) = H" % (se, KS, a_))], "( %s +o %s ) = H" % (se, SA))
    x2 = ch.st("eqtr4d", [x1, iv2], "( %s +o %s ) = ( %s +o %s )" % (se, SA, se, c_))
    saO = ch.st("syl2anc", [ksO, aO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (KS, a_, SA))], "%s e. _om" % SA)
    can = ch.st("mpbid", [x2, ch.st("syl3anc", [seO, saO, cO, p.st("nnacan", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( %s +o %s ) = ( %s +o %s ) <-> %s = %s ) )" % (se, SA, c_, se, SA, se, c_, SA, c_))],
                                           "( ( %s +o %s ) = ( %s +o %s ) <-> %s = %s )" % (se, SA, se, c_, SA, c_))], "%s = %s" % (SA, c_))
    com = ch.st("syl2anc", [aO, ksO, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = %s )" % (a_, KS, a_, KS, SA))], "( %s +o %s ) = %s" % (a_, KS, SA))
    ar = ch.st("eqtrd", [com, can], "( %s +o %s ) = %s" % (a_, KS, c_))
    XE = XK(E_)
    f1 = ch.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (PFw("k"), PFw("k"))), p.st("!cong", [], "( v = %s -> ( w0 ` ( %s +o v ) ) = ( w0 ` ( %s +o %s ) ) )" % (KS, a_, a_, KS)), ksO,
                           ch.st("a1i", [p.st("fvex", [], "( w0 ` ( %s +o %s ) ) e. _V" % (a_, KS))], "( w0 ` ( %s +o %s ) ) e. _V" % (a_, KS))], "( %s ` %s ) = ( w0 ` ( %s +o %s ) )" % (PFw("k"), KS, a_, KS))
    pfb = ch.st("eqtrd", [f1, ch.st("fveq2d", [ar], "( w0 ` ( %s +o %s ) ) = %s" % (a_, KS, XE))], "( %s ` %s ) = %s" % (PFw("k"), KS, XE))
    f3 = rsp_at(p, ch, "x", KS, "k", lambda x: "( %s ` %s ) = ( %s ` %s )" % (WRk("k"), x, CVJ("k", PFw("k")), x), ch.st("simp3d", [Lh(wrk, WS)], "A. x e. k ( %s ` x ) = ( %s ` x )" % (WRk("k"), CVJ("k", PFw("k")))), ksk)
    f4 = cvat(ch, "k", kOh, PFw("k"), Lh(pD, "%s e. %s" % (PFw("k"), D2)), KS, ksk)
    KSS = "( KSb ` <. k , suc %s >. )" % KS
    kse = ch.st("simprd", [kr], "%s = %s" % (KSS, E_))
    xeL, xeI = xval(ch, [c.H, cw.H, ck.H, ch.H], E_, eH)
    f5 = ch.st("fveq12d", [ch.st("fveq2d", [kse], "( %s ` %s ) = ( %s ` %s )" % (GJ, KSS, GJ, E_)), pfb], "%s = %s" % (GK(KSS, "( %s ` %s )" % (PFw("k"), KS)), GK(E_, XE)))
    g6 = gat(ch, E_, eO, XE, xeL)
    IFE = "if ( %s e. X , %s , %s )" % (E_, KTW(XE), XE)
    wb = ch.st("3eqtrd", [f3, f4, ch.st("eqtrd", [f5, g6], "%s = %s" % (GK(KSS, "( %s ` %s )" % (PFw("k"), KS)), IFE))], "( %s ` %s ) = %s" % (WRk("k"), KS, IFE))
    B2b = lambda c_: ("( ( ( W ` %s ) e. X -> A. a e. %s ( %s -> A. x e. ( %s i^i LW ) ( ( A ` ( P ` %s ) ) \" { x } ) = ( ( B ` ( P ` %s ) ) \" { %s } ) ) ) /\\ ( -. ( W ` %s ) e. X -> ( A ` ( P ` %s ) ) = ( B ` ( P ` %s ) ) ) )"
                      % (c_, D2, SHA("a", "( W ` %s )" % c_), KIa(DMk("( W ` %s )" % c_), "a", "U"), c_, c_, KTW("x"), c_, c_, c_))
    b2k = rsp_at(p, ch, "c", "k", "( H \\ F )", B2b, ch.get(B2), khF)
    AP = "( ( A ` %s ) \" { %s } )" % (PK, XE)
    ap1 = ch.st("imaeq12d", [m1, ch.st("sneqd", [pfb], "{ ( %s ` %s ) } = { %s }" % (PFw("k"), KS, XE))], "%s = %s" % (APP(PFw("k"), "k"), AP))
    ce1 = Ctx(p, (ch.t, "%s e. X" % E_))
    L1 = lambda lab, st: up(p, lab, st, [ch.H, ce1.H])
    eX = ce1.get("%s e. X" % E_)
    w6 = ce1.st("eqtrd", [L1(wb, "( %s ` %s ) = %s" % (WRk("k"), KS, IFE)), ce1.st("iftrued", [eX], "%s = %s" % (IFE, KTW(XE)))], "( %s ` %s ) = %s" % (WRk("k"), KS, KTW(XE)))
    BB = lambda a_: "A. x e. ( %s i^i LW ) ( ( A ` %s ) \" { x } ) = ( ( B ` %s ) \" { %s } )" % (KIa(DMk(E_), a_, "U"), PK, PK, KTW("x"))
    BBi = lambda a_: "( %s -> %s )" % (SHA(a_, E_), BB(a_))
    bb = ce1.st("mpd", [eX, ce1.st("simpld", [L1(b2k, B2b("k"))], "( %s e. X -> A. a e. %s %s )" % (E_, D2, BBi("a")))], "A. a e. %s %s" % (D2, BBi("a")))
    pfe = pfat(ce1, [c.H, cw.H, ck.H, ch.H, ce1.H], E_, L1(eH, "%s e. H" % E_))
    b3y = rsp_at(p, ce1, "a", PFw(E_), D2, BBi, bb, ce1.st("simpld", [pfe], "%s e. %s" % (PFw(E_), D2)))
    she = shi_of(p, ce1, PFw(E_), E_, L1(eO, "%s e. _om" % E_), ce1.st("simprd", [pfe], "A. w e. _om ( %s ` ( %s +o w ) ) = ( A ` w )" % (PFw(E_), E_)), "A", L1(Lh(szAk, SHZ("A")), SHZ("A")), L1(Lh(iOk, "I e. _om"), "I e. _om"))
    b3 = ce1.st("mpd", [she, b3y], BB(PFw(E_)))
    xeII = ce1.st("elind", [L1(xeI, "%s e. %s" % (XE, KIa(DMk(E_), PFw(E_), "U"))), L1(xeL, "%s e. LW" % XE)], "%s e. ( %s i^i LW )" % (XE, KIa(DMk(E_), PFw(E_), "U")))
    b4 = rsp_at(p, ce1, "x", XE, "( %s i^i LW )" % KIa(DMk(E_), PFw(E_), "U"), lambda x: "( ( A ` %s ) \" { %s } ) = ( ( B ` %s ) \" { %s } )" % (PK, x, PK, KTW(x)), b3, xeII)
    ap2 = ce1.st("imaeq12d", [L1(m2, "( %s ` ( k +o %s ) ) = ( B ` %s )" % (WRk("k"), PK, PK)), ce1.st("sneqd", [w6], "{ ( %s ` %s ) } = { %s }" % (WRk("k"), KS, KTW(XE)))],
                 "%s = ( ( B ` %s ) \" { %s } )" % (APP(WRk("k"), "k"), PK, KTW(XE)))
    re1 = ce1.st("3eqtr4d", [b4, L1(ap1, "%s = %s" % (APP(PFw("k"), "k"), AP)), ap2], "%s = %s" % (APP(PFw("k"), "k"), APP(WRk("k"), "k")))
    ce2 = Ctx(p, (ch.t, "-. %s e. X" % E_))
    L2 = lambda lab, st: up(p, lab, st, [ch.H, ce2.H])
    neX = ce2.get("-. %s e. X" % E_)
    w7 = ce2.st("eqtrd", [L2(wb, "( %s ` %s ) = %s" % (WRk("k"), KS, IFE)), ce2.st("iffalsed", [neX], "%s = %s" % (IFE, XE))], "( %s ` %s ) = %s" % (WRk("k"), KS, XE))
    bA = ce2.st("mpd", [neX, ce2.st("simprd", [L2(b2k, B2b("k"))], "( -. %s e. X -> ( A ` %s ) = ( B ` %s ) )" % (E_, PK, PK))], "( A ` %s ) = ( B ` %s )" % (PK, PK))
    ap3 = ce2.st("imaeq12d", [L2(m2, "( %s ` ( k +o %s ) ) = ( B ` %s )" % (WRk("k"), PK, PK)), ce2.st("sneqd", [w7], "{ ( %s ` %s ) } = { %s }" % (WRk("k"), KS, XE))],
                 "%s = ( ( B ` %s ) \" { %s } )" % (APP(WRk("k"), "k"), PK, XE))
    re2 = ce2.st("3eqtr4d", [ce2.st("imaeq1d", [bA], "%s = ( ( B ` %s ) \" { %s } )" % (AP, PK, XE)), L2(ap1, "%s = %s" % (APP(PFw("k"), "k"), AP)), ap3], "%s = %s" % (APP(PFw("k"), "k"), APP(WRk("k"), "k")))
    ap = p.st("pm2.61dan", [re1, re2], "( %s -> %s = %s )" % (ch.H, APP(PFw("k"), "k"), APP(WRk("k"), "k")))
    vv = ch.st("eqtr4d", [ch.st("eqtrd", [vU, ap], "%s = %s" % (KIa(DMk("k"), PFw("k"), "U"), APP(WRk("k"), "k"))), vV], "%s = %s" % (KIa(DMk("k"), PFw("k"), "U"), KIa(DMk("k"), WRk("k"), "V")))
    hI = ch.st("elind", [ch.st("eleqtrd", [Lh(xi, "%s e. %s" % (XK("k"), KIa(DMk("k"), PFw("k"), "U"))), vv], "%s e. %s" % (XK("k"), KIa(DMk("k"), WRk("k"), "V"))), Lh(xL, "%s e. LW" % XK("k"))], "%s e. %s" % (XK("k"), KILk("k")))
    rh = ch.st("eqeltrd", [gh, hI], RES)
    rk = p.st("pm2.61dan", [rF, rh], "( %s -> %s )" % (ck.H, RES))
    # kxtcnvr
    CVD = "%s e. %s" % (CVJ("k", PFw("k")), D2)
    hy1 = p.st("ex", [rk], "( %s -> ( %s -> %s ) )" % (tstr((cw.t, "k e. H")), CVD, RES))
    HYi = "A. k e. H ( %s -> %s )" % (CVD, RES)
    hy = p.st("ralrimiva", [hy1], "( %s -> %s )" % (cw.H, HYi))
    m = {"S": "s", "L": "s", "R": "A", "Q": "B", "T": "V", "U": "U", "E": "E", "F": "E", "N": "H", "Z": "w0", "G": GJ}
    Hk, Ck = tinst(KXTCNVR_H, m), tinst(KXTCNVR_C, m)
    assert Hk[2][1] == HYi, (Hk[2][1][:300], HYi[:300])
    kx = kasm.apply(p, cw, "kxtcnvr", Hk, Ck, {HYi: hy, KPS("E", "H"): Lw(kpE, KPS("E", "H"))})
    RBW = RB(CVJ("H", "w0"), "H", "B")
    assert Ck == "%s e. %s" % (RBW, XTa("B", "V")), Ck[:300]
    cjw = cw.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (CJ, CJ)), p.st("!cong", [], "( q0 = w0 -> %s = %s )" % (RB(CVJ("H", "q0"), "H", "B"), RBW)), wD,
                            cw.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % RBW)], "%s e. _V" % RBW)], "( %s ` w0 ) = %s" % (CJ, RBW))
    xw = cw.st("eqeltrd", [cjw, kx], "( %s ` w0 ) e. %s" % (CJ, XTa("B", "V")))
    p.st("ralrimiva", [xw], "( %s -> %s )" % (c.H, KRCVNX_C))
    p.done()


def gen_krcvnwp():
    p = P("krcvnwp", "A value of a telescope of fields and induction hypotheses at constant values ` V ` , applied to the valuations whose auxiliary fields are converted by ` KTw ` , gives through ` KCu ` a value of the telescope at the auxiliary model ` U ` .")
    c = Ctx(p, KRCVN_H)
    g = c.get
    sD, uD, eK, aD = g("s e. %s" % D1), g("U e. %s" % D3), g("E e. KEx"), g("A e. %s" % D2)
    kpo = g(KPSo)
    kpE = c.st("sylib", [kpo, p.st("cbvralvw", [p.st("!cong", [], "( o = k -> ( ( 1st ` ( ( KBd ` E ) ` o ) ) = 5o <-> ( 1st ` ( ( KBd ` E ) ` k ) ) = 5o ) )")], "( %s <-> %s )" % (KPSo, KPS("E", "H")))], KPS("E", "H"))
    xall = kasm.apply(p, c, "krcvnxwp", KRCVNX_H, KRCVNX_C, {})
    cw = Ctx(p, (c.t, "w0 e. %s" % XTa("A", "U")))
    wX = cw.get("w0 e. %s" % XTa("A", "U"))
    XW = "( %s ` w0 ) e. %s" % (CJ, XTa("B", "V"))
    xw = cw.st("mpd", [wX, cw.st("syl", [up(p, xall, KRCVNX_C, [c.H, cw.H]), p.st("rsp", [], "( %s -> ( w0 e. %s -> %s ) )" % (KRCVNX_C, XTa("A", "U"), XW))], "( w0 e. %s -> %s )" % (XTa("A", "U"), XW))], XW)
    c1w = rsp_at(p, cw, "d'", "w0", XTa("A", "U"), lambda d: "%s = %s" % (KIa(BD("E", "H"), "( %s ` %s )" % (CJ, d), "V"), KIa(BD("E", "H"), d, "U")), cw.get(C1), wX)
    mk = {"N": "H", "S": "s", "T": "U", "U": "V", "E": "E", "F": "E", "R": "A", "Q": "B", "G": "Y", "C": CJ}
    Hc, Cc = tinst(KCUCONV_H, mk), tinst(KCUCONV_C, mk)
    CHi = Hc[2][1][1]
    CHw = "( ( %s ` w0 ) e. %s /\\ %s = %s )" % (CJ, XTa("B", "V"), KIa(BD("E", "H"), "( %s ` w0 )" % CJ, "V"), KIa(BD("E", "H"), "w0", "U"))
    assert CHi == "A. w0 e. %s %s" % (XTa("A", "U"), CHw), CHi[:200]
    chb = cw.st("jca", [xw, c1w], CHw)
    chall = p.st("ralrimiva", [chb], "( %s -> %s )" % (c.H, CHi))
    kc = kasm.apply(p, c, "kcuconv", Hc, Cc, {CHi: chall, KPS("E", "H"): kpE})
    assert Cc == "%s e. %s" % (NCV, KIa("E", "A", "U")), Cc[:400]
    V3 = "( s e. %s /\\ A e. %s /\\ U e. %s )" % (D1, D2, D3)
    lw = c.st("syl2anc", [eK, c.st("3jca", [sD, aD, uD], V3), p.st("kilw", [], "( ( E e. KEx /\\ %s ) -> %s e. LW )" % (V3, KIa("E", "A", "U")))], "%s e. LW" % KIa("E", "A", "U"))
    nL = c.st("syl2anc", [lw, kc, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (KIa("E", "A", "U"), NCV, KIa("E", "A", "U"), NCV))], "%s e. LW" % NCV)
    c.st("elind", [kc, nL], KRCVN_C)
    p.done()


if __name__ == "__main__":
    gen_krcvnxwp()
    gen_krcvnwp()
    open("k105c.msrc", "w").write("\n".join(kh.L) + "\n")
