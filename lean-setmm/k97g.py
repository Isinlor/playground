#!/usr/bin/env python3
"""v2 copy of Step 4d (k80, seventh part): the model facts F1 at Step 4c's model ` U `
of the auxiliary block (no parameters, formers without indices), in
` kontw ` 's context with ` Z = R0 ` .  An auxiliary former's value at ` U `
is the set of its coherent trees (` kaxu `), so ` ktwin ` gives khm1w (` KTw `
maps it into the template's value), ` ktwinj ` gives uniqueness, and with
` L' ` the preimage map (` iota_ ` over the former's value) ` kontw ` gives
khjw (every template value in ` LW ` is ` KTw ` of its preimage) and khjiw
(the preimage of ` KTw ` of a tree is the tree).  Writes k97g.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k24a import ROOT
from k40a import MRX as RX
from k41h import Ie, Ae, Qe
from k42c import Pp
from k42d import PRs
from k95a import AX
from k66b import RF, KIC, COt, WTt, Glob
from k92l import KTWIN_H, KTWIN_C, HS, HPROP
from k92b import CVH
from k92n import KTWINJ_H, KTWINJ_C, HI, HIP
from k93k import KONTOW_H as KONTO_H, KONTOW_C as KONTO_C
from k93b import PRE
from k69d import EU
from k80f import KAXU_H, KAXU_C, REC0R
import k97f
del kh.L[:]

KTW = k92b.KTW

KF1_H = (KONTO_H, "Z = %s" % R0)
_SV = (["%s" % x for x in "abcdefghijklmnpqrtuwxyz"] + ["%s'" % x for x in "abcdefghijklmnpqrtuwxyz"] +
       "d0 d1 e0 e1 f1 g0 g1 h0 h1 i0 i1 j0 j1 k0 k1 l0 l1 m0 m1 n1 p0 p1 q0 q1 r0 r1 s0 s1 t0 t1 u0 u1 v0 v1 w0 w1 x0 x1 y0 y1 z0 z1".split())
_USED = set(tstr(KF1_H).split()) | set(tstr(k97f.KRMH_H).split()) | set(k97f.KRMIORST_C.split()) | set(tstr(KAXU_H).split())
FR = [v for v in _SV if v not in _USED and v not in ("t", "h'", "y'", "x", "v", "w")]
LT, LY, LX = FR[0], FR[1], FR[2]
TV, HV_, YV, VV, XV = FR[3], FR[4], FR[5], FR[6], FR[7]
RIO = lambda t, y: "( iota_ %s e. %s %s = %s )" % (LX, AX("U", t), KTW(LX), y)
LMAP = lambda t: "( %s e. LW |-> %s )" % (LY, RIO(t, LY))
LDEF = "L' = ( %s e. dom ( 1st ` D ) |-> %s )" % (LT, LMAP(LT))
KF2_H = (KF1_H, LDEF)
LL = lambda t, y: "( ( L' ` %s ) ` %s )" % (t, y)
REC0Z = lambda e: "{ t e. %s | %s = <. %s , (/) >. }" % (COt, RX("D", "S", "T", "Z", ROOT("t")), e)
AXUb = lambda e: "( ( U ` %s ) ` S ) = %s" % (Ie(e), REC0Z(e))
KAXUALL_C = "A. e e. dom ( 1st ` D ) %s" % AXUb("e")
KHM1_C = "A. t e. dom ( 1st ` D ) ( -. t e. N -> A. h' e. %s %s e. ( %s i^i LW ) )" % (AX("U", "t"), KTW("h'"), KIC("t"))
HJB = lambda t: "( -. %s e. N -> A. y' e. ( %s i^i LW ) ( %s e. %s /\\ %s = y' ) )" % (t, KIC(t), LL(t, "y'"), AX("U", t), KTW(LL(t, "y'")))
KHJ_C = "A. t e. dom ( 1st ` D ) %s" % HJB("t")
HJIB = lambda t: "( -. %s e. N -> A. h' e. %s %s = h' )" % (t, AX("U", t), LL(t, KTW("h'")))
KHJI_C = "A. t e. dom ( 1st ` D ) %s" % HJIB("t")
ALLEb = lambda e: "( %s e. KEx /\\ %s e. _om /\\ A. k e. ( %s +o %s ) ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o )" % (Ae(e), Qe(e), Pp, Qe(e), Ae(e))
ALLE = "A. e e. dom ( 1st ` D ) %s" % ALLEb("e")
UIVb = lambda e: "( U ` %s ) = ( KMvi ` <. D , <. T , %s >. >. )" % (Ie(e), e)
UIV = "A. e e. dom ( 1st ` D ) %s" % UIVb("e")
VNIb = lambda e: "%s = (/)" % Qe(e)
VNI = "A. e e. dom ( 1st ` D ) %s" % VNIb("e")


class F1:
    """labels in a context extending KF1_H"""

    def __init__(self, p, c, axall=True):
        self.p, self.c = p, c
        self.axall = kasm.apply(p, c, "kaxuallw", KF1_H, KAXUALL_C, {}) if axall else None
        self.G0 = Glob(p, c)
        g = c.get
        self.zr = g("Z = %s" % R0)
        self.tin = kasm.apply(p, c, "ktwin", KTWIN_H, KTWIN_C, {})
        self.tij = kasm.apply(p, c, "ktwinj", KTWINJ_H, KTWINJ_C, {})
        self.vN, self.vM, self.vK = g("N e. _V"), g("M e. _V"), g("K e. _V")
        V3a = "( D e. _V /\\ S e. _V /\\ T e. _V )"
        G0 = self.G0
        self.V6 = CVH
        self.v6 = c.st("3jca", [c.st("3jca", [G0.vD, G0.vS, G0.vT], V3a), c.st("jca", [G0.vZ, self.vN], "( Z e. _V /\\ N e. _V )"),
                                c.st("jca", [self.vM, self.vK], "( M e. _V /\\ K e. _V )")], self.V6)

    def axu(self, cc, chain, x, xD):
        """( cc.H -> ( ( U ` Ie x ) ` S ) = REC0Z ( x ) ) from xD : ( cc.H -> x e. dom ( 1st ` D ) )"""
        p, g = self.p, cc.get
        if self.axall is not None:
            return rsp_at(p, cc, "e", x, "dom ( 1st ` D )", AXUb, up(p, self.axall, KAXUALL_C, chain), xD)
        al = rsp_at(p, cc, "e", x, "dom ( 1st ` D )", ALLEb, g(ALLE), xD)
        ui = rsp_at(p, cc, "e", x, "dom ( 1st ` D )", UIVb, g(UIV), xD)
        vq = rsp_at(p, cc, "e", x, "dom ( 1st ` D )", VNIb, g(VNI), xD)
        facts = {"%s e. KEx" % Ae(x): cc.st("simp1d", [al], "%s e. KEx" % Ae(x)), "%s e. _om" % Qe(x): cc.st("simp2d", [al], "%s e. _om" % Qe(x)),
                 UIVb(x): ui, VNIb(x): vq, "%s e. dom ( 1st ` D )" % x: xD}
        ax = kasm.apply(p, cc, "kaxu", tinst(KAXU_H, {"E": x}), tinst(KAXU_C, {"E": x}), facts)
        UXS = "( ( U ` %s ) ` S )" % Ie(x)
        zq = cc.st("syl", [g("Z = %s" % R0), p.st("!cong", [], "( Z = %s -> %s = %s )" % (R0, REC0Z(x), REC0R(x)))], "%s = %s" % (REC0Z(x), REC0R(x)))
        return cc.st("eqtr4d", [ax, zq], "%s = %s" % (UXS, REC0Z(x)))

    def in_ax(self, cc, chain, x, xD, w, wAX):
        """from wAX : ( cc.H -> w e. AX ( U , x ) ) get ( w e. COt , RF ( w ) = x )"""
        p = self.p
        wU = cc.st("elin1d", [wAX], "%s e. ( ( U ` %s ) ` S )" % (w, Ie(x)))
        wR = cc.st("eleqtrd", [wU, self.axu(cc, chain, x, xD)], "%s e. %s" % (w, REC0Z(x)))
        RXw = lambda t: "%s = <. %s , (/) >." % (RX("D", "S", "T", "Z", ROOT(t)), x)
        er = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (w, RXw("t"), RXw(w)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (w, REC0Z(x), w, COt, RXw(w)))
        both = cc.st("sylib", [wR, er], "( %s e. %s /\\ %s )" % (w, COt, RXw(w)))
        wC = cc.st("simpld", [both], "%s e. %s" % (w, COt))
        rx = cc.st("simprd", [both], RXw(w))
        o1 = p.st("op1st", [p.st("vex", [], "%s e. _V" % x), p.st("0ex", [], "(/) e. _V")], "( 1st ` <. %s , (/) >. ) = %s" % (x, x))
        rf = cc.st("eqtrd", [cc.st("fveq2d", [rx], "%s = ( 1st ` <. %s , (/) >. )" % (RF(w), x)), cc.st("a1i", [o1], "( 1st ` <. %s , (/) >. ) = %s" % (x, x))], "%s = %s" % (RF(w), x))
        return wC, rf

    def co_ax(self, cc, chain, x, xD, w, wC, rf):
        """from w e. COt and RF ( w ) = x get w e. AX ( U , x )"""
        p, g = self.p, cc.get
        RXW = RX("D", "S", "T", "Z", ROOT(w))
        wV = p.st("vex", [], "%s e. _V" % w)
        rV = p.st("uniex", [p.st("imaex", [wV], "( %s \" { (/) } ) e. _V" % w)], "%s e. _V" % ROOT(w))
        rfD = cc.st("eqeltrd", [rf, xD], "%s e. dom ( 1st ` D )" % RF(w))
        G0 = self.G0
        H5 = "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) ) /\\ ( %s /\\ %s e. dom ( 1st ` D ) ) )" % (ROOT(w), VNI, RF(w))
        h5 = cc.st("jca", [cc.st("jca", [cc.st("jca", [up(p, G0.vD, "D e. _V", chain), up(p, G0.vS, "S e. _V", chain)], "( D e. _V /\\ S e. _V )"),
                                          cc.st("3jca", [up(p, G0.vT, "T e. _V", chain), up(p, G0.vZ, "Z e. _V", chain), cc.st("a1i", [rV], "%s e. _V" % ROOT(w))], "( T e. _V /\\ Z e. _V /\\ %s e. _V )" % ROOT(w))],
                                 "( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) )" % ROOT(w)),
                           cc.st("jca", [g(VNI), rfD], "( %s /\\ %s e. dom ( 1st ` D ) )" % (VNI, RF(w)))], H5)
        r0 = cc.st("syl", [h5, p.st("kmrx0", [], "( %s -> %s = <. %s , (/) >. )" % (H5, RXW, RF(w)))], "%s = <. %s , (/) >." % (RXW, RF(w)))
        r1 = cc.st("eqtrd", [r0, cc.st("opeq1d", [rf], "<. %s , (/) >. = <. %s , (/) >." % (RF(w), x))], "%s = <. %s , (/) >." % (RXW, x))
        RXw = lambda t: "%s = <. %s , (/) >." % (RX("D", "S", "T", "Z", ROOT(t)), x)
        er = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (w, RXw("t"), RXw(w)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (w, REC0Z(x), w, COt, RXw(w)))
        wR = cc.st("sylibr", [cc.st("jca", [wC, r1], "( %s e. %s /\\ %s )" % (w, COt, RXw(w))), er], "%s e. %s" % (w, REC0Z(x)))
        wU = cc.st("eleqtrrd", [wR, self.axu(cc, chain, x, xD)], "%s e. ( ( U ` %s ) ` S )" % (w, Ie(x)))
        wL = self.tree_lw(cc, chain, w, wC)
        return cc.st("elind", [wU, wL], "%s e. %s" % (w, AX("U", x)))

    def tree_lw(self, cc, chain, w, wC):
        p, G0 = self.p, self.G0
        tW = cc.st("sseldd", [up(p, G0.cos, "%s C_ %s" % (COt, WTt), chain), wC], "%s e. %s" % (w, WTt))
        return cc.st("syl2anc", [up(p, G0.wtl, "%s e. LW" % WTt, chain), tW, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (WTt, w, WTt, w))], "%s e. LW" % w)

    def kto_lw(self, cc, chain, w, wC):
        p, G0 = self.p, self.G0
        tW = cc.st("sseldd", [up(p, G0.cos, "%s C_ %s" % (COt, WTt), chain), wC], "%s e. %s" % (w, WTt))
        return cc.st("syl2anc", [up(p, self.v6, self.V6, chain), tW, p.st("ktwlw", [], "( ( %s /\\ %s e. %s ) -> %s e. LW )" % (self.V6, w, WTt, KTW(w)))], "%s e. LW" % KTW(w))

    def inj(self, cc, chain, x, nN, a, aC, arf, b, bC, brf, eq):
        """a = b from a , b e. COt with RF = x , -. x e. N and KTW ( a ) = KTW ( b )"""
        p = self.p
        bI = cc.st("sseldd", [up(p, self.tij, "%s C_ %s" % (COt, HI), chain), bC], "%s e. %s" % (b, HI))
        hp = cc.st("sylib", [bI, p.st("elab", [p.st("vex", [], "%s e. _V" % b), p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (b, HIP("w"), HIP(b)))], "( %s e. %s <-> %s )" % (b, HI, HIP(b)))], HIP(b))
        hp2, H2 = rw(p, cc, hp, HIP(b), brf, RF(b), x)
        al = cc.st("mpd", [nN, hp2], H2.split(" -> ", 1)[1][:-2])
        body = lambda v: "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (RF(v), x, KTW(v), KTW(b), v, b)
        assert H2 == "( -. %s e. N -> A. v e. %s %s )" % (x, COt, body("v")), H2[:300]
        ia = rsp_at(p, cc, "v", a, COt, body, al, aC)
        return cc.st("mpd", [cc.st("jca", [arf, eq], "( %s = %s /\\ %s = %s )" % (RF(a), x, KTW(a), KTW(b))), ia], "%s = %s" % (a, b))

    def ll_eq(self, cc, x, xD, y, yL):
        """( cc.H -> LL ( x , y ) = RIO ( x , y ) ) from x e. dom ( 1st ` D ) and y e. LW"""
        p = self.p
        MAPL = "( %s e. dom ( 1st ` D ) |-> %s )" % (LT, LMAP(LT))
        l1 = cc.st("fveq1d", [cc.get(LDEF)], "( L' ` %s ) = ( %s ` %s )" % (x, MAPL, x))
        mV = p.st("mptex", [p.st("lwex", [], "LW e. _V")], "%s e. _V" % LMAP(x))
        fv1 = cc.st("syl", [xD, p.st("fvmpt", [p.st("!cong", [], "( %s = %s -> %s = %s )" % (LT, x, LMAP(LT), LMAP(x))), p.st("eqid", [], "%s = %s" % (MAPL, MAPL)), mV],
                                     "( %s e. dom ( 1st ` D ) -> ( %s ` %s ) = %s )" % (x, MAPL, x, LMAP(x)))], "( %s ` %s ) = %s" % (MAPL, x, LMAP(x)))
        l2 = cc.st("eqtrd", [l1, fv1], "( L' ` %s ) = %s" % (x, LMAP(x)))
        l3 = cc.st("fveq1d", [l2], "%s = ( %s ` %s )" % (LL(x, y), LMAP(x), y))
        fv2 = cc.st("syl", [yL, p.st("fvmpt", [p.st("!cong", [], "( %s = %s -> %s = %s )" % (LY, y, RIO(x, LY), RIO(x, y))), p.st("eqid", [], "%s = %s" % (LMAP(x), LMAP(x))), p.st("riotaex", [], "%s e. _V" % RIO(x, y))],
                                     "( %s e. LW -> ( %s ` %s ) = %s )" % (y, LMAP(x), y, RIO(x, y)))], "( %s ` %s ) = %s" % (LMAP(x), y, RIO(x, y)))
        return cc.st("eqtrd", [l3, fv2], "%s = %s" % (LL(x, y), RIO(x, y)))

    def riota_eq(self, cc, chain, x, xD, nN, y, yL, b, bAX, bC, brf, eqb):
        """( cc.H -> LL ( x , y ) = b ) from b e. AX ( U , x ) (a coherent tree of x) with KTW ( b ) = y"""
        p = self.p
        AXx = AX("U", x)
        c7 = Ctx(p, (cc.t, "%s e. %s" % (XV, AXx)))
        ch7 = chain + [c7.H]
        U7 = lambda lab, st: up(p, lab, st, [cc.H, c7.H])
        xC, xrf = self.in_ax(c7, ch7, x, U7(xD, "%s e. dom ( 1st ` D )" % x), XV, c7.get("%s e. %s" % (XV, AXx)))
        c8 = Ctx(p, (c7.t, "%s = %s" % (KTW(XV), y)))
        ch8 = ch7 + [c8.H]
        U8 = lambda lab, st: up(p, lab, st, [cc.H, c7.H, c8.H])
        U78 = lambda lab, st: up(p, lab, st, [c7.H, c8.H])
        e8 = c8.st("eqtr4d", [c8.get("%s = %s" % (KTW(XV), y)), U8(eqb, "%s = %s" % (KTW(b), y))], "%s = %s" % (KTW(XV), KTW(b)))
        xb = self.inj(c8, ch8, x, U8(nN, "-. %s e. N" % x), XV, U78(xC, "%s e. %s" % (XV, COt)), U78(xrf, "%s = %s" % (RF(XV), x)),
                      b, U8(bC, "%s e. %s" % (b, COt)), U8(brf, "%s = %s" % (RF(b), x)), e8)
        i1 = p.st("ex", [xb], "( %s -> ( %s = %s -> %s = %s ) )" % (c7.H, KTW(XV), y, XV, b))
        c9 = Ctx(p, (c7.t, "%s = %s" % (XV, b)))
        e9 = c9.st("syl", [c9.get("%s = %s" % (XV, b)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (XV, b, KTW(XV), KTW(b)))], "%s = %s" % (KTW(XV), KTW(b)))
        e9b = c9.st("eqtrd", [e9, up(p, eqb, "%s = %s" % (KTW(b), y), [cc.H, c7.H, c9.H])], "%s = %s" % (KTW(XV), y))
        i2 = p.st("ex", [e9b], "( %s -> ( %s = %s -> %s = %s ) )" % (c7.H, XV, b, KTW(XV), y))
        bi = c7.st("impbid", [i1, i2], "( %s = %s <-> %s = %s )" % (KTW(XV), y, XV, b))
        RB = "A. %s e. %s ( %s = %s <-> %s = %s )" % (XV, AXx, KTW(XV), y, XV, b)
        ral = p.st("ralrimiva", [bi], "( %s -> %s )" % (cc.H, RB))
        EU1 = "E! %s e. %s %s = %s" % (XV, AXx, KTW(XV), y)
        EU2 = "E! %s e. %s %s = %s" % (LX, AXx, KTW(LX), y)
        ru = cc.st("syl2anc", [bAX, ral, p.st("reu6i", [], "( ( %s e. %s /\\ %s ) -> %s )" % (b, AXx, RB, EU1))], EU1)
        cb = p.st("cbvreuvw", [p.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (XV, LX, KTW(XV), y, KTW(LX), y))], "( %s <-> %s )" % (EU1, EU2))
        ru2 = cc.st("sylib", [ru, cb], EU2)
        r2 = p.st("riota2", [p.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (LX, b, KTW(LX), y, KTW(b), y))],
                  "( ( %s e. %s /\\ %s ) -> ( %s = %s <-> %s = %s ) )" % (b, AXx, EU2, KTW(b), y, RIO(x, y), b))
        rb = cc.st("mpbid", [eqb, cc.st("syl2anc", [bAX, ru2, r2], "( %s = %s <-> %s = %s )" % (KTW(b), y, RIO(x, y), b))], "%s = %s" % (RIO(x, y), b))
        return cc.st("eqtrd", [self.ll_eq(cc, x, xD, y, yL), rb], "%s = %s" % (LL(x, y), b))


def gen_kaxuallw():
    p = P("kaxuallw", "v2: ` kaxu ` for every former, in ` kontw ` 's context with ` Z = R0 ` .")
    c = Ctx(p, KF1_H)
    f = F1(p, c, axall=False)

    def prove_e(c2):
        return f.axu(c2, [c.H, c2.H], TV, c2.get("%s e. dom ( 1st ` D )" % TV))
    ral_intro(p, c, "e", TV, "dom ( 1st ` D )", AXUb, prove_e)
    p.done()


def gen_khm1w():
    p = P("khm1w", "v2: ` KTw ` maps an auxiliary former's value at Step 4c's model into its template's value (in ` LW ` ).")
    c = Ctx(p, KF1_H)
    f = F1(p, c)
    BODYH = lambda t: "A. h' e. %s %s e. ( %s i^i LW )" % (AX("U", t), KTW("h'"), KIC(t))

    def prove_t(c2):
        tD = c2.get("%s e. dom ( 1st ` D )" % TV)
        c3 = Ctx(p, (c2.t, "-. %s e. N" % TV))

        def prove_h(c4):
            ch4 = [c.H, c2.H, c3.H, c4.H]
            tD4 = up(p, tD, "%s e. dom ( 1st ` D )" % TV, [c2.H, c3.H, c4.H])
            hC, hrf = f.in_ax(c4, ch4, TV, tD4, HV_, c4.get("%s e. %s" % (HV_, AX("U", TV))))
            hS = c4.st("sseldd", [up(p, f.tin, "%s C_ %s" % (COt, HS), ch4), hC], "%s e. %s" % (HV_, HS))
            hp = c4.st("sylib", [hS, p.st("elab", [p.st("vex", [], "%s e. _V" % HV_), p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (HV_, HPROP("w"), HPROP(HV_)))],
                                          "( %s e. %s <-> %s )" % (HV_, HS, HPROP(HV_)))], HPROP(HV_))
            hp2, H2 = rw(p, c4, hp, HPROP(HV_), hrf, RF(HV_), TV)
            assert H2 == "( -. %s e. N -> %s e. %s )" % (TV, KTW(HV_), KIC(TV))
            kI = c4.st("mpd", [c4.get("-. %s e. N" % TV), hp2], "%s e. %s" % (KTW(HV_), KIC(TV)))
            kL = f.kto_lw(c4, ch4, HV_, hC)
            return c4.st("elind", [kI, kL], "%s e. ( %s i^i LW )" % (KTW(HV_), KIC(TV)))
        r = ral_intro(p, c3, "h'", HV_, AX("U", TV), lambda h: "%s e. ( %s i^i LW )" % (KTW(h), KIC(TV)), prove_h)
        return p.st("ex", [r], "( %s -> ( -. %s e. N -> %s ) )" % (c2.H, TV, BODYH(TV)))
    ral_intro(p, c, "t", TV, "dom ( 1st ` D )", lambda t: "( -. %s e. N -> %s )" % (t, BODYH(t)), prove_t)
    p.done()


def gen_khjw():
    p = P("khjw", "v2: every value in ` LW ` of an auxiliary former's template is ` KTw ` of its preimage under ` L' ` , a coherent tree of the former.")
    c = Ctx(p, KF2_H)
    f = F1(p, c)
    kon = kasm.apply(p, c, "kontw", KONTO_H, KONTO_C, {})
    GY = lambda t, y: "( %s e. %s /\\ %s = %s )" % (LL(t, y), AX("U", t), KTW(LL(t, y)), y)
    BODYY = lambda t: "A. y' e. ( %s i^i LW ) %s" % (KIC(t), GY(t, "y'"))

    def prove_t(c2):
        tD = c2.get("%s e. dom ( 1st ` D )" % TV)
        c3 = Ctx(p, (c2.t, "-. %s e. N" % TV))

        def prove_y(c4):
            ch4 = [c.H, c2.H, c3.H, c4.H]
            tD4 = up(p, tD, "%s e. dom ( 1st ` D )" % TV, [c2.H, c3.H, c4.H])
            nN4 = c4.get("-. %s e. N" % TV)
            yIn = c4.get("%s e. ( %s i^i LW )" % (YV, KIC(TV)))
            yK = c4.st("elin1d", [yIn], "%s e. %s" % (YV, KIC(TV)))
            yL = c4.st("elin2d", [yIn], "%s e. LW" % YV)
            pr = c4.st("syl", [up(p, kon, KONTO_C, ch4), p.st("spvv", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (EU, YV, PRE(EU), PRE(YV)))], "( %s -> %s )" % (KONTO_C, PRE(YV)))], PRE(YV))
            PSI = lambda v, xx: "( %s = %s /\\ %s = %s )" % (RF(v), xx, KTW(v), YV)
            PREb = lambda xx: "( ( -. %s e. N /\\ %s e. %s ) -> E. v e. %s %s )" % (xx, YV, KIC(xx), COt, PSI("v", xx))
            assert PRE(YV) == "A. x e. dom ( 1st ` D ) %s" % PREb("x")
            pt = rsp_at(p, c4, "x", TV, "dom ( 1st ` D )", PREb, pr, tD4)
            ex1 = c4.st("mpd", [c4.st("jca", [nN4, yK], "( -. %s e. N /\\ %s e. %s )" % (TV, YV, KIC(TV))), pt], "E. v e. %s %s" % (COt, PSI("v", TV)))
            cb = p.st("cbvrexvw", [p.st("!cong", [], "( v = %s -> ( %s <-> %s ) )" % (VV, PSI("v", TV), PSI(VV, TV)))], "( E. v e. %s %s <-> E. %s e. %s %s )" % (COt, PSI("v", TV), VV, COt, PSI(VV, TV)))
            ex2 = c4.st("sylib", [ex1, cb], "E. %s e. %s %s" % (VV, COt, PSI(VV, TV)))
            c5 = Ctx(p, (c4.t, "%s e. %s" % (VV, COt)))
            c6 = Ctx(p, (c5.t, PSI(VV, TV)))
            ch6 = ch4 + [c5.H, c6.H]
            U6 = lambda lab, st: up(p, lab, st, [c4.H, c5.H, c6.H])
            vC = up(p, c5.get("%s e. %s" % (VV, COt)), "%s e. %s" % (VV, COt), [c5.H, c6.H])
            vrf = c6.st("simpld", [c6.get(PSI(VV, TV))], "%s = %s" % (RF(VV), TV))
            vk = c6.st("simprd", [c6.get(PSI(VV, TV))], "%s = %s" % (KTW(VV), YV))
            tD6 = U6(tD4, "%s e. dom ( 1st ` D )" % TV)
            vAX = f.co_ax(c6, ch6, TV, tD6, VV, vC, vrf)
            le = f.riota_eq(c6, ch6, TV, tD6, U6(nN4, "-. %s e. N" % TV), YV, U6(yL, "%s e. LW" % YV), VV, vAX, vC, vrf, vk)
            g1 = c6.st("eqeltrd", [le, vAX], "%s e. %s" % (LL(TV, YV), AX("U", TV)))
            g2 = c6.st("eqtrd", [c6.st("syl", [le, p.st("!cong", [], "( %s = %s -> %s = %s )" % (LL(TV, YV), VV, KTW(LL(TV, YV)), KTW(VV)))], "%s = %s" % (KTW(LL(TV, YV)), KTW(VV))), vk],
                         "%s = %s" % (KTW(LL(TV, YV)), YV))
            g6 = c6.st("jca", [g1, g2], GY(TV, YV))
            imp = p.st("ex", [g6], "( %s -> ( %s -> %s ) )" % (c5.H, PSI(VV, TV), GY(TV, YV)))
            rl = p.st("rexlimdva", [imp], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c4.H, VV, COt, PSI(VV, TV), GY(TV, YV)))
            return c4.st("mpd", [ex2, rl], GY(TV, YV))
        r = ral_intro(p, c3, "y'", YV, "( %s i^i LW )" % KIC(TV), lambda y: GY(TV, y), prove_y)
        return p.st("ex", [r], "( %s -> ( -. %s e. N -> %s ) )" % (c2.H, TV, BODYY(TV)))
    ral_intro(p, c, "t", TV, "dom ( 1st ` D )", HJB, prove_t)
    p.done()


def gen_khjiw():
    p = P("khjiw", "v2: the preimage under ` L' ` of ` KTw ` of a coherent tree of an auxiliary former is the tree.")
    c = Ctx(p, KF2_H)
    f = F1(p, c)

    def prove_t(c2):
        tD = c2.get("%s e. dom ( 1st ` D )" % TV)
        c3 = Ctx(p, (c2.t, "-. %s e. N" % TV))

        def prove_h(c4):
            ch4 = [c.H, c2.H, c3.H, c4.H]
            tD4 = up(p, tD, "%s e. dom ( 1st ` D )" % TV, [c2.H, c3.H, c4.H])
            hAX = c4.get("%s e. %s" % (HV_, AX("U", TV)))
            hC, hrf = f.in_ax(c4, ch4, TV, tD4, HV_, hAX)
            kL = f.kto_lw(c4, ch4, HV_, hC)
            eq = c4.st("a1i", [p.st("eqid", [], "%s = %s" % (KTW(HV_), KTW(HV_)))], "%s = %s" % (KTW(HV_), KTW(HV_)))
            return f.riota_eq(c4, ch4, TV, tD4, c4.get("-. %s e. N" % TV), KTW(HV_), kL, HV_, hAX, hC, hrf, eq)
        r = ral_intro(p, c3, "h'", HV_, AX("U", TV), lambda h: "%s = %s" % (LL(TV, KTW(h)), h), prove_h)
        return p.st("ex", [r], "( %s -> %s )" % (c2.H, HJIB(TV)))
    ral_intro(p, c, "t", TV, "dom ( 1st ` D )", HJIB, prove_t)
    p.done()


if __name__ == "__main__":
    gen_kaxuallw()
    gen_khm1w()
    gen_khjw()
    gen_khjiw()
    open("k97g.msrc", "w").write("\n".join(kh.L) + "\n")
