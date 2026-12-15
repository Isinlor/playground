#!/usr/bin/env python3
"""v3 (k106, thirteenth part): kapptrp, k77c's ` kapptr ` with parameters
( ` Pp ` general, no indices).  A recursor constant applied as in a rule
(k44e's ` APPt ` ) is its value applied to the ` Pp +o NS ` arguments read
off the valuation ( ` kappsp ` ); when the valuation past the motives and
minor premises is the parameters' valuation ` Z ` , the first ` Pp `
applications are the constant's value applied to ` Z ` ( ` kawcmp ` ,
` kawext ` ), which at the restored constant values ` V ` is the restored
recursor's value at ` Z ` ( ` HVR ` ) and at the auxiliary model ` U ` the
auxiliary recursor's value at ` Z ` .  The rest is k77c's argument.
Writes k106m.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from karith import Arith
from k13b import D1, D2, D3, up, rw, eq_sub
from k13c import AW, rsp_at, ral_intro
from k16a import SPA
from k16d import elnn_l, fvmpt_at
from k41h import Pp, NF, Mm
from k41e import Qq
from k41f import NRm as NR
from k44e import APPt, kawext_at
from k72a import NS, NFM
from k77a import KAPPSP_H, KAPPSP_C
del kh.L[:]

WGv = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
ZVf = lambda W, X: "( ( w e. _om |-> ( %s ` ( K +o w ) ) ) KCons %s )" % (W, WGv("M", W, X))
ZV, ZU = ZVf("W", "V"), ZVf("W'", "U")
PNS = "( %s +o %s )" % (Pp, NS)
SHn = lambda C: "( v1 e. _om |-> ( %s ` ( %s +o v1 ) ) )" % (C, NS)
SHW = lambda W: "A. w e. _om ( %s ` ( ( K +o %s ) +o w ) ) = ( Z ` w )" % (W, NFM)
RV, RU = "( ( V ` R ) ` s )", "( ( U ` R ) ` s )"
GU = AW(RU, Pp, "Z")
HVR = "%s = F" % AW(RV, Pp, "Z")
HRC = "%s = %s" % (AW("F", NS, ZV), AW(GU, NS, "Y"))
HCT = "A. o e. %s ( Y ` o ) = ( %s ` o )" % (NS, ZU)
KAPPTRP_H = ((("V e. %s" % D3, "U e. %s" % D3, "s e. %s" % D1), ("R e. _om", "E e. _om", "K e. _om"), (("%s e. _om" % Pp, "%s e. _om" % Mm, "%s e. _om" % NF), ("%s = (/)" % Qq, "Z e. %s" % D2))),
             (("C e. KEx", "M e. KEx"), (("W e. %s" % D2, SHW("W")), ("W' e. %s" % D2, SHW("W'"))), ("Y e. %s" % D2, HCT)),
             (HVR, HRC))
KAPPTRP_C = "%s = %s" % (WGv(APPt, "W", "V"), WGv(APPt, "W'", "U"))


def gen_kapptrp():
    p = P("kapptrp", "v3: a recursor constant applied as in a rule takes at the restored constant values the value it takes at the auxiliary model and a converted valuation, "
          "when the valuations past the motives and minor premises are the parameters' valuation ` Z ` , the restored recursor's value at ` Z ` is ` F ` , and ` F ` applied to the valuation made of "
          "the arguments is the auxiliary recursor's value at ` Z ` applied to one agreeing with the converted arguments.")
    c = Ctx(p, KAPPTRP_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    sV, sU, sS, kO = g("V e. %s" % D3), g("U e. %s" % D3), g("s e. %s" % D1), g("K e. _om")
    sP, sM, sN, q0, zD2 = g(om(Pp)), g(om(Mm)), g(om(NF)), g("%s = (/)" % Qq), g("Z e. %s" % D2)
    mK, wD, w2D, yD = g("M e. KEx"), g("W e. %s" % D2), g("W' e. %s" % D2), g("Y e. %s" % D2)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    qO = c.st("eqeltrd", [q0, z0], om(Qq))
    SPM = "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
    A = Arith(p, c, {Pp: sP, Qq: qO, Mm: sM, NF: sN})
    spm = A.mem(SPM)
    # NR = Pp +o NS
    nr2, NR2 = eq_sub(p, c, q0, Qq, "(/)", NR)
    nr3 = Arith(p, c, {Pp: sP, Mm: sM, NF: sN}).eq(NR2, PNS)
    nrs = c.st("eqtrd", [nr2, nr3], "%s = %s" % (NR, PNS))
    nsO = Arith(p, c, {Mm: sM, NF: sN}).mem(NS)
    # SPA at no indices
    SPA0 = "A. o e. (/) ( 1st ` ( C KSp o ) ) = 3o"
    spa0 = c.st("a1i", [p.st("ral0", [], SPA0)], SPA0)
    spa, _ = rw(p, c, spa0, SPA0, c.st("eqcomd", [q0], "(/) = %s" % Qq), "(/)", Qq)

    def side(Wv, wl, X, Xl, Zf, Rv):
        """kappsp at the valuation Wv and the constant values X , then the parameters' part: ( c.H -> WGv ( APPt , Wv , X ) = AW ( AW ( Rv , Pp , Z ) , NS , Zf ) )"""
        WM = WGv("M", Wv, X)
        GW = "( w e. _om |-> ( %s ` ( K +o w ) ) )" % Wv
        gwD = c.st("syl2anc", [wl, kO, p.st("kshncl", [], "( ( %s e. %s /\\ K e. _om ) -> %s e. %s )" % (Wv, D2, GW, D2))], "%s e. %s" % (GW, D2))
        V3 = "( s e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, Wv, D2, X, D3)
        wmL = c.st("syl2anc", [mK, c.st("3jca", [sS, wl, Xl], V3), p.st("kilw", [], "( ( M e. KEx /\\ %s ) -> %s e. LW )" % (V3, WM))], "%s e. LW" % WM)
        zD = c.st("syl2anc", [gwD, wmL, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (GW, D2, WM, Zf, D2))], "%s e. %s" % (Zf, D2))
        gV, wmV = c.st("elexd", [gwD], "%s e. _V" % GW), c.st("elexd", [wmL], "%s e. _V" % WM)
        zz = c.st("syl2anc", [gV, wmV, p.st("kconsv0", [], "( ( %s e. _V /\\ %s e. _V ) -> ( %s ` (/) ) = %s )" % (GW, WM, Zf, WM))], "( %s ` (/) ) = %s" % (Zf, WM))
        ZSHb = lambda v: "( %s ` ( suc %s +o %s ) ) = ( %s ` ( K +o %s ) )" % (Zf, Qq, v, Wv, v)

        def pzs(c2):
            ch = [c.H, c2.H]
            L = lambda lab, st: up(p, lab, st, ch)
            vl = c2.get("a e. %s" % SPM)
            vO = elnn_l(p, c2, "a", vl, SPM, L(spm, om(SPM)))
            q1 = c2.st("suceqd", [L(q0, "%s = (/)" % Qq)], "suc %s = suc (/)" % Qq)
            a1 = c2.st("oveq1d", [q1], "( suc %s +o a ) = ( suc (/) +o a )" % Qq)
            a2 = Arith(p, c2, {"a": vO}).eq("( suc (/) +o a )", "suc a")
            e1 = c2.st("fveq2d", [c2.st("eqtrd", [a1, a2], "( suc %s +o a ) = suc a" % Qq)], "( %s ` ( suc %s +o a ) ) = ( %s ` suc a )" % (Zf, Qq, Zf))
            e2 = c2.st("syl3anc", [L(gV, "%s e. _V" % GW), L(wmV, "%s e. _V" % WM), vO, p.st("kconsvs", [], "( ( %s e. _V /\\ %s e. _V /\\ a e. _om ) -> ( %s ` suc a ) = ( %s ` a ) )" % (GW, WM, Zf, GW))],
                       "( %s ` suc a ) = ( %s ` a )" % (Zf, GW))
            e3 = fvmpt_at(p, c2, "w", GW, lambda w: "( %s ` ( K +o %s ) )" % (Wv, w), "a", vO, p.st("fvex", [], "( %s ` ( K +o a ) ) e. _V" % Wv))
            return c2.st("3eqtrd", [e1, e2, e3], ZSHb("a"))
        zsh = ral_intro(p, c, "v", "a", SPM, ZSHb, pzs)
        ZIX0 = "A. o e. (/) ( %s ` suc o ) = %s" % (Zf, WGv("( C KAg o )", Wv, X))
        zix, _ = rw(p, c, c.st("a1i", [p.st("ral0", [], ZIX0)], ZIX0), ZIX0, c.st("eqcomd", [q0], "(/) = %s" % Qq), "(/)", Qq)
        m = {"U": X, "W": Wv, "Z": Zf}
        Hk, Ck = tinst(KAPPSP_H, m), tinst(KAPPSP_C, m)
        ap = kasm.apply(p, c, "kappsp", Hk, Ck, {"%s e. %s" % (X, D3): Xl, "%s e. %s" % (Wv, D2): wl, "%s e. %s" % (Zf, D2): zD, om(Qq): qO, SPA("C", Qq): spa,
                                                  tinst(KAPPSP_H[2][0], m): zsh, tinst(KAPPSP_H[2][1], m): zix, tinst(KAPPSP_H[2][2], m): zz})
        assert Ck == "%s = %s" % (WGv(APPt, Wv, X), AW(Rv, NR, Zf)), Ck[:300]
        a1, A1_ = rw(p, c, ap, Ck, nrs, NR, PNS)
        # the valuation past the motives and minor premises is Z
        AGb = lambda o: "( %s ` %s ) = ( Z ` %s )" % (SHn(Zf), o, o)
        NA = "( %s +o a )" % NFM

        def pag(c2):
            ch = [c.H, c2.H]
            L = lambda lab, st: up(p, lab, st, ch)
            ol = c2.get("a e. %s" % Pp)
            oO = elnn_l(p, c2, "a", ol, Pp, L(sP, om(Pp)))
            A2 = Arith(p, c2, {"a": oO, NF: L(sN, om(NF)), Mm: L(sM, om(Mm)), "K": L(kO, om("K"))})
            e1 = fvmpt_at(p, c2, "v1", SHn(Zf), lambda w: "( %s ` ( %s +o %s ) )" % (Zf, NS, w), "a", oO, p.st("fvex", [], "( %s ` ( %s +o a ) ) e. _V" % (Zf, NS)))
            e2 = c2.st("fveq2d", [A2.eq("( %s +o a )" % NS, "suc %s" % NA)], "( %s ` ( %s +o a ) ) = ( %s ` suc %s )" % (Zf, NS, Zf, NA))
            e3 = c2.st("syl3anc", [L(gV, "%s e. _V" % GW), L(wmV, "%s e. _V" % WM), A2.mem(NA),
                                   p.st("kconsvs", [], "( ( %s e. _V /\\ %s e. _V /\\ %s e. _om ) -> ( %s ` suc %s ) = ( %s ` %s ) )" % (GW, WM, NA, Zf, NA, GW, NA))],
                       "( %s ` suc %s ) = ( %s ` %s )" % (Zf, NA, GW, NA))
            e4 = fvmpt_at(p, c2, "w", GW, lambda w: "( %s ` ( K +o %s ) )" % (Wv, w), NA, A2.mem(NA), p.st("fvex", [], "( %s ` ( K +o %s ) ) e. _V" % (Wv, NA)))
            e5 = c2.st("fveq2d", [A2.eq("( K +o %s )" % NA, "( ( K +o %s ) +o a )" % NFM)], "( %s ` ( K +o %s ) ) = ( %s ` ( ( K +o %s ) +o a ) )" % (Wv, NA, Wv, NFM))
            e6 = rsp_at(p, c2, "w", "a", "_om", lambda w: "( %s ` ( ( K +o %s ) +o %s ) ) = ( Z ` %s )" % (Wv, NFM, w, w), L(g(SHW(Wv)), SHW(Wv)), oO)
            r = e1
            lhs = "( %s ` a )" % SHn(Zf)
            for lab, rhs in ((e2, "( %s ` suc %s )" % (Zf, NA)), (e3, "( %s ` %s )" % (GW, NA)), (e4, "( %s ` ( K +o %s ) )" % (Wv, NA)),
                             (e5, "( %s ` ( ( K +o %s ) +o a ) )" % (Wv, NFM)), (e6, "( Z ` a )")):
                r = c2.st("eqtrd", [r, lab], "%s = %s" % (lhs, rhs))
            return r
        ag = ral_intro(p, c, "o", "a", Pp, AGb, pag)
        shD = c.st("syl2anc", [zD, nsO, p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (Zf, D2, NS, SHn(Zf), D2))], "%s e. %s" % (SHn(Zf), D2))
        rvV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % Rv)], "%s e. _V" % Rv)
        kx = kawext_at(p, c, Pp, sP, "Z", zD2, Rv, rvV, SHn(Zf), shD, ag)
        CMPH = "( ( %s e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s e. %s )" % (Rv, Pp, NS, Zf, D2)
        A0 = AW(AW(Rv, Pp, SHn(Zf)), NS, Zf)
        cm = c.st("syl", [c.st("jca", [c.st("3jca", [rvV, sP, nsO], "( %s e. _V /\\ %s e. _om /\\ %s e. _om )" % (Rv, Pp, NS)), zD], CMPH),
                          p.st("kawcmp", [], "( %s -> %s = %s )" % (CMPH, A0, AW(Rv, PNS, Zf)))], "%s = %s" % (A0, AW(Rv, PNS, Zf)))
        k2, K2 = eq_sub(p, c, kx, AW(Rv, Pp, SHn(Zf)), AW(Rv, Pp, "Z"), A0)
        assert K2 == AW(AW(Rv, Pp, "Z"), NS, Zf)
        assert A1_ == "%s = %s" % (WGv(APPt, Wv, X), AW(Rv, PNS, Zf))
        r = c.st("eqtr4d", [a1, cm], "%s = %s" % (WGv(APPt, Wv, X), A0))
        return c.st("eqtrd", [r, k2], "%s = %s" % (WGv(APPt, Wv, X), K2)), zD
    apV, zvD = side("W", wD, "V", sV, ZV, RV)
    apU, zuD = side("W'", w2D, "U", sU, ZU, RU)
    l1, _ = eq_sub(p, c, g(HVR), AW(RV, Pp, "Z"), "F", AW(AW(RV, Pp, "Z"), NS, ZV))
    l2 = c.st("3eqtrd", [apV, l1, g(HRC)], "%s = %s" % (WGv(APPt, "W", "V"), AW(GU, NS, "Y")))
    guV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % GU)], "%s e. _V" % GU)
    ag = kawext_at(p, c, NS, nsO, ZU, zuD, GU, guV, "Y", yD, g(HCT))
    l3 = c.st("eqtrd", [l2, ag], "%s = %s" % (WGv(APPt, "W", "V"), AW(GU, NS, ZU)))
    c.st("eqtr4d", [l3, apU], KAPPTRP_C)
    p.done()


if __name__ == "__main__":
    gen_kapptrp()
    open("k106m.msrc", "w").write("\n".join(kh.L) + "\n")
