#!/usr/bin/env python3
"""Step 4d (k77, third part): kapptr, the value of a recursor constant
applied as in a rule (k44e's ` APPt ` ) at the restored constant values
` V ` and a valuation ` W ` against its value at the auxiliary model ` U `
and a valuation ` W' ` (v1: no parameters, no indices).  Both are curried
applications of the constant's value to the valuation ` ZV ` ( ` ZU ` ) made
of the major premise's value on top of the arguments read off ` W ` ( ` W' ` )
( ` kappsp ` ); the restored recursor's value ` F ` applied to ` ZV ` is the
auxiliary recursor's value applied to a valuation ` Y ` ( ` krecap ` ), and
` Y ` agrees with ` ZU ` on the ` NS ` binders.  Writes k77c.msrc."""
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
HVR = "( ( V ` R ) ` s ) = F"
HRC = "%s = %s" % (AW("F", NS, ZV), AW("( ( U ` R ) ` s )", NS, "Y"))
HCT = "A. o e. %s ( Y ` o ) = ( %s ` o )" % (NS, ZU)
KAPPTR_H = ((("V e. %s" % D3, "U e. %s" % D3, "s e. %s" % D1), ("R e. _om", "E e. _om", "K e. _om"), (("%s e. _om" % Pp, "%s e. _om" % Mm, "%s e. _om" % NF), ("%s = (/)" % Pp, "%s = (/)" % Qq))),
            (("C e. KEx", "M e. KEx"), ("W e. %s" % D2, "W' e. %s" % D2), ("Y e. %s" % D2, HCT)),
            (HVR, HRC))
KAPPTR_C = "%s = %s" % (WGv(APPt, "W", "V"), WGv(APPt, "W'", "U"))


def gen_kapptr():
    p = P("kapptr", "v1: a recursor constant applied as in a rule takes at the restored constant values the value it takes at the auxiliary model and a converted valuation, "
          "when the restored recursor's value applied to the valuation made of the arguments is the auxiliary recursor's value applied to one agreeing with the converted arguments.")
    c = Ctx(p, KAPPTR_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    sV, sU, sS, sR, sE, kO = g("V e. %s" % D3), g("U e. %s" % D3), g("s e. %s" % D1), g("R e. _om"), g("E e. _om"), g("K e. _om")
    sP, sM, sN, p0, q0 = g(om(Pp)), g(om(Mm)), g(om(NF)), g("%s = (/)" % Pp), g("%s = (/)" % Qq)
    cK, mK, wD, w2D, yD = g("C e. KEx"), g("M e. KEx"), g("W e. %s" % D2), g("W' e. %s" % D2), g("Y e. %s" % D2)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    qO = c.st("eqeltrd", [q0, z0], om(Qq))
    SPM = "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
    A = Arith(p, c, {Pp: sP, Qq: qO, Mm: sM, NF: sN})
    spm = A.mem(SPM)
    # NR = NS
    nr1, NR1 = eq_sub(p, c, p0, Pp, "(/)", NR)
    nr2, NR2 = eq_sub(p, c, q0, Qq, "(/)", NR1)
    nr3 = Arith(p, c, {Mm: sM, NF: sN}).eq(NR2, NS)
    nrs = c.st("3eqtrd", [nr1, nr2, nr3], "%s = %s" % (NR, NS))
    # SPA at no indices
    SPA0 = "A. o e. (/) ( 1st ` ( C KSp o ) ) = 3o"
    spa0 = c.st("a1i", [p.st("ral0", [], SPA0)], SPA0)
    spa, _ = rw(p, c, spa0, SPA0, c.st("eqcomd", [q0], "(/) = %s" % Qq), "(/)", Qq)

    def side(Wv, wl, X, Xl, Zf):
        """kappsp at the valuation Wv and the constant values X"""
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
        return ap, zD
    apV, zvD = side("W", wD, "V", sV, ZV)
    apU, zuD = side("W'", w2D, "U", sU, ZU)
    RV, RU = "( ( V ` R ) ` s )", "( ( U ` R ) ` s )"
    nsO = Arith(p, c, {Mm: sM, NF: sN}).mem(NS)
    l1, _ = rw(p, c, apV, "%s = %s" % (WGv(APPt, "W", "V"), AW(RV, NR, ZV)), nrs, NR, NS)
    l2 = c.st("eqtrd", [l1, c.st("fveq2d", [c.st("opeq1d", [g(HVR)], "<. %s , <. %s , %s >. >. = <. F , <. %s , %s >. >." % (RV, NS, ZV, NS, ZV))], "%s = %s" % (AW(RV, NS, ZV), AW("F", NS, ZV)))],
               "%s = %s" % (WGv(APPt, "W", "V"), AW("F", NS, ZV)))
    l3 = c.st("eqtrd", [l2, g(HRC)], "%s = %s" % (WGv(APPt, "W", "V"), AW(RU, NS, "Y")))
    ruV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % RU)], "%s e. _V" % RU)
    ag = kawext_at(p, c, NS, nsO, ZU, zuD, RU, ruV, "Y", yD, g(HCT))
    l4 = c.st("eqtrd", [l3, ag], "%s = %s" % (WGv(APPt, "W", "V"), AW(RU, NS, ZU)))
    r1, _ = rw(p, c, apU, "%s = %s" % (WGv(APPt, "W'", "U"), AW(RU, NR, ZU)), nrs, NR, NS)
    c.st("eqtr4d", [l4, r1], KAPPTR_C)
    p.done()


if __name__ == "__main__":
    gen_kapptr()
    open("k77c.msrc", "w").write("\n".join(kh.L) + "\n")
