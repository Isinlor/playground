#!/usr/bin/env python3
"""Step 4d (k77, first part): kappsp, the value of a recursor constant
applied to arguments read off a valuation, to the index arguments of a
spine and to a major premise, at any constant values ` U ` : the curried
application ` KAw ` of the constant's value at the levels ` s ` to the
valuation ` Z ` made of those values (k44e's ` kmvrbap ` before its last
step, which uses Step 4c's recursor value).  Used for the left side of a
restored rule and for its induction hypotheses, at the restored constant
values and at the auxiliary model.  Writes k77a.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import D1, D2, D3, rw, up
from k13c import AW, rsp_at, ral_intro
from k16a import RS, SPA
from k16b import US1, KLO
from k41h import Pp, NF, Mm
from k41e import Qq
from k41f import NRm as NR
from k16c import KIl
from k16d import elnn_l, fvmpt_at
from k17c import us1_klo
from k44e import RECt, HD, APPt, WG, ZS, GW, YQ, IVt, ZSH, ZIX, Z0, kawext_at
from karith import Arith
del kh.L[:]

SPM = "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
RV = "( ( U ` R ) ` s )"
KAPPSP_H = ((("U e. %s" % D3, "s e. %s" % D1, "R e. _om"), (("%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. _om" % Mm), ("%s e. _om" % NF, "E e. _om"))),
            (("C e. KEx", SPA("C", Qq), "M e. KEx"), ("K e. _om", "W e. %s" % D2), "Z e. %s" % D2),
            (ZSH, ZIX, Z0))
KAPPSP_C = "%s = %s" % (WG(APPt), AW(RV, NR, "Z"))


def gen_kappsp():
    p = P("kappsp", "The value of a recursor constant applied to arguments read off a valuation, to the index arguments of a spine and to a major premise is the curried application "
          "of the constant's value at the levels to the valuation made of those values.")
    c = Ctx(p, KAPPSP_H)
    g = c.get
    sU, sS, sR = g("U e. %s" % D3), g("s e. %s" % D1), g("R e. _om")
    sP, sQ, sM, sN = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("%s e. _om" % NF)
    cK, spc, mK, kO, wD, zD = g("C e. KEx"), g(SPA("C", Qq)), g("M e. KEx"), g("K e. _om"), g("W e. %s" % D2), g("Z e. %s" % D2)
    zsh, zix, z0 = g(ZSH), g(ZIX), g(Z0)
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM, NF: sN})
    spm, sQ1 = A.mem(SPM), A.mem("suc %s" % Qq)
    SRU = "( s e. %s /\\ W e. %s /\\ U e. %s )" % (D1, D2, D3)
    sru = c.st("3jca", [sS, wD, sU], SRU)
    # the recursor constant's value
    IFR = "if ( R e. _V , R , (/) )"
    LVn = lambda U_: "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` s ) )" % U_
    us1V = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % US1)
    KC0 = "( ( KI ` <. 2o , <. %s , %s >. >. ) ` <. s , <. W , U >. >. ) = ( ( U ` %s ) ` %s )" % (IFR, US1, IFR, LVn(US1))
    ki0 = c.st("syl", [sru, p.st("kict", [p.st("elimel", [p.st("0ex", [], "(/) e. _V")], "%s e. _V" % IFR), us1V], "( %s -> %s )" % (SRU, KC0))], KC0)
    rif = c.st("iftrued", [c.st("elexd", [sR], "R e. _V")], "%s = R" % IFR)
    ki1, _ = rw(p, c, ki0, KC0, rif, IFR, "R")
    U1o = "( i e. _om |-> <. 4o , i >. )"
    e1 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , i >. = <. 4o , i' >. )")], "%s = %s" % (U1o, US1))
    lv0 = c.st("syl", [sS, p.st("klvid", [], "( s e. %s -> %s = s )" % (D1, LVn(U1o)))], "%s = s" % LVn(U1o))
    lv, _ = rw(p, c, lv0, "%s = s" % LVn(U1o), c.st("a1i", [e1], "%s = %s" % (U1o, US1)), U1o, US1)
    recv = c.st("eqtrd", [ki1, c.st("fveq2d", [lv], "( ( U ` R ) ` %s ) = %s" % (LVn(US1), RV))], "%s = %s" % (WG(RECt("R")), RV))
    # the head
    BOD = lambda i_, r_: "%s = %s" % (KIl("( ( KBa ` <. %s , %s >. ) ` %s )" % (RECt("R"), SPM, i_), r_, "s", "U"), AW(KIl(RECt("R"), r_, "s", "U"), SPM, "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (r_, i_)))
    kb = p.st("kiba", [p.st("opex", [], "%s e. _V" % RECt("R"))], "( %s e. _om -> ( ( s e. %s /\\ U e. %s ) -> A. i e. _om A. r e. %s %s ) )" % (SPM, D1, D3, D2, BOD("i", "r")))
    kb1 = c.st("sylc", [spm, c.st("jca", [sS, sU], "( s e. %s /\\ U e. %s )" % (D1, D3)), kb], "A. i e. _om A. r e. %s %s" % (D2, BOD("i", "r")))
    kb2 = c.st("sylc", [c.st("jca", [kO, wD], "( K e. _om /\\ W e. %s )" % D2), kb1,
                        p.st("rspc2v", [p.st("!cong", [], "( i = K -> ( %s <-> %s ) )" % (BOD("i", "r"), BOD("K", "r"))), p.st("!cong", [], "( r = W -> ( %s <-> %s ) )" % (BOD("K", "r"), BOD("K", "W")))],
                             "( ( K e. _om /\\ W e. %s ) -> ( A. i e. _om A. r e. %s %s -> %s ) )" % (D2, D2, BOD("i", "r"), BOD("K", "W")))], BOD("K", "W"))
    hrec = c.st("eqtrd", [kb2, c.st("fveq2d", [c.st("opeq1d", [recv], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (WG(RECt("R")), SPM, GW, RV, SPM, GW))], "%s = %s" % (AW(WG(RECt("R")), SPM, GW), AW(RV, SPM, GW)))],
                "%s = %s" % (WG(HD("R", "K")), AW(RV, SPM, GW)))
    # GW agrees with Z after the indices and the major premise
    zsl = c.st("syl2anc", [zD, sQ1, p.st("kshncl", [], "( ( Z e. %s /\\ suc %s e. _om ) -> %s e. %s )" % (D2, Qq, ZS, D2))], "%s e. %s" % (ZS, D2))

    def pgw(c2):
        ch = [c.H, c2.H]
        vl = c2.get("a e. %s" % SPM)
        vo = elnn_l(p, c2, "a", vl, SPM, up(p, spm, "%s e. _om" % SPM, ch))
        z1 = fvmpt_at(p, c2, "u", ZS, lambda w: "( Z ` ( suc %s +o %s ) )" % (Qq, w), "a", vo, p.st("fvex", [], "( Z ` ( suc %s +o a ) ) e. _V" % Qq))
        g1 = fvmpt_at(p, c2, "w", GW, lambda w: "( W ` ( K +o %s ) )" % w, "a", vo, p.st("fvex", [], "( W ` ( K +o a ) ) e. _V"))
        zv = rsp_at(p, c2, "v", "a", SPM, lambda v: "( Z ` ( suc %s +o %s ) ) = ( W ` ( K +o %s ) )" % (Qq, v, v), up(p, zsh, ZSH, ch), vl)
        return c2.st("eqtr4d", [c2.st("eqtr4d", [g1, zv], "( %s ` a ) = ( Z ` ( suc %s +o a ) )" % (GW, Qq)), z1], "( %s ` a ) = ( %s ` a )" % (GW, ZS))
    pg = ral_intro(p, c, "o", "a", SPM, lambda o: "( %s ` %s ) = ( %s ` %s )" % (GW, o, ZS, o), pgw)
    gwD = c.st("syl2anc", [wD, kO, p.st("kshncl", [], "( ( W e. %s /\\ K e. _om ) -> %s e. %s )" % (D2, GW, D2))], "%s e. %s" % (GW, D2))
    rvV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % RV)], "%s e. _V" % RV)
    aeq = kawext_at(p, c, SPM, spm, ZS, zsl, RV, rvV, GW, gwD, pg)
    AWX = AW(RV, SPM, ZS)
    awxV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % AWX)], "%s e. _V" % AWX)
    # the index arguments are Z's entries after the major premise
    reK = c.st("syl2anc", [sR, c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( R e. _om /\\ %s e. %s ) -> %s e. KEx )" % (US1, KLO, RECt("R")))], "%s e. KEx" % RECt("R"))
    hdK = c.st("syl3anc", [reK, spm, kO, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ K e. _om ) -> %s e. KEx )" % (RECt("R"), SPM, HD("R", "K")))], "%s e. KEx" % HD("R", "K"))
    RSt = RS("C", Qq, HD("R", "K"))
    RSO = "( %s e. KEx /\\ %s = %s )" % (RSt, WG(RSt), AW(WG(HD("R", "K")), Qq, IVt))
    rs = c.st("syl2anc", [c.st("jca", [sru, hdK], "( %s /\\ %s e. KEx )" % (SRU, HD("R", "K"))), c.st("3jca", [cK, sQ, spc], "( C e. KEx /\\ %s e. _om /\\ %s )" % (Qq, SPA("C", Qq))),
                          p.st("kirs", [], "( ( ( %s /\\ %s e. KEx ) /\\ ( C e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (SRU, HD("R", "K"), Qq, SPA("C", Qq), RSO))], RSO)
    rsv = c.st("simprd", [rs], "%s = %s" % (WG(RSt), AW(WG(HD("R", "K")), Qq, IVt)))
    ivD = c.st("syl2anc", [sru, c.st("elexd", [cK], "C e. _V"), p.st("kargsd2", [], "( ( %s /\\ C e. _V ) -> %s e. %s )" % (SRU, IVt, D2))], "%s e. %s" % (IVt, D2))
    yqD = c.st("syl", [zD, p.st("kushcl", [], "( Z e. %s -> %s e. %s )" % (D2, YQ, D2))], "%s e. %s" % (YQ, D2))
    SPX = "( ( C KSp %s ) e. KEx /\\ A. o e. %s ( C KAg o ) e. KEx )" % (Qq, Qq)
    agK = c.st("simprd", [c.st("syl3anc", [cK, sQ, spc, p.st("kspex", [], "( ( C e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (Qq, SPA("C", Qq), SPX))], SPX)], "A. o e. %s ( C KAg o ) e. KEx" % Qq)

    def piv(c2):
        ch = [c.H, c2.H]
        ol = c2.get("b e. %s" % Qq)
        oo = elnn_l(p, c2, "b", ol, Qq, up(p, sQ, "%s e. _om" % Qq, ch))
        AGo = "( C KAg b )"
        i1 = fvmpt_at(p, c2, "w", IVt, lambda w: "if ( ( C KAg %s ) e. KEx , %s , (/) )" % (w, WG("( C KAg %s )" % w)), "b", oo,
                      p.st("ifex", [p.st("fvex", [], "%s e. _V" % WG(AGo)), p.st("0ex", [], "(/) e. _V")], "if ( %s e. KEx , %s , (/) ) e. _V" % (AGo, WG(AGo))))
        ak = rsp_at(p, c2, "o", "b", Qq, lambda o: "( C KAg %s ) e. KEx" % o, up(p, agK, "A. o e. %s ( C KAg o ) e. KEx" % Qq, ch), ol)
        i2 = c2.st("iftrued", [ak], "if ( %s e. KEx , %s , (/) ) = %s" % (AGo, WG(AGo), WG(AGo)))
        y1 = fvmpt_at(p, c2, "v", YQ, lambda v: "( Z ` suc %s )" % v, "b", oo, p.st("fvex", [], "( Z ` suc b ) e. _V"))
        zo = rsp_at(p, c2, "o", "b", Qq, lambda o: "( Z ` suc %s ) = %s" % (o, WG("( C KAg %s )" % o)), up(p, zix, ZIX, ch), ol)
        return c2.st("eqtr4d", [c2.st("eqtrd", [i1, i2], "( %s ` b ) = %s" % (IVt, WG(AGo))), c2.st("eqtrd", [y1, zo], "( %s ` b ) = %s" % (YQ, WG(AGo)))], "( %s ` b ) = ( %s ` b )" % (IVt, YQ))
    pivt = ral_intro(p, c, "o", "b", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (IVt, o, YQ, o), piv)
    beq = kawext_at(p, c, Qq, sQ, YQ, yqD, AWX, awxV, IVt, ivD, pivt)
    # the application ( kiat at a set standing for M ), kawsnoc and kawcmp
    IFM = "if ( M e. _V , M , (/) )"
    KA0 = "%s = ( %s \" { %s } )" % (WG("<. 3o , <. %s , %s >. >." % (RSt, IFM)), WG(RSt), WG(IFM))
    ka0 = c.st("syl", [sru, p.st("kiat", [p.st("fvex", [], "%s e. _V" % RSt), p.st("elimel", [p.st("0ex", [], "(/) e. _V")], "%s e. _V" % IFM)], "( %s -> %s )" % (SRU, KA0))], KA0)
    mif = c.st("iftrued", [c.st("elexd", [mK], "M e. _V")], "%s = M" % IFM)
    ka1, KA1 = rw(p, c, ka0, KA0, mif, IFM, "M")
    assert KA1 == "%s = ( %s \" { %s } )" % (WG(APPt), WG(RSt), WG("M"))
    r1 = c.st("eqtrd", [rsv, c.st("fveq2d", [c.st("opeq1d", [c.st("eqtrd", [hrec, aeq], "%s = %s" % (WG(HD("R", "K")), AWX))], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (WG(HD("R", "K")), Qq, IVt, AWX, Qq, IVt))],
                                          "%s = %s" % (AW(WG(HD("R", "K")), Qq, IVt), AW(AWX, Qq, IVt)))], "%s = %s" % (WG(RSt), AW(AWX, Qq, IVt)))
    r2 = c.st("eqtrd", [r1, beq], "%s = %s" % (WG(RSt), AW(AWX, Qq, YQ)))
    la2 = c.st("eqtrd", [ka1, c.st("imaeq1d", [r2], "( %s \" { %s } ) = ( %s \" { %s } )" % (WG(RSt), WG("M"), AW(AWX, Qq, YQ), WG("M")))], "%s = ( %s \" { %s } )" % (WG(APPt), AW(AWX, Qq, YQ), WG("M")))
    KS = "%s = ( %s \" { ( Z ` (/) ) } )" % (AW(AWX, "suc %s" % Qq, "Z"), AW(AWX, Qq, YQ))
    ksn = c.st("syl3anc", [awxV, sQ, zD, p.st("kawsnoc", [], "( ( %s e. _V /\\ %s e. _om /\\ Z e. %s ) -> %s )" % (AWX, Qq, D2, KS))], KS)
    ksn2, KS2 = rw(p, c, ksn, KS, z0, "( Z ` (/) )", WG("M"))
    KC = "%s = %s" % (AW(AWX, "suc %s" % Qq, "Z"), AW(RV, "( %s +o suc %s )" % (SPM, Qq), "Z"))
    kcm = c.st("syl2anc", [c.st("3jca", [rvV, spm, sQ1], "( %s e. _V /\\ %s e. _om /\\ suc %s e. _om )" % (RV, SPM, Qq)), zD,
                           p.st("kawcmp", [], "( ( ( %s e. _V /\\ %s e. _om /\\ suc %s e. _om ) /\\ Z e. %s ) -> %s )" % (RV, SPM, Qq, D2, KC))], KC)
    kcm2, _ = rw(p, c, kcm, KC, A.eq("( %s +o suc %s )" % (SPM, Qq), NR), "( %s +o suc %s )" % (SPM, Qq), NR)
    l1 = c.st("eqtr4d", [la2, ksn2], "%s = %s" % (WG(APPt), AW(AWX, "suc %s" % Qq, "Z")))
    c.st("eqtrd", [l1, kcm2], KAPPSP_C)
    p.done()


if __name__ == "__main__":
    gen_kappsp()
    open("k77a.msrc", "w").write("\n".join(kh.L) + "\n")
