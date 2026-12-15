#!/usr/bin/env python3
"""Step 4b (k28, fifth part): ` kfvs ` (the valuation of the minor
premise's field binders, generically: for a valuation ` W ` reached
through the first ` N ` binders of ` E ` from the shifted base, the unique
valuation reached through the lifted binders of ` E ` from ` R ` whose
reindexing is ` W ` ; used with ` E ` the constructor's field binders and
` W ` the fields' valuation of ` kzlxt ` ).  Writes k28e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, KPS, up
from k13c import ral_intro, rsp_at
import kasm
from k16a import LIFT, DM, BD
from k24a import KXT

LJg = LIFT("E", "L", "(/)")
XL = KXT(LJg, "N", "S", "R", "U")
# binder v0 : the iota is substituted for the valuation W of the generic lemmas, whose $d keep v apart from W
MAPp = lambda q: "( v0 e. _om |-> ( %s ` if ( v0 e. N , v0 , ( L +o v0 ) ) ) )" % q
ZLf = "W"
FVSg = "( iota_ p e. %s %s = %s )" % (XL, MAPp("p"), ZLf)
RSH = "( w e. _om |-> ( R ` ( L +o w ) ) )"
KFVS_H = (("S e. %s" % D1, "R e. %s" % D2, "U e. %s" % D3), ("E e. KEx", "N e. _om", KPS("E", "N")), ("L e. _om", "W e. %s" % KXT("E", "N", "S", RSH, "U")))
# the conclusion reads the reindexing with binder l : with v0 , substituting the iota (which binds v0 ) fails the $d
MAPl = lambda q: "( l e. _om |-> ( %s ` if ( l e. N , l , ( L +o l ) ) ) )" % q
KFVS_C = "( %s e. %s /\\ %s = %s )" % (FVSg, XL, MAPl(FVSg), ZLf)


def gen_kfvs():
    p = P("kfvs", "A valuation reached through the first ` N ` binders of ` E ` from the shifted base is the reindexing of a unique valuation reached through the binders of ` E ` lifted over ` L ` from ` R ` : the valuation of a minor premise's field binders.")
    c = Ctx(p, KFVS_H)
    g = c.get
    sS, rD, sU = g("S e. %s" % D1), g("R e. %s" % D2), g("U e. %s" % D3)
    bK, fO, kpb = g("E e. KEx"), g("N e. _om"), g(KPS("E", "N"))
    sjO = g("L e. _om")
    XS = KXT("E", "N", "S", RSH, "U")
    zXs = g("W e. %s" % XS)
    BJ, fJ = "E", "N"
    # existence (kxtliftb)
    HL = "( ( ( ( S e. %s /\\ R e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ L e. _om ) /\\ ( %s e. _om /\\ %s ) ) /\\ %s e. %s )" % (D1, D2, D3, BJ, fJ, KPS(BJ, fJ), ZLf, XS)
    H1 = "( ( S e. %s /\\ R e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ L e. _om )" % (D1, D2, D3, BJ)
    H2 = "( %s e. _om /\\ %s )" % (fJ, KPS(BJ, fJ))
    h1 = c.st("3jca", [c.st("3jca", [sS, rD, sU], "( S e. %s /\\ R e. %s /\\ U e. %s )" % (D1, D2, D3)), bK, sjO], H1)
    hl = c.st("jca", [c.st("jca", [h1, c.st("jca", [fO, kpb], H2)], "( %s /\\ %s )" % (H1, H2)), zXs], HL)
    EXQ = "E. q e. %s %s = %s" % (XL, MAPp("q"), ZLf)
    ex = c.st("syl", [hl, p.st("kxtliftb", [], "( %s -> %s )" % (HL, EXQ))], EXQ)
    EXP = "E. p e. %s %s = %s" % (XL, MAPp("p"), ZLf)
    exp = c.st("sylib", [ex, p.st("cbvrexvw", [p.st("!cong", [], "( q = p -> ( %s = %s <-> %s = %s ) )" % (MAPp("q"), ZLf, MAPp("p"), ZLf))], "( %s <-> %s )" % (EXQ, EXP))], EXP)
    # uniqueness (kxteq: two such valuations agree below the number of fields)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LJg, KPS(LJg, fJ), fJ, DM(LJg, "k"), LIFT(DM(BJ, "k"), "L", "( (/) +o k )"), BD(LJg, fJ), LIFT(BD(BJ, fJ), "L", "( (/) +o %s )" % fJ))
    kl = c.st("syl2anc", [c.st("3jca", [bK, fO, kpb], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BJ, fJ, KPS(BJ, fJ))), c.st("jca", [sjO, z0], "( L e. _om /\\ (/) e. _om )"),
                          p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( L e. _om /\\ (/) e. _om ) ) -> %s )" % (BJ, fJ, KPS(BJ, fJ), KL))], KL)
    lK, kpl = c.st("simp1d", [kl], "%s e. KEx" % LJg), c.st("simp2d", [kl], KPS(LJg, fJ))
    PH = lambda q: "%s = %s" % (MAPp(q), ZLf)

    def inner(c1):
        def inner2(c2):
            ch = [c.H, c1.H, c2.H]
            L2 = lambda lab, st: up(p, lab, st, ch)
            c3 = Ctx(p, (c2.t, "( %s /\\ %s )" % (PH("p"), PH("r"))))
            ch3 = ch + [c3.H]
            L3 = lambda lab, st: up(p, lab, st, ch3)
            pr = c3.get("( %s /\\ %s )" % (PH("p"), PH("r")))
            mpr = c3.st("eqtr4d", [c3.st("simpld", [pr], PH("p")), c3.st("simprd", [pr], PH("r"))], "%s = %s" % (MAPp("p"), MAPp("r")))
            pX = up(p, c1.get("p e. %s" % XL), "p e. %s" % XL, [c1.H, c2.H, c3.H])
            rX = up(p, c2.get("r e. %s" % XL), "r e. %s" % XL, [c2.H, c3.H])

            def agree(c4):
                ch4 = ch3 + [c4.H]
                aF = c4.get("a e. %s" % fJ)
                aO = c4.st("syl2anc", [aF, up(p, fO, "%s e. _om" % fJ, ch4), p.st("elnn", [], "( ( a e. %s /\\ %s e. _om ) -> a e. _om )" % (fJ, fJ))], "a e. _om")
                IFa = "if ( a e. %s , a , ( L +o a ) )" % fJ
                ifa = c4.st("iftrued", [aF], "%s = a" % IFa)

                def at(q):
                    fv = c4.st("syl", [aO, p.st("fvmpt", [p.st("!cong", [], "( v0 = a -> ( %s ` if ( v0 e. %s , v0 , ( L +o v0 ) ) ) = ( %s ` %s ) )" % (q, fJ, q, IFa)),
                                                        p.st("eqid", [], "%s = %s" % (MAPp(q), MAPp(q))), p.st("fvex", [], "( %s ` %s ) e. _V" % (q, IFa))],
                                                 "( a e. _om -> ( %s ` a ) = ( %s ` %s ) )" % (MAPp(q), q, IFa))], "( %s ` a ) = ( %s ` %s )" % (MAPp(q), q, IFa))
                    return c4.st("eqtrd", [fv, c4.st("fveq2d", [ifa], "( %s ` %s ) = ( %s ` a )" % (q, IFa, q))], "( %s ` a ) = ( %s ` a )" % (MAPp(q), q))
                m4 = c4.st("fveq1d", [up(p, mpr, "%s = %s" % (MAPp("p"), MAPp("r")), [c3.H, c4.H])], "( %s ` a ) = ( %s ` a )" % (MAPp("p"), MAPp("r")))
                return c4.st("eqtr3d", [at("p"), c4.st("eqtrd", [m4, at("r")], "( %s ` a ) = ( r ` a )" % MAPp("p"))], "( p ` a ) = ( r ` a )")
            ag = ral_intro(p, c3, "a", "a", fJ, lambda a: "( p ` %s ) = ( r ` %s )" % (a, a), agree)
            HE = "( ( ( S e. %s /\\ R e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s ) ) /\\ ( p e. %s /\\ r e. %s /\\ A. a e. %s ( p ` a ) = ( r ` a ) ) )" % (
                D1, D2, D3, LJg, LJg, fJ, KPS(LJg, fJ), KPS(LJg, fJ), XL, XL, fJ)
            he = c3.st("jca", [c3.st("3jca", [c3.st("3jca", [L3(sS, "S e. %s" % D1), L3(rD, "R e. %s" % D2), L3(sU, "U e. %s" % D3)], "( S e. %s /\\ R e. %s /\\ U e. %s )" % (D1, D2, D3)),
                                              c3.st("3jca", [L3(lK, "%s e. KEx" % LJg), L3(lK, "%s e. KEx" % LJg), L3(fO, "%s e. _om" % fJ)], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (LJg, LJg, fJ)),
                                              c3.st("jca", [L3(kpl, KPS(LJg, fJ)), L3(kpl, KPS(LJg, fJ))], "( %s /\\ %s )" % (KPS(LJg, fJ), KPS(LJg, fJ)))],
                                      "( ( S e. %s /\\ R e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s ) )" % (D1, D2, D3, LJg, LJg, fJ, KPS(LJg, fJ), KPS(LJg, fJ))),
                               c3.st("3jca", [pX, rX, ag], "( p e. %s /\\ r e. %s /\\ A. a e. %s ( p ` a ) = ( r ` a ) )" % (XL, XL, fJ))], HE)
            eq = c3.st("syl", [he, p.st("kxteq", [], "( %s -> p = r )" % HE)], "p = r")
            return p.st("ex", [eq], "( %s -> ( ( %s /\\ %s ) -> p = r ) )" % (c2.H, PH("p"), PH("r")))
        return ral_intro(p, c1, "r", "r", XL, lambda r: "( ( %s /\\ %s ) -> p = %s )" % (PH("p"), PH(r), r), inner2)
    un = ral_intro(p, c, "p", "p", XL, lambda q: "A. r e. %s ( ( %s /\\ %s ) -> %s = r )" % (XL, PH(q), PH("r"), q), inner)
    MO = "E* p e. %s %s" % (XL, PH("p"))
    mo = c.st("sylibr", [un, p.st("rmo4", [p.st("!cong", [], "( p = r -> ( %s <-> %s ) )" % (PH("p"), PH("r")))], "( %s <-> A. p e. %s A. r e. %s ( ( %s /\\ %s ) -> p = r ) )" % (MO, XL, XL, PH("p"), PH("r")))], MO)
    EU = "E! p e. %s %s" % (XL, PH("p"))
    eu = c.st("sylibr", [c.st("jca", [exp, mo], "( %s /\\ %s )" % (EXP, MO)), p.st("reu5", [], "( %s <-> ( %s /\\ %s ) )" % (EU, EXP, MO))], EU)
    # the iota is a witness of the existence (riota2 at a witness t ; elrab would need p not in the iota)
    def wit(c5):
        tX, pt = c5.get("t e. %s" % XL), c5.get(PH("t"))
        r2 = p.st("riota2", [p.st("!cong", [], "( p = t -> ( %s <-> %s ) )" % (PH("p"), PH("t")))], "( ( t e. %s /\\ %s ) -> ( %s <-> %s = t ) )" % (XL, EU, PH("t"), FVSg))
        ft = c5.st("mpbid", [pt, c5.st("syl2anc", [tX, up(p, eu, EU, [c.H, "( %s /\\ t e. %s )" % (c.H, XL), c5.H]), r2], "( %s <-> %s = t )" % (PH("t"), FVSg))], "%s = t" % FVSg)
        cb = p.st("cbvmptv", [p.st("!cong", [], "( v0 = l -> ( t ` if ( v0 e. %s , v0 , ( L +o v0 ) ) ) = ( t ` if ( l e. %s , l , ( L +o l ) ) ) )" % (fJ, fJ))], "%s = %s" % (MAPp("t"), MAPl("t")))
        ptl = c5.st("eqtr3id", [cb, pt], "%s = %s" % (MAPl("t"), ZLf))
        CT = "( t e. %s /\\ %s = %s )" % (XL, MAPl("t"), ZLf)
        ct = c5.st("jca", [tX, ptl], CT)
        return c5.st("mpbird", [ct, c5.st("syl", [ft, p.st("!cong", [], "( %s = t -> ( %s <-> %s ) )" % (FVSg, KFVS_C, CT))], "( %s <-> %s )" % (KFVS_C, CT))], KFVS_C)
    c5 = Ctx(p, ((c.t, "t e. %s" % XL), PH("t")))
    w5 = wit(c5)
    rl = p.st("rexlimdva", [p.st("ex", [w5], "( ( %s /\\ t e. %s ) -> ( %s -> %s ) )" % (c.H, XL, PH("t"), KFVS_C))], "( %s -> ( E. t e. %s %s -> %s ) )" % (c.H, XL, PH("t"), KFVS_C))
    ext = c.st("sylib", [exp, p.st("cbvrexvw", [p.st("!cong", [], "( p = t -> ( %s <-> %s ) )" % (PH("p"), PH("t")))], "( %s <-> E. t e. %s %s )" % (EXP, XL, PH("t")))], "E. t e. %s %s" % (XL, PH("t")))
    c.st("mpd", [ext, rl], KFVS_C)
    p.done()


if __name__ == "__main__":
    gen_kfvs()
    open("k28e.msrc", "w").write("\n".join(kh.L) + "\n")
