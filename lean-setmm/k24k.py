#!/usr/bin/env python3
"""Step 4b (k24, eleventh part): replacing the codomain after ` N `
binder types by the body after ` N ` binders gives the expression back
( krcself ).  Writes k24k.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import KPS, up
from k13c import ral_intro, rsp_at

BDe = lambda e, n: "( ( KBd ` %s ) ` %s )" % (e, n)
RCe = lambda e, n, x: "( ( KRc ` %s ) ` <. %s , %s >. )" % (e, n, x)


def gen_krcself():
    p = P("krcself", "Replacing the codomain after ` N ` binder types by the body after ` N ` binders gives the expression back.")
    PH = lambda m: "A. e e. KEx ( %s -> %s = e )" % (KPS("e", m), RCe("e", m, BDe("e", m)))
    cg = lambda v: p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v)))
    # base
    c0 = Ctx(p, ("e e. KEx", KPS("e", "(/)")))
    eK = c0.get("e e. KEx")
    b0 = c0.st("syl", [eK, p.st("kbd0", [], "( e e. KEx -> %s = e )" % BDe("e", "(/)"))], "%s = e" % BDe("e", "(/)"))
    bl = c0.st("eqeltrd", [b0, c0.st("sseldd", [c0.st("a1i", [p.st("kexss", [], "KEx C_ LW")], "KEx C_ LW"), eK], "e e. LW")], "%s e. LW" % BDe("e", "(/)"))
    r0 = c0.st("syl2anc", [bl, eK, p.st("krc0", [], "( ( %s e. LW /\\ e e. KEx ) -> %s = %s )" % (BDe("e", "(/)"), RCe("e", "(/)", BDe("e", "(/)")), BDe("e", "(/)")))],
               "%s = %s" % (RCe("e", "(/)", BDe("e", "(/)")), BDe("e", "(/)")))
    e0 = c0.st("eqtrd", [r0, b0], "%s = e" % RCe("e", "(/)", BDe("e", "(/)")))
    base = p.st("rgen", [p.st("ex", [e0], "( e e. KEx -> ( %s -> %s = e ) )" % (KPS("e", "(/)"), RCe("e", "(/)", BDe("e", "(/)"))))], PH("(/)"))
    # step
    cO = Ctx(p, ("n e. _om", PH("n")))
    nO, ih = cO.get("n e. _om"), cO.get(PH("n"))
    BODY = lambda e: "( %s -> %s = %s )" % (KPS(e, "suc n"), RCe(e, "suc n", BDe(e, "suc n")), e)

    def pa(c2):
        c3 = Ctx(p, (c2.t, KPS("a", "suc n")))
        ch3 = [cO.H, c2.H, c3.H]
        L = lambda lab, st: up(p, lab, st, ch3)
        aK = up(p, c2.get("a e. KEx"), "a e. KEx", [c2.H, c3.H])
        kp = c3.get(KPS("a", "suc n"))
        n3 = L(nO, "n e. _om")
        nOn = c3.st("syl", [n3, p.st("nnon", [], "( n e. _om -> n e. On )")], "n e. On")
        z0 = c3.st("mpbid", [c3.st("a1i", [p.st("0ss", [], "(/) C_ n")], "(/) C_ n"),
                             c3.st("syl2anc", [c3.st("a1i", [p.st("0elon", [], "(/) e. On")], "(/) e. On"), nOn, p.st("onsssuc", [], "( ( (/) e. On /\\ n e. On ) -> ( (/) C_ n <-> (/) e. suc n ) )")],
                                   "( (/) C_ n <-> (/) e. suc n )")], "(/) e. suc n")
        t0 = rsp_at(p, c3, "k", "(/)", "suc n", lambda k: "( 1st ` %s ) = 5o" % BDe("a", k), kp, z0)
        b0 = c3.st("syl", [aK, p.st("kbd0", [], "( a e. KEx -> %s = a )" % BDe("a", "(/)"))], "%s = a" % BDe("a", "(/)"))
        tg = c3.st("eqtr3d", [c3.st("fveq2d", [b0], "( 1st ` %s ) = ( 1st ` a )" % BDe("a", "(/)")), t0], "( 1st ` a ) = 5o")
        A1, B1 = "( 1st ` ( 2nd ` a ) )", "( 2nd ` ( 2nd ` a ) )"
        PI = "<. 5o , <. %s , %s >. >." % (A1, B1)
        fva = p.st("fvex", [], "%s e. _V" % A1)
        fvb = p.st("fvex", [], "%s e. _V" % B1)
        k5 = c3.st("mpd", [tg, c3.st("syl", [aK, p.st("kex5", [], "( a e. KEx -> ( ( 1st ` a ) = 5o -> ( a = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (PI, A1, B1))],
                                      "( ( 1st ` a ) = 5o -> ( a = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) )" % (PI, A1, B1))], "( a = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (PI, A1, B1))
        ae = c3.st("simpld", [k5], "a = %s" % PI)
        bK = c3.st("simprrd", [k5], "%s e. KEx" % B1)
        # KPS of the body
        def pw(c4):
            ch4 = ch3 + [c4.H]
            L4 = lambda lab, st: up(p, lab, st, [c3.H, c4.H])
            wn = c4.get("w e. n")
            on = c4.st("syl", [L4(n3, "n e. _om"), p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
            sw = c4.st("mpbid", [wn, c4.st("syl", [on, p.st("ordsucelsuc", [], "( Ord n -> ( w e. n <-> suc w e. suc n ) )")], "( w e. n <-> suc w e. suc n )")], "suc w e. suc n")
            tw = rsp_at(p, c4, "k", "suc w", "suc n", lambda k: "( 1st ` %s ) = 5o" % BDe("a", k), L4(kp, KPS("a", "suc n")), sw)
            wo = c4.st("syl2anc", [wn, L4(n3, "n e. _om"), p.st("elnn", [], "( ( w e. n /\\ n e. _om ) -> w e. _om )")], "w e. _om")
            bs = c4.st("syl", [wo, p.st("kbdsuc", [fva, fvb], "( w e. _om -> %s = %s )" % (BDe(PI, "suc w"), BDe(B1, "w")))], "%s = %s" % (BDe(PI, "suc w"), BDe(B1, "w")))
            ba = c4.st("syl", [L4(ae, "a = %s" % PI), p.st("!cong", [], "( a = %s -> %s = %s )" % (PI, BDe("a", "suc w"), BDe(PI, "suc w")))], "%s = %s" % (BDe("a", "suc w"), BDe(PI, "suc w")))
            be = c4.st("eqtrd", [ba, bs], "%s = %s" % (BDe("a", "suc w"), BDe(B1, "w")))
            return c4.st("eqtr3d", [c4.st("fveq2d", [be], "( 1st ` %s ) = ( 1st ` %s )" % (BDe("a", "suc w"), BDe(B1, "w"))), tw], "( 1st ` %s ) = 5o" % BDe(B1, "w"))
        kpb = ral_intro(p, c3, "k", "w", "n", lambda k: "( 1st ` %s ) = 5o" % BDe(B1, k), pw)
        ihb = rsp_at(p, c3, "e", B1, "KEx", lambda e: "( %s -> %s = %s )" % (KPS(e, "n"), RCe(e, "n", BDe(e, "n")), e), L(ih, PH("n")), bK)
        rcb = c3.st("mpd", [kpb, ihb], "%s = %s" % (RCe(B1, "n", BDe(B1, "n")), B1))
        bsn = c3.st("syl", [n3, p.st("kbdsuc", [fva, fvb], "( n e. _om -> %s = %s )" % (BDe(PI, "suc n"), BDe(B1, "n")))], "%s = %s" % (BDe(PI, "suc n"), BDe(B1, "n")))
        bdk = c3.st("syl3anc", [bK, n3, kpb, p.st("kbdex", [], "( ( %s e. KEx /\\ n e. _om /\\ %s ) -> %s e. KEx )" % (B1, KPS(B1, "n"), BDe(B1, "n")))], "%s e. KEx" % BDe(B1, "n"))
        bdl = c3.st("sseldd", [c3.st("a1i", [p.st("kexss", [], "KEx C_ LW")], "KEx C_ LW"), bdk], "%s e. LW" % BDe(B1, "n"))
        rc1 = c3.st("syl", [ae, p.st("!cong", [], "( a = %s -> %s = %s )" % (PI, RCe("a", "suc n", BDe("a", "suc n")), RCe(PI, "suc n", BDe(PI, "suc n"))))],
                    "%s = %s" % (RCe("a", "suc n", BDe("a", "suc n")), RCe(PI, "suc n", BDe(PI, "suc n"))))
        rc1b = c3.st("syl", [bsn, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BDe(PI, "suc n"), BDe(B1, "n"), RCe(PI, "suc n", BDe(PI, "suc n")), RCe(PI, "suc n", BDe(B1, "n"))))],
                     "%s = %s" % (RCe(PI, "suc n", BDe(PI, "suc n")), RCe(PI, "suc n", BDe(B1, "n"))))
        rc2 = c3.st("syl2anc", [n3, bdl, p.st("krcsuc", [fva, fvb], "( ( n e. _om /\\ %s e. LW ) -> %s = <. 5o , <. %s , %s >. >. )" % (BDe(B1, "n"), RCe(PI, "suc n", BDe(B1, "n")), A1, RCe(B1, "n", BDe(B1, "n"))))],
                    "%s = <. 5o , <. %s , %s >. >." % (RCe(PI, "suc n", BDe(B1, "n")), A1, RCe(B1, "n", BDe(B1, "n"))))
        rc3 = c3.st("syl", [rcb, p.st("!cong", [], "( %s = %s -> <. 5o , <. %s , %s >. >. = %s )" % (RCe(B1, "n", BDe(B1, "n")), B1, A1, RCe(B1, "n", BDe(B1, "n")), PI))],
                    "<. 5o , <. %s , %s >. >. = %s" % (A1, RCe(B1, "n", BDe(B1, "n")), PI))
        ch = c3.st("eqtrd", [c3.st("eqtrd", [c3.st("eqtrd", [rc1, rc1b], "%s = %s" % (RCe("a", "suc n", BDe("a", "suc n")), RCe(PI, "suc n", BDe(B1, "n")))), rc2],
                                             "%s = <. 5o , <. %s , %s >. >." % (RCe("a", "suc n", BDe("a", "suc n")), A1, RCe(B1, "n", BDe(B1, "n")))), rc3],
                   "%s = %s" % (RCe("a", "suc n", BDe("a", "suc n")), PI))
        fin = c3.st("eqtr4d", [ch, ae], "%s = a" % RCe("a", "suc n", BDe("a", "suc n")))
        return p.st("ex", [fin], "( %s -> %s )" % (c2.H, BODY("a")))
    al = ral_intro(p, cO, "e", "a", "KEx", BODY, pa)
    step = p.st("ex", [al], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    ind = p.st("finds", [cg("(/)"), cg("n"), cg("suc n"), cg("N"), base, step], "( N e. _om -> %s )" % PH("N"))
    cF = Ctx(p, ("E e. KEx", "N e. _om", KPS("E", "N")))
    pn = cF.st("syl", [cF.get("N e. _om"), ind], PH("N"))
    pe = rsp_at(p, cF, "e", "E", "KEx", lambda e: "( %s -> %s = %s )" % (KPS(e, "N"), RCe(e, "N", BDe(e, "N")), e), pn, cF.get("E e. KEx"))
    cF.st("mpd", [cF.get(KPS("E", "N")), pe], "%s = E" % RCe("E", "N", BDe("E", "N")))
    p.done()


if __name__ == "__main__":
    gen_krcself()
    open("k24k.msrc", "w").write("\n".join(kh.L) + "\n")
