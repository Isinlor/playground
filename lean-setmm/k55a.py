#!/usr/bin/env python3
"""Step 4e (k55, first part): ktyagree: the type of a head after
instantiating ` K ` binders depends only on the first ` K ` arguments.
Writes k55a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import up
from k13c import rsp_at
del kh.L[:]

AGR = "A. k e. K ( ( 2nd ` X ) ` k ) = ( ( 2nd ` Y ) ` k )"
H_t = (("X e. _V", "Y e. _V"), ("K e. _om", "( 1st ` X ) = ( 1st ` Y )", AGR))
H = tstr(H_t)
EQ = lambda m: "( X KTy %s ) = ( Y KTy %s )" % (m, m)
PH = lambda m: "( %s -> ( %s C_ K -> %s ) )" % (H, m, EQ(m))
ST = lambda Z, K: "( ( KInst ` ( 2nd ` ( 2nd ` ( %s KTy %s ) ) ) ) ` <. ( ( 2nd ` %s ) ` %s ) , (/) >. )" % (Z, K, Z, K)


def gen_ktyagree():
    p = P("ktyagree", "The type of a head after instantiating ` K ` binders depends only on the first ` K ` arguments.")
    # base: both are the head's type
    c = Ctx(p, H_t)
    k0 = lambda Z: c.st("syl", [c.get("%s e. _V" % Z), p.st("kty0", [], "( %s e. _V -> ( %s KTy (/) ) = ( 1st ` %s ) )" % (Z, Z, Z))], "( %s KTy (/) ) = ( 1st ` %s )" % (Z, Z))
    b = c.st("3eqtr4d", [c.get("( 1st ` X ) = ( 1st ` Y )"), k0("X"), k0("Y")], EQ("(/)"))
    base = p.st("a1d", [b], PH("(/)"))
    # step
    c1 = Ctx(p, ("n e. _om", PH("n")))
    c2 = Ctx(p, (c1.t, H_t))
    c3 = Ctx(p, (c2.t, "suc n C_ K"))
    ch3 = [c1.H, c2.H, c3.H]
    sn = up(p, c1.get("n e. _om"), "n e. _om", ch3)
    ss = c3.get("suc n C_ K")
    nK = c3.st("syl", [ss, p.st("ax-mp", [p.st("vex", [], "n e. _V"), p.st("sucssel", [], "( n e. _V -> ( suc n C_ K -> n e. K ) )")], "( suc n C_ K -> n e. K )")], "n e. K")
    nsK = c3.st("sstrd", [c3.st("a1i", [p.st("sssucid", [], "n C_ suc n")], "n C_ suc n"), ss], "n C_ K")
    ih = c3.st("mpd", [nsK, c3.st("mpd", [up(p, c2.get(H), H, [c2.H, c3.H]), up(p, c1.get(PH("n")), PH("n"), ch3)], "( n C_ K -> %s )" % EQ("n"))], EQ("n"))
    ag = rsp_at(p, c3, "k", "n", "K", lambda k: "( ( 2nd ` X ) ` %s ) = ( ( 2nd ` Y ) ` %s )" % (k, k), up(p, c2.get(AGR), AGR, [c2.H, c3.H]), nK)
    ks = lambda Z: c3.st("syl2anc", [up(p, c2.get("%s e. _V" % Z), "%s e. _V" % Z, [c2.H, c3.H]), sn,
                                     p.st("ktysuc", [], "( ( %s e. _V /\\ n e. _om ) -> ( %s KTy suc n ) = %s )" % (Z, Z, ST(Z, "n")))],
                         "( %s KTy suc n ) = %s" % (Z, ST(Z, "n")))
    MID = "( ( KInst ` ( 2nd ` ( 2nd ` ( Y KTy n ) ) ) ) ` <. ( ( 2nd ` X ) ` n ) , (/) >. )"
    ma = c3.st("syl", [ih, p.st("!cong", [], "( %s -> %s = %s )" % (EQ("n"), ST("X", "n"), MID))], "%s = %s" % (ST("X", "n"), MID))
    mb = c3.st("syl", [ag, p.st("!cong", [], "( ( ( 2nd ` X ) ` n ) = ( ( 2nd ` Y ) ` n ) -> %s = %s )" % (MID, ST("Y", "n")))], "%s = %s" % (MID, ST("Y", "n")))
    m2 = c3.st("eqtrd", [ma, mb], "%s = %s" % (ST("X", "n"), ST("Y", "n")))
    st = c3.st("3eqtr4d", [m2, ks("X"), ks("Y")], EQ("suc n"))
    s1 = p.st("ex", [st], "( %s -> ( suc n C_ K -> %s ) )" % (c2.H, EQ("suc n")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s3 = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "K")]
    fin = p.st("finds", f + [base, s3], "( K e. _om -> %s )" % PH("K"))
    cf = Ctx(p, H_t)
    sK = cf.get("K e. _om")
    r = cf.st("mpd", [cf.get(H), cf.st("syl", [sK, fin], PH("K"))], "( K C_ K -> %s )" % EQ("K"))
    cf.st("mpd", [cf.st("a1i", [p.st("ssid", [], "K C_ K")], "K C_ K"), r], EQ("K"))
    p.done()


if __name__ == "__main__":
    gen_ktyagree()
    open("k55a.msrc", "w").write("\n".join(kh.L) + "\n")
