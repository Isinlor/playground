#!/usr/bin/env python3
"""Step 4b (k28, sixth part): the fields' valuation ` ZLn ` of k28d one
field at a time ( ` kzlsuc ` ) and shifted ( ` kzlsh ` : after ` M + N `
fields, read from position ` N ` on, it is the valuation after ` M `
fields).  Writes k28f.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import up
from k13c import ral_intro, rsp_at
from k28d import ZLn, MPF, SEQ, FLDgb

FLD = lambda n: FLDgb(n, ZLn(n), "q'")


def fld_ex(p, n):
    """|- FLD ( n ) e. _V : if ( n e. RPJ , if ( PR , (/) , KCu ... ) , ( VQX ` ... ) )"""
    from ksmoke import ifparts
    A0, B0 = ifparts(FLD(n))[1:]
    a1, b1 = ifparts(A0)[1:]
    ia = p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("fvex", [], "%s e. _V" % b1)], "%s e. _V" % A0)
    return p.st("ifex", [ia, p.st("fvex", [], "%s e. _V" % B0)], "%s e. _V" % FLD(n))


def gen_kzlsuc():
    p = P("kzlsuc", "The fields' valuation after ` N + 1 ` fields is the one after ` N ` fields extended by field ` N ` .")
    GKw = "( w KCons %s )" % FLDgb("N", "w", "q'")
    GKq = "( %s KCons %s )" % (ZLn("N"), FLD("N"))
    Tw = lambda x, gk: "( N e. _om -> ( N %s %s ) = %s )" % (MPF, x, gk)
    sq = p.st("seqomsuc", [p.st("eqid", [], "%s = %s" % (SEQ, SEQ))], "( N e. _om -> %s = ( N %s %s ) )" % (ZLn("suc N"), MPF, ZLn("N")))
    ow = p.st("ovmpog", [p.st("!cong", [], "( e = N -> ( c KCons %s ) = ( c KCons %s ) )" % (FLDgb("e", "c", "q'"), FLDgb("N", "c", "q'"))),
                         p.st("!cong", [], "( c = w -> ( c KCons %s ) = %s )" % (FLDgb("N", "c", "q'"), GKw)), p.st("eqid", [], "%s = %s" % (MPF, MPF))],
              "( ( N e. _om /\\ w e. _V /\\ %s e. _V ) -> ( N %s w ) = %s )" % (GKw, MPF, GKw))
    tw = p.st("mp3an23", [p.st("vex", [], "w e. _V"), p.st("ovex", [], "%s e. _V" % GKw), ow], Tw("w", GKw))
    tz = p.st("vtoclg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (ZLn("N"), Tw("w", GKw), Tw(ZLn("N"), GKq))), tw], "( %s e. _V -> %s )" % (ZLn("N"), Tw(ZLn("N"), GKq)))
    tz2 = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % ZLn("N")), tz], Tw(ZLn("N"), GKq))
    c = Ctx(p, "N e. _om")
    nO = c.get("N e. _om")
    c.st("eqtrd", [c.st("syl", [nO, sq], "%s = ( N %s %s )" % (ZLn("suc N"), MPF, ZLn("N"))), c.st("syl", [nO, tz2], "( N %s %s ) = %s" % (MPF, ZLn("N"), GKq))],
         "%s = %s" % (ZLn("suc N"), GKq))
    p.done()


def gen_kzlsh():
    p = P("kzlsh", "The fields' valuation after ` M + N ` fields, read from position ` N ` on, is the valuation after ` M ` fields.")
    BODY = lambda n: "A. w e. _om ( %s ` ( w +o %s ) ) = ( %s ` w )" % (ZLn("( M +o %s )" % n), n, ZLn("M"))
    PH = lambda n: "( M e. _om -> %s )" % BODY(n)
    f = [p.st("!cong", [], "( n = %s -> ( %s <-> %s ) )" % (v, PH("n"), PH(v))) for v in ("(/)", "m", "suc m", "N")]
    # base
    c0 = Ctx(p, "M e. _om")
    m0 = c0.get("M e. _om")
    e0 = c0.st("syl", [m0, p.st("nna0", [], "( M e. _om -> ( M +o (/) ) = M )")], "( M +o (/) ) = M")
    z0 = c0.st("fveq2d", [e0], "%s = %s" % (ZLn("( M +o (/) )"), ZLn("M")))

    def b0(c1):
        w0 = c1.st("syl", [c1.get("w e. _om"), p.st("nna0", [], "( w e. _om -> ( w +o (/) ) = w )")], "( w +o (/) ) = w")
        return c1.st("fveq12d", [up(p, z0, "%s = %s" % (ZLn("( M +o (/) )"), ZLn("M")), [c0.H, c1.H]), w0], "( %s ` ( w +o (/) ) ) = ( %s ` w )" % (ZLn("( M +o (/) )"), ZLn("M")))
    base = ral_intro(p, c0, "w", "w", "_om", lambda w: "( %s ` ( %s +o (/) ) ) = ( %s ` %s )" % (ZLn("( M +o (/) )"), w, ZLn("M"), w), b0)
    # step
    c = Ctx(p, (("m e. _om", PH("m")), "M e. _om"))
    mO, ih, MO = c.get("m e. _om"), c.get(PH("m")), c.get("M e. _om")
    ihm = c.st("mpd", [MO, ih], BODY("m"))
    K = "( M +o m )"
    kO = c.st("syl2anc", [MO, mO, p.st("nnacl", [], "( ( M e. _om /\\ m e. _om ) -> %s e. _om )" % K)], "%s e. _om" % K)
    ks = c.st("syl2anc", [MO, mO, p.st("nnasuc", [], "( ( M e. _om /\\ m e. _om ) -> ( M +o suc m ) = suc %s )" % K)], "( M +o suc m ) = suc %s" % K)
    zs = c.st("fveq2d", [ks], "%s = %s" % (ZLn("( M +o suc m )"), ZLn("suc %s" % K)))
    zk = c.st("syl", [kO, p.st("kzlsuc", [], "( %s e. _om -> %s = ( %s KCons %s ) )" % (K, ZLn("suc %s" % K), ZLn(K), FLD(K)))], "%s = ( %s KCons %s )" % (ZLn("suc %s" % K), ZLn(K), FLD(K)))
    ZC = "( %s KCons %s )" % (ZLn(K), FLD(K))
    zz = c.st("eqtrd", [zs, zk], "%s = %s" % (ZLn("( M +o suc m )"), ZC))

    def st(c1):
        ch = [c.H, c1.H]
        L1 = lambda lab, s: up(p, lab, s, ch)
        wO = c1.get("y e. _om")
        W = "( y +o m )"
        ws = c1.st("syl2anc", [wO, L1(mO, "m e. _om"), p.st("nnasuc", [], "( ( y e. _om /\\ m e. _om ) -> ( y +o suc m ) = suc %s )" % W)], "( y +o suc m ) = suc %s" % W)
        wmO = c1.st("syl2anc", [wO, L1(mO, "m e. _om"), p.st("nnacl", [], "( ( y e. _om /\\ m e. _om ) -> %s e. _om )" % W)], "%s e. _om" % W)
        a = c1.st("fveq12d", [L1(zz, "%s = %s" % (ZLn("( M +o suc m )"), ZC)), ws], "( %s ` ( y +o suc m ) ) = ( %s ` suc %s )" % (ZLn("( M +o suc m )"), ZC, W))
        b = c1.st("syl3anc", [c1.st("a1i", [p.st("fvex", [], "%s e. _V" % ZLn(K))], "%s e. _V" % ZLn(K)), c1.st("a1i", [fld_ex(p, K)], "%s e. _V" % FLD(K)), wmO,
                                p.st("kconsvs", [], "( ( %s e. _V /\\ %s e. _V /\\ %s e. _om ) -> ( %s ` suc %s ) = ( %s ` %s ) )" % (ZLn(K), FLD(K), W, ZC, W, ZLn(K), W))],
                     "( %s ` suc %s ) = ( %s ` %s )" % (ZC, W, ZLn(K), W))
        ihw = rsp_at(p, c1, "w", "y", "_om", lambda w: "( %s ` ( %s +o m ) ) = ( %s ` %s )" % (ZLn(K), w, ZLn("M"), w), L1(ihm, BODY("m")), wO)
        return c1.st("eqtrd", [c1.st("eqtrd", [a, b], "( %s ` ( y +o suc m ) ) = ( %s ` %s )" % (ZLn("( M +o suc m )"), ZLn(K), W)), ihw],
                     "( %s ` ( y +o suc m ) ) = ( %s ` y )" % (ZLn("( M +o suc m )"), ZLn("M")))
    al = ral_intro(p, c, "w", "y", "_om", lambda w: "( %s ` ( %s +o suc m ) ) = ( %s ` %s )" % (ZLn("( M +o suc m )"), w, ZLn("M"), w), st)
    s1 = p.st("ex", [al], "( ( m e. _om /\\ %s ) -> %s )" % (PH("m"), PH("suc m")))
    stp = p.st("ex", [s1], "( m e. _om -> ( %s -> %s ) )" % (PH("m"), PH("suc m")))
    fin = p.st("finds", f + [base, stp], "( N e. _om -> %s )" % PH("N"))
    cf = Ctx(p, ("M e. _om", "N e. _om"))
    cf.st("mpd", [cf.get("M e. _om"), cf.st("syl", [cf.get("N e. _om"), fin], PH("N"))], BODY("N"))
    p.done()


if __name__ == "__main__":
    gen_kzlsuc()
    gen_kzlsh()
    open("k28f.msrc", "w").write("\n".join(kh.L) + "\n")
