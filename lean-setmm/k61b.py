#!/usr/bin/env python3
"""Step 4d (k61, second part): first facts on the restoration ` KRst `.
kex2: an expression whose tag is that of a constant is one, with its name a
natural.  krstid: the restoration leaves an expression alone when none of
its constants is named in ` dom M ` (the head of an application spine is
one of them, ` knmsp ` ).  Writes k61b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import cases, tag_of, TAGN, vexl, OMM, up
del kh.L[:]

DQ = "~P ( _om X. LW )"
YM = "( _om \\ dom M )"
KQ = "<. N , M >."


def tag_ne(p, t, u):
    """|- t =/= u for distinct tags"""
    a, b = TAGN[t], TAGN[u]
    if a > b:
        return p.st("kutag%d%d" % (a, b), [], "%s =/= %s" % (t, u))
    return p.st("necomi", [p.st("kutag%d%d" % (b, a), [], "%s =/= %s" % (u, t))], "%s =/= %s" % (t, u))


def texl(p, t):
    if t in ("(/)", "1o", "2o"):
        return p.st({"(/)": "0ex", "1o": "1oex", "2o": "2oex"}[t], [], "%s e. _V" % t)
    return p.st("elexi", [p.st("%sonn" % t[0], [], "%s e. _om" % t)], "%s e. _V" % t)


def gen_kex2():
    INV = lambda w: "( %s = <. 2o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >. /\\ ( 1st ` ( 2nd ` %s ) ) e. _om )" % (w, w, w, w)
    PH = lambda w: "( ( 1st ` %s ) = 2o -> %s )" % (w, INV(w))

    def case(p, c, w, hs):
        t = tag_of(w)
        inner = " ".join(w.split()[3:-1])
        cex = hs[0] if len(hs) == 1 else p.st("opex", [], "%s e. _V" % inner)
        o1 = p.st("op1st", [texl(p, t), cex], "( 1st ` %s ) = %s" % (w, t))
        if t != "2o":
            q = p.st("eqeq1i", [o1], "( ( 1st ` %s ) = 2o <-> %s = 2o )" % (w, t))
            n2 = p.st("mtbir", [p.st("neii", [tag_ne(p, t, "2o")], "-. %s = 2o" % t), q], "-. ( 1st ` %s ) = 2o" % w)
            return c.st("a1i", [p.st("pm2.21i", [n2], PH(w))], PH(w))
        o2 = p.st("op2nd", [texl(p, t), cex], "( 2nd ` %s ) = <. c , u >." % w)
        f3 = p.st("eqtri", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. c , u >. )" % w), p.st("op1st", [vexl(p, "c"), vexl(p, "u")], "( 1st ` <. c , u >. ) = c")],
                  "( 1st ` ( 2nd ` %s ) ) = c" % w)
        g3 = p.st("eqtri", [p.st("fveq2i", [o2], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` <. c , u >. )" % w), p.st("op2nd", [vexl(p, "c"), vexl(p, "u")], "( 2nd ` <. c , u >. ) = u")],
                  "( 2nd ` ( 2nd ` %s ) ) = u" % w)
        h1 = p.st("opeq12i", [f3, g3], "<. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. = <. c , u >." % (w, w))
        h2 = p.st("opeq2i", [h1], "<. 2o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >. = %s" % (w, w, w))
        h3 = p.st("eqcomi", [h2], "%s = <. 2o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >." % (w, w, w))
        ka_ = c.st("a1i", [h3], "%s = <. 2o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >." % (w, w, w))
        y1 = c.st("sylibr", [c.get("c e. _om"), p.st("eleq1i", [f3], "( ( 1st ` ( 2nd ` %s ) ) e. _om <-> c e. _om )" % w)], "( 1st ` ( 2nd ` %s ) ) e. _om" % w)
        z = c.st("jca", [ka_, y1], INV(w))
        return c.st("a1d", [z], PH(w))
    p, r = cases("kex2", "An expression whose tag is that of a constant is one, with its name a natural.", "T.", PH, case)
    p.st("mpan", [p.st("tru", [], "T."), r], "( A e. KEx -> %s )" % PH("A"))
    p.done()


def ym_pw(p):
    """the names outside the map's domain form a set of naturals (closed)"""
    ss = p.st("difss", [], "%s C_ _om" % YM)
    ex = p.st("ssexi", [p.st("omex", [], "_om e. _V"), ss], "%s e. _V" % YM)
    return p.st("mpbir", [ss, p.st("elpw", [ex], "( %s e. ~P _om <-> %s C_ _om )" % (YM, YM))], "%s e. ~P _om" % YM)


def if1(p, cc, lab, PHs):
    """( cc.H -> PHs ) from ( cc.H -> if ( PHs , 1o , (/) ) = 1o )"""
    IFs = "if ( %s , 1o , (/) )" % PHs
    cn = Ctx(p, (cc.t, "-. %s" % PHs))
    i0 = cn.st("iffalsed", [cn.get("-. %s" % PHs)], "%s = (/)" % IFs)
    e = cn.st("eqtr3d", [i0, up(p, lab, "%s = 1o" % IFs, [cc.H, cn.H])], "(/) = 1o")
    ne = cn.st("a1i", [p.st("neii", [p.st("necomi", [p.st("1n0", [], "1o =/= (/)")], "(/) =/= 1o")], "-. (/) = 1o")], "-. (/) = 1o")
    r = p.st("pm2.65da", [e, ne], "( %s -> -. -. %s )" % (cc.H, PHs))
    return cc.st("notnotrd", [r], PHs)


def gen_krstid():
    PH = lambda w: "( ( ( KNm ` %s ) ` %s ) = 1o -> ( ( KRst ` %s ) ` %s ) = %s )" % (w, YM, w, KQ, w)
    KA = ("N e. _om", "M e. %s" % DQ)
    NQ = "( N e. _om /\\ M e. %s )" % DQ

    def case(p, c, w, hs):
        t = tag_of(w)
        nq = c.st("jca", [c.get("N e. _om"), c.get("M e. %s" % DQ)], NQ)
        R = "( ( KRst ` %s ) ` %s )" % (w, KQ)
        if t in ("(/)", "1o"):
            e = c.st("syl", [nq, p.st("krst%sp" % {"(/)": "b", "1o": "s"}[t], hs, "( %s -> %s = %s )" % (NQ, R, w))], "%s = %s" % (R, w))
            return c.st("a1d", [e], PH(w))
        yp = c.st("a1i", [ym_pw(p)], "%s e. ~P _om" % YM)
        KN = "( ( KNm ` %s ) ` %s ) = 1o" % (w, YM)
        c2 = Ctx(p, (c.t, KN))
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        if t == "2o":
            CND = "( c e. dom M /\\ N = (/) )"
            IFR = "if ( %s , ( ( KInsL ` ( M ` c ) ) ` u ) , %s )" % (CND, w)
            kr = c.st("syl", [nq, p.st("krstcp", hs, "( %s -> %s = %s )" % (NQ, R, IFR))], "%s = %s" % (R, IFR))
            kn = c2.st("syl", [L2(yp, "%s e. ~P _om" % YM), p.st("knmcv", hs, "( %s e. ~P _om -> ( ( KNm ` %s ) ` %s ) = if ( c e. %s , 1o , (/) ) )" % (YM, w, YM, YM))],
                       "( ( KNm ` %s ) ` %s ) = if ( c e. %s , 1o , (/) )" % (w, YM, YM))
            k1 = c2.st("eqtr3d", [kn, c2.get(KN)], "if ( c e. %s , 1o , (/) ) = 1o" % YM)
            cy = if1(p, c2, k1, "c e. %s" % YM)
            nd = c2.st("syl", [cy, p.st("eldifn", [], "( c e. %s -> -. c e. dom M )" % YM)], "-. c e. dom M")
            nc = c2.st("intnanrd", [nd], "-. %s" % CND)
            e = c2.st("eqtrd", [L2(kr, "%s = %s" % (R, IFR)), c2.st("iffalsed", [nc], "%s = %s" % (IFR, w))], "%s = %s" % (R, w))
            return p.st("ex", [e], "( %s -> %s )" % (c.H, PH(w)))
        # binary nodes
        ka, kb = c.get("a e. KEx"), c.get("b e. KEx")
        KNA, KNB = "( ( KNm ` a ) ` %s ) = 1o" % YM, "( ( KNm ` b ) ` %s ) = 1o" % YM
        CB = "( %s /\\ %s )" % (KNA, KNB)
        lt = {"3o": "a", "4o": "l", "5o": "f"}[t]
        kn = c2.st("syl", [L2(yp, "%s e. ~P _om" % YM), p.st("knm%sv" % lt, hs, "( %s e. ~P _om -> ( ( KNm ` %s ) ` %s ) = if ( %s , 1o , (/) ) )" % (YM, w, YM, CB))],
                   "( ( KNm ` %s ) ` %s ) = if ( %s , 1o , (/) )" % (w, YM, CB))
        k1 = c2.st("eqtr3d", [kn, c2.get(KN)], "if ( %s , 1o , (/) ) = 1o" % CB)
        cb = if1(p, c2, k1, CB)
        ia = c2.st("mpd", [c2.st("simpld", [cb], KNA), L2(c.get(PH("a")), PH("a"))], "( ( KRst ` a ) ` %s ) = a" % KQ)
        ib = c2.st("mpd", [c2.st("simprd", [cb], KNB), L2(c.get(PH("b")), PH("b"))], "( ( KRst ` b ) ` %s ) = b" % KQ)
        S3 = "<. %s , <. ( ( KRst ` a ) ` %s ) , ( ( KRst ` b ) ` %s ) >. >." % (t, KQ, KQ)
        s3w = c2.st("opeq2d", [c2.st("opeq12d", [ia, ib], "<. ( ( KRst ` a ) ` %s ) , ( ( KRst ` b ) ` %s ) >. = <. a , b >." % (KQ, KQ))], "%s = %s" % (S3, w))
        if t in ("4o", "5o"):
            kr = c.st("syl", [nq, p.st("krst%sp" % lt, hs, "( %s -> %s = %s )" % (NQ, R, S3))], "%s = %s" % (R, S3))
            e = c2.st("eqtrd", [L2(kr, "%s = %s" % (R, S3)), s3w], "%s = %s" % (R, w))
            return p.st("ex", [e], "( %s -> %s )" % (c.H, PH(w)))
        SPN = "( %s KSp N )" % w
        ALLi = "A. i e. N ( 1st ` ( %s KSp i ) ) = 3o" % w
        ALLo = "A. o e. N ( 1st ` ( %s KSp o ) ) = 3o" % w
        HD = "( 1st ` ( 2nd ` %s ) )" % SPN
        FULL = "( %s /\\ ( 1st ` %s ) = 2o /\\ %s e. dom M )" % (ALLi, SPN, HD)
        MI = ("( seqom ( ( i e. _om , y e. _V |-> ( ( KInst ` y ) ` <. ( 2nd ` ( 2nd ` ( %s KSp i ) ) ) , (/) >. ) ) , "
              "( ( KInsL ` ( M ` %s ) ) ` ( 2nd ` ( 2nd ` %s ) ) ) ) ` N )") % (S3, HD, SPN)
        IFR = "if ( %s , %s , %s )" % (FULL, MI, S3)
        kr = c.st("syl", [nq, p.st("krstap", hs, "( %s -> %s = %s )" % (NQ, R, IFR))], "%s = %s" % (R, IFR))
        # the restoration's condition fails
        c3 = Ctx(p, (c2.t, FULL))
        ch3 = [c.H, c2.H, c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        fu = c3.get(FULL)
        ai = c3.st("simp1d", [fu], ALLi)
        ao = c3.st("sylib", [ai, p.st("cbvralvw", [p.st("!cong", [], "( i = o -> ( ( 1st ` ( %s KSp i ) ) = 3o <-> ( 1st ` ( %s KSp o ) ) = 3o ) )" % (w, w))], "( %s <-> %s )" % (ALLi, ALLo))], ALLo)
        t2 = c3.st("simp2d", [fu], "( 1st ` %s ) = 2o" % SPN)
        hm = c3.st("simp3d", [fu], "%s e. dom M" % HD)
        wk = c.st("simp1d", [c.st("syl2anc", [ka, kb, p.st("kexbin", [], "( ( a e. KEx /\\ b e. KEx ) -> ( %s e. KEx /\\ <. 4o , <. a , b >. >. e. KEx /\\ <. 5o , <. a , b >. >. e. KEx ) )" % w)],
                                   "( %s e. KEx /\\ <. 4o , <. a , b >. >. e. KEx /\\ <. 5o , <. a , b >. >. e. KEx )" % w)], "%s e. KEx" % w)
        wk3 = L3(wk, "%s e. KEx" % w)
        n3 = L3(c.get("N e. _om"), "N e. _om")
        SPH = "( %s e. KEx /\\ ( N e. _om /\\ %s ) /\\ %s e. ~P _om )" % (w, ALLo, YM)
        sph = c3.st("3jca", [wk3, c3.st("jca", [n3, ao], "( N e. _om /\\ %s )" % ALLo), L3(yp, "%s e. ~P _om" % YM)], SPH)
        KNS = "( ( KNm ` %s ) ` %s ) = 1o" % (SPN, YM)
        RHS = "( A. o e. N ( ( KNm ` ( %s KAg o ) ) ` %s ) = 1o /\\ %s )" % (w, YM, KNS)
        sp = c3.st("syl", [sph, p.st("knmsp", [], "( %s -> ( ( ( KNm ` %s ) ` %s ) = 1o <-> %s ) )" % (SPH, w, YM, RHS))], "( ( ( KNm ` %s ) ` %s ) = 1o <-> %s )" % (w, YM, RHS))
        kns = c3.st("simprd", [c3.st("mpbid", [L3(c2.get(KN), KN), sp], RHS)], KNS)
        SPE = "( %s e. KEx /\\ %s ) " % (w, ALLo)
        sx = c3.st("simpld", [c3.st("syl3anc", [wk3, n3, ao, p.st("kspex", [], "( ( %s e. KEx /\\ N e. _om /\\ %s ) -> ( %s e. KEx /\\ A. o e. N ( %s KAg o ) e. KEx ) )" % (w, ALLo, SPN, w))],
                                    "( %s e. KEx /\\ A. o e. N ( %s KAg o ) e. KEx )" % (SPN, w))], "%s e. KEx" % SPN)
        TL = "( 2nd ` ( 2nd ` %s ) )" % SPN
        C2F = "<. 2o , <. %s , %s >. >." % (HD, TL)
        INV = "( %s = %s /\\ %s e. _om )" % (SPN, C2F, HD)
        k2 = c3.st("mpd", [t2, c3.st("syl", [sx, p.st("kex2", [], "( %s e. KEx -> ( ( 1st ` %s ) = 2o -> %s ) )" % (SPN, SPN, INV))], "( ( 1st ` %s ) = 2o -> %s )" % (SPN, INV))], INV)
        se = c3.st("simpld", [k2], "%s = %s" % (SPN, C2F))
        kc = p.st("knmcv", [p.st("fvex", [], "%s e. _V" % HD), p.st("fvex", [], "%s e. _V" % TL)],
                  "( %s e. ~P _om -> ( ( KNm ` %s ) ` %s ) = if ( %s e. %s , 1o , (/) ) )" % (YM, C2F, YM, HD, YM))
        kc3 = c3.st("syl", [L3(yp, "%s e. ~P _om" % YM), kc], "( ( KNm ` %s ) ` %s ) = if ( %s e. %s , 1o , (/) )" % (C2F, YM, HD, YM))
        fe = c3.st("fveq1d", [c3.st("fveq2d", [se], "( KNm ` %s ) = ( KNm ` %s )" % (SPN, C2F))], "( ( KNm ` %s ) ` %s ) = ( ( KNm ` %s ) ` %s )" % (SPN, YM, C2F, YM))
        k5 = c3.st("eqtr3d", [c3.st("eqtrd", [fe, kc3], "( ( KNm ` %s ) ` %s ) = if ( %s e. %s , 1o , (/) )" % (SPN, YM, HD, YM)), kns], "if ( %s e. %s , 1o , (/) ) = 1o" % (HD, YM))
        hy = if1(p, c3, k5, "%s e. %s" % (HD, YM))
        nh = c3.st("syl", [hy, p.st("eldifn", [], "( %s e. %s -> -. %s e. dom M )" % (HD, YM, HD))], "-. %s e. dom M" % HD)
        nf = p.st("pm2.65da", [hm, nh], "( %s -> -. %s )" % (c2.H, FULL))
        e = c2.st("eqtrd", [c2.st("eqtrd", [L2(kr, "%s = %s" % (R, IFR)), c2.st("iffalsed", [nf], "%s = %s" % (IFR, S3))], "%s = %s" % (R, S3)), s3w], "%s = %s" % (R, w))
        return p.st("ex", [e], "( %s -> %s )" % (c.H, PH(w)))

    p, r = cases("krstid", "The restoration leaves an expression alone when none of its constants is named in the map's domain.", KA, PH, case)
    p.st("sylbir", [p.st("an32", [], "( ( ( N e. _om /\\ M e. %s ) /\\ A e. KEx ) <-> ( ( N e. _om /\\ A e. KEx ) /\\ M e. %s ) )" % (DQ, DQ)), r], "( ( ( N e. _om /\\ A e. KEx ) /\\ M e. %s ) -> %s )" % (DQ, PH("A")))
    p.done()


if __name__ == "__main__":
    gen_kex2()
    gen_krstid()
    open("k61b.msrc", "w").write("\n".join(kh.L) + "\n")
