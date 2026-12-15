#!/usr/bin/env python3
"""v3 (k107, seventh part): krstcl1, with one parameter ( ` N = 1o ` ) the
restoration keeps an expression closed at every depth when the templates
are closed below ` 1o ` .  As ` krstcl ` (k87n) except at a spine that
` df-krst ` restores: there the result is the template at the head's levels
instantiated at the restored argument ( ` krstap ` , ` seqomsuc ` ), closed
by ` kclinst ` from the template's closedness below ` 1o ` ( ` kclinsl ` ,
` kclmono ` ) and the argument's.  Used for the restored rules at every
tail (krmiorstwp) and for the closedness of the environment after a v3
nested step.  Writes k107g.msrc."""
import kh
from kind import Ctx
import kasm
from k13b import cases, tag_of, OMM, up, vexl, eq_sub
from k13c import ral_intro, rsp_at
from k61c import texl
from k71b import DQ
from k104b import TR1, NQ1, krstap1
from k87l import IFv, from_if
del kh.L[:]

CLf = lambda e, n: "( ( KCl ` %s ) ` %s ) = 1o" % (e, n)
TMo = "A. o e. dom M ( M ` o ) e. KEx"
TCo = "A. o e. dom M %s" % CLf("( M ` o )", "1o")
KAC1 = (("M e. %s" % DQ, TMo), TCo)
PHC1 = lambda w: "A. x e. _om ( %s -> %s )" % (CLf(w, "x"), CLf(TR1(w), "x"))
KRSTCL1_C = "( ( %s /\\ A e. KEx ) -> %s )" % (kasm.tstr(KAC1), PHC1("A"))


def cl_eq(p, cc, eqlab, X, Y_, n):
    """from eqlab : ( cc.H -> X = Y_ ) : ( cc.H -> ( ( KCl ` X ) ` n ) = ( ( KCl ` Y_ ) ` n ) )"""
    return cc.st("fveq1d", [cc.st("fveq2d", [eqlab], "( KCl ` %s ) = ( KCl ` %s )" % (X, Y_))], "( ( KCl ` %s ) ` %s ) = ( ( KCl ` %s ) ` %s )" % (X, n, Y_, n))


def gen_krstcl1():
    def case(p, c, w, hs):
        t = tag_of(w)
        R = TR1(w)
        nq = c.st("jca", [c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"), c.get("M e. %s" % DQ)], NQ1)
        B = lambda k: "( %s -> %s )" % (CLf(w, k), CLf(R, k))
        assert "k" not in c.H.split()
        if t == "2o":
            CND = "( c e. dom M /\\ 1o = (/) )"
            IFR = "if ( %s , ( ( KInsL ` ( M ` c ) ) ` u ) , %s )" % (CND, w)
            kr = c.st("syl", [nq, p.st("krstcp", hs, "( %s -> %s = %s )" % (NQ1, R, IFR))], "%s = %s" % (R, IFR))
            ncnd = p.st("intnan", [p.st("neii", [p.st("1n0", [], "1o =/= (/)")], "-. 1o = (/)")], "-. %s" % CND)
            e0 = c.st("eqtrd", [kr, c.st("a1i", [p.st("ax-mp", [ncnd, p.st("iffalse", [], "( -. %s -> %s = %s )" % (CND, IFR, w))], "%s = %s" % (IFR, w))], "%s = %s" % (IFR, w))], "%s = %s" % (R, w))
        elif t in ("(/)", "1o"):
            e0 = c.st("syl", [nq, p.st("krst%sp" % {"(/)": "b", "1o": "s"}[t], hs, "( %s -> %s = %s )" % (NQ1, R, w))], "%s = %s" % (R, w))
        S3 = "<. %s , <. %s , %s >. >." % (t, TR1("a"), TR1("b"))
        if t in ("4o", "5o"):
            kr = c.st("syl", [nq, p.st("krst%sp" % {"4o": "l", "5o": "f"}[t], hs, "( %s -> %s = %s )" % (NQ1, R, S3))], "%s = %s" % (R, S3))
        if t == "3o":
            w_, S3_, SPN, FULL, START, FF, MI = krstap1("a", "b")
            assert w_ == w and S3_ == S3
            IFR = "if ( %s , %s , %s )" % (FULL, MI, S3)
            kr = c.st("syl", [nq, p.st("krstap", hs, "( %s -> %s = %s )" % (NQ1, R, IFR))], "%s = %s" % (R, IFR))
            one = c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
            bK = kasm.apply(p, c, "krstex", (("1o e. _om", "M e. %s" % DQ, TMo), "b e. KEx"), "%s e. KEx" % TR1("b"), {"1o e. _om": one})

        def prove(c2):
            ch2 = [c.H, c2.H]
            c3 = Ctx(p, (c2.t, CLf(w, "k")))
            ch3 = ch2 + [c3.H]
            Lc = lambda lab, x: up(p, lab, x, ch3)
            hw = c3.get(CLf(w, "k"))
            k3 = up(p, c2.get("k e. _om"), "k e. _om", [c2.H, c3.H])
            if t in ("(/)", "1o", "2o"):
                res = c3.st("eqtrd", [cl_eq(p, c3, Lc(e0, "%s = %s" % (R, w)), R, w, "k"), hw], CLf(R, "k"))
                return p.st("ex", [res], "( %s -> %s )" % (c2.H, B("k")))
            nv = {"3o": "kclav", "4o": "kcllv", "5o": "kclfv"}[t]
            k2 = "k" if t == "3o" else "suc k"
            CY = "( %s /\\ %s )" % (CLf("a", "k"), CLf("b", k2))
            CZ = "( %s /\\ %s )" % (CLf(TR1("a"), "k"), CLf(TR1("b"), k2))
            cvY = c3.st("syl", [k3, p.st(nv, hs, "( k e. _om -> ( ( KCl ` %s ) ` k ) = %s )" % (w, IFv(CY)))], "( ( KCl ` %s ) ` k ) = %s" % (w, IFv(CY)))
            cy = from_if(p, c3, c3.st("eqtr3d", [cvY, hw], "%s = 1o" % IFv(CY)), CY)
            k2O = k3 if t == "3o" else c3.st("syl", [k3, p.st("peano2", [], "( k e. _om -> suc k e. _om )")], "suc k e. _om")
            ihf = lambda x_: lambda n: "( %s -> %s )" % (CLf(x_, n), CLf(TR1(x_), n))
            ia = c3.st("mpd", [c3.st("simpld", [cy], CLf("a", "k")), rsp_at(p, c3, "x", "k", "_om", ihf("a"), Lc(c.get(PHC1("a")), PHC1("a")), k3)], CLf(TR1("a"), "k"))
            ib = c3.st("mpd", [c3.st("simprd", [cy], CLf("b", k2)), rsp_at(p, c3, "x", k2, "_om", ihf("b"), Lc(c.get(PHC1("b")), PHC1("b")), k2O)], CLf(TR1("b"), k2))
            fa, fb = p.st("fvex", [], "%s e. _V" % TR1("a")), p.st("fvex", [], "%s e. _V" % TR1("b"))
            cvZ = c3.st("syl", [k3, p.st(nv, [fa, fb], "( k e. _om -> ( ( KCl ` %s ) ` k ) = %s )" % (S3, IFv(CZ)))], "( ( KCl ` %s ) ` k ) = %s" % (S3, IFv(CZ)))
            n3 = c3.st("eqtrd", [cvZ, c3.st("iftrued", [c3.st("jca", [ia, ib], CZ)], "%s = 1o" % IFv(CZ))], CLf(S3, "k"))
            if t in ("4o", "5o"):
                res = c3.st("eqtrd", [cl_eq(p, c3, Lc(kr, "%s = %s" % (R, S3)), R, S3, "k"), n3], CLf(R, "k"))
                return p.st("ex", [res], "( %s -> %s )" % (c2.H, B("k")))
            # an application: a restored spine or both parts
            cn = Ctx(p, (c3.t, "-. %s" % FULL))
            chn = ch3 + [cn.H]
            rn0 = cn.st("eqtrd", [up(p, kr, "%s = %s" % (R, IFR), chn), cn.st("iffalsed", [cn.get("-. %s" % FULL)], "%s = %s" % (IFR, S3))], "%s = %s" % (R, S3))
            resn = cn.st("eqtrd", [cl_eq(p, cn, rn0, R, S3, "k"), up(p, n3, CLf(S3, "k"), [c3.H, cn.H])], CLf(R, "k"))
            cf = Ctx(p, (c3.t, FULL))
            chf = ch3 + [cf.H]
            Lf = lambda lab, x: up(p, lab, x, chf)
            ful = cf.get(FULL)
            # MI is the template instantiated at the restored argument
            G = "seqom ( %s , %s )" % (FF, START)
            INS0 = "( ( KInst ` %s ) ` <. ( 2nd ` ( 2nd ` ( %s KSp (/) ) ) ) , (/) >. )" % (START, S3)
            RF = lambda i, y: "( ( KInst ` %s ) ` <. ( 2nd ` ( 2nd ` ( %s KSp %s ) ) ) , (/) >. )" % (y, S3, i)
            gq = p.st("eqid", [], "%s = %s" % (G, G))
            g1 = p.st("fveq2i", [p.st("df-1o", [], "1o = suc (/)")], "( %s ` 1o ) = ( %s ` suc (/) )" % (G, G))
            g2 = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("seqomsuc", [gq], "( (/) e. _om -> ( %s ` suc (/) ) = ( (/) %s ( %s ` (/) ) ) )" % (G, FF, G))],
                      "( %s ` suc (/) ) = ( (/) %s ( %s ` (/) ) )" % (G, FF, G))
            g3 = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % START), p.st("seqom0g", [gq], "( %s e. _V -> ( %s ` (/) ) = %s )" % (START, G, START))], "( %s ` (/) ) = %s" % (G, START))
            g4 = p.st("oveq2i", [g3], "( (/) %s ( %s ` (/) ) ) = ( (/) %s %s )" % (FF, G, FF, START))
            g5 = p.st("mp3an", [p.st("peano1", [], "(/) e. _om"), p.st("fvex", [], "%s e. _V" % START), p.st("fvex", [], "%s e. _V" % INS0),
                                p.st("ovmpog", [p.st("!cong", [], "( i = (/) -> %s = %s )" % (RF("i", "y"), RF("(/)", "y"))), p.st("!cong", [], "( y = %s -> %s = %s )" % (START, RF("(/)", "y"), INS0)),
                                                p.st("eqid", [], "%s = %s" % (FF, FF))],
                                     "( ( (/) e. _om /\\ %s e. _V /\\ %s e. _V ) -> ( (/) %s %s ) = %s )" % (START, INS0, FF, START, INS0))], "( (/) %s %s ) = %s" % (FF, START, INS0))
            mi = p.st("eqtri", [p.st("3eqtri", [g1, g2, g4], "%s = ( (/) %s %s )" % (MI, FF, START)), g5], "%s = %s" % (MI, INS0))
            t0 = cf.st("eqtrd", [Lf(kr, "%s = %s" % (R, IFR)), cf.st("iftrued", [ful], "%s = %s" % (IFR, MI))], "%s = %s" % (R, MI))
            t1 = cf.st("eqtrd", [t0, cf.st("a1i", [mi], "%s = %s" % (MI, INS0))], "%s = %s" % (R, INS0))
            e1, T1 = eq_sub(p, cf, cf.st("a1i", [p.st("ksp0", [p.st("opex", [], "%s e. _V" % S3)], "( %s KSp (/) ) = %s" % (S3, S3))], "( %s KSp (/) ) = %s" % (S3, S3)), "( %s KSp (/) )" % S3, S3, INS0)
            o2s = p.st("op2nd", [texl(p, "3o"), p.st("opex", [], "<. %s , %s >. e. _V" % (TR1("a"), TR1("b")))], "( 2nd ` %s ) = <. %s , %s >." % (S3, TR1("a"), TR1("b")))
            o22 = p.st("eqtri", [p.st("fveq2i", [o2s], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` <. %s , %s >. )" % (S3, TR1("a"), TR1("b"))), p.st("op2nd", [fa, fb], "( 2nd ` <. %s , %s >. ) = %s" % (TR1("a"), TR1("b"), TR1("b")))],
                        "( 2nd ` ( 2nd ` %s ) ) = %s" % (S3, TR1("b")))
            e2, INS = eq_sub(p, cf, cf.st("a1i", [o22], "( 2nd ` ( 2nd ` %s ) ) = %s" % (S3, TR1("b"))), "( 2nd ` ( 2nd ` %s ) )" % S3, TR1("b"), T1)
            assert INS == "( ( KInst ` %s ) ` <. %s , (/) >. )" % (START, TR1("b"))
            tr = cf.st("eqtrd", [t1, cf.st("eqtrd", [e1, e2], "%s = %s" % (INS0, INS))], "%s = %s" % (R, INS))
            # the head: a template name with a list of levels
            HD, TL = "( 1st ` ( 2nd ` %s ) )" % SPN, "( 2nd ` ( 2nd ` %s ) )" % SPN
            assert START == "( ( KInsL ` ( M ` %s ) ) ` %s )" % (HD, TL)
            W2 = "( 1st ` ( 2nd ` %s ) )" % w
            s1 = p.st("oveq2i", [p.st("df-1o", [], "1o = suc (/)")], "%s = ( %s KSp suc (/) )" % (SPN, w))
            s2 = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kspsuc", [p.st("opex", [], "%s e. _V" % w)], "( (/) e. _om -> ( %s KSp suc (/) ) = ( %s KSp (/) ) )" % (w, W2))], "( %s KSp suc (/) ) = ( %s KSp (/) )" % (w, W2))
            o2 = p.st("op2nd", [texl(p, "3o"), p.st("opex", [], "<. a , b >. e. _V")], "( 2nd ` %s ) = <. a , b >." % w)
            o1 = p.st("eqtri", [p.st("fveq2i", [o2], "%s = ( 1st ` <. a , b >. )" % W2), p.st("op1st", hs, "( 1st ` <. a , b >. ) = a")], "%s = a" % W2)
            s3 = p.st("oveq1i", [o1], "( %s KSp (/) ) = ( a KSp (/) )" % W2)
            spa = p.st("eqtri", [p.st("3eqtri", [s1, s2, s3], "%s = ( a KSp (/) )" % SPN), p.st("ksp0", [vexl(p, "a")], "( a KSp (/) ) = a")], "%s = a" % SPN)
            sp1 = cf.st("a1i", [spa], "%s = a" % SPN)
            a2o = cf.st("eqtr3d", [cf.st("fveq2d", [sp1], "( 1st ` %s ) = ( 1st ` a )" % SPN), cf.st("simp2d", [ful], "( 1st ` %s ) = 2o" % SPN)], "( 1st ` a ) = 2o")
            U0 = "( 2nd ` ( 2nd ` a ) )"
            aK = Lf(c.get("a e. KEx"), "a e. KEx")
            u0 = cf.st("mpd", [a2o, cf.st("syl", [aK, p.st("kex2l", [], "( a e. KEx -> ( ( 1st ` a ) = 2o -> %s e. %s ) )" % (U0, OMM))], "( ( 1st ` a ) = 2o -> %s e. %s )" % (U0, OMM))], "%s e. %s" % (U0, OMM))
            x2 = cf.st("fveq2d", [cf.st("fveq2d", [sp1], "( 2nd ` %s ) = ( 2nd ` a )" % SPN)], "%s = %s" % (TL, U0))
            tlo = cf.st("eqeltrd", [x2, u0], "%s e. %s" % (TL, OMM))
            hdm = cf.st("simp3d", [ful], "%s e. dom M" % HD)
            MH = "( M ` %s )" % HD
            mc = rsp_at(p, cf, "o", HD, "dom M", lambda o: "( M ` %s ) e. KEx" % o, Lf(c.get(TMo), TMo), hdm)
            mcl = rsp_at(p, cf, "o", HD, "dom M", lambda o: CLf("( M ` %s )" % o, "1o"), Lf(c.get(TCo), TCo), hdm)
            stK = cf.st("syl2anc", [mc, tlo, p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (MH, TL, OMM, START))], "%s e. KEx" % START)
            # the template is closed below suc k
            kf = up(p, k3, "k e. _om", [c3.H, cf.H])
            sk = cf.st("syl", [kf, p.st("peano2", [], "( k e. _om -> suc k e. _om )")], "suc k e. _om")
            z1 = cf.st("syl", [cf.st("syl", [kf, p.st("nnord", [], "( k e. _om -> Ord k )")], "Ord k"), p.st("0elsuc", [], "( Ord k -> (/) e. suc k )")], "(/) e. suc k")
            o1s = cf.st("eqsstrid", [p.st("df1o2", [], "1o = { (/) }"), cf.st("syl", [z1, p.st("snssi", [], "( (/) e. suc k -> { (/) } C_ suc k )")], "{ (/) } C_ suc k")], "1o C_ suc k")
            JK = "( 1o e. _om /\\ suc k e. _om )"
            SK = "( 1o C_ suc k /\\ %s )" % CLf(MH, "1o")
            mono = cf.st("syl3anc", [mc, cf.st("jca", [cf.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"), sk], JK), cf.st("jca", [o1s, mcl], SK),
                                     p.st("kclmono", [], "( ( %s e. KEx /\\ %s /\\ %s ) -> %s )" % (MH, JK, SK, CLf(MH, "suc k")))], CLf(MH, "suc k"))
            KLM = "( LW ^m _om )"
            tlL = cf.st("syl", [tlo, p.st("sseli", [p.st("kulvmap", [], "%s C_ %s" % (OMM, KLM))], "( %s e. %s -> %s e. %s )" % (TL, OMM, TL, KLM))], "%s e. %s" % (TL, KLM))
            kin = cf.st("syl3anc", [mc, tlL, sk, p.st("kclinsl", [], "( ( %s e. KEx /\\ %s e. %s /\\ suc k e. _om ) -> ( ( KCl ` %s ) ` suc k ) = ( ( KCl ` %s ) ` suc k ) )" % (MH, TL, KLM, START, MH))],
                        "( ( KCl ` %s ) ` suc k ) = ( ( KCl ` %s ) ` suc k )" % (START, MH))
            stc = cf.st("eqtrd", [kin, mono], CLf(START, "suc k"))
            k0 = cf.st("syl", [kf, p.st("nna0", [], "( k e. _om -> ( k +o (/) ) = k )")], "( k +o (/) ) = k")
            sk0 = cf.st("suceqd", [k0], "suc ( k +o (/) ) = suc k")
            stc0 = cf.st("eqtrd", [cf.st("fveq2d", [sk0], "( ( KCl ` %s ) ` suc ( k +o (/) ) ) = ( ( KCl ` %s ) ` suc k )" % (START, START)), stc], CLf(START, "suc ( k +o (/) )"))
            ibf = up(p, ib, CLf(TR1("b"), "k"), [c3.H, cf.H])
            bKf = Lf(bK, "%s e. KEx" % TR1("b"))
            HI = "( ( %s e. KEx /\\ %s e. KEx ) /\\ ( k e. _om /\\ (/) e. _om ) /\\ ( %s /\\ %s ) )" % (START, TR1("b"), CLf(START, "suc ( k +o (/) )"), CLf(TR1("b"), "k"))
            ki = cf.st("syl3anc", [cf.st("jca", [stK, bKf], "( %s e. KEx /\\ %s e. KEx )" % (START, TR1("b"))),
                                   cf.st("jca", [kf, cf.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( k e. _om /\\ (/) e. _om )"),
                                   cf.st("jca", [stc0, ibf], "( %s /\\ %s )" % (CLf(START, "suc ( k +o (/) )"), CLf(TR1("b"), "k"))),
                                   p.st("kclinst", [], "( %s -> %s )" % (HI, CLf(INS, "( k +o (/) )")))], CLf(INS, "( k +o (/) )"))
            ki2 = cf.st("eqtr3d", [cf.st("fveq2d", [k0], "( ( KCl ` %s ) ` ( k +o (/) ) ) = ( ( KCl ` %s ) ` k )" % (INS, INS)), ki], CLf(INS, "k"))
            resf = cf.st("eqtrd", [cl_eq(p, cf, tr, R, INS, "k"), ki2], CLf(R, "k"))
            res = p.st("pm2.61dan", [resf, resn], "( %s -> %s )" % (c3.H, CLf(R, "k")))
            return p.st("ex", [res], "( %s -> %s )" % (c2.H, B("k")))
        return ral_intro(p, c, "x", "k", "_om", B, prove)
    p, r = cases("krstcl1", "With one parameter, ` KRst ` keeps an expression closed at every depth when the templates are closed below ` 1o ` .", KAC1, PHC1, case)
    p.done()


if __name__ == "__main__":
    gen_krstcl1()
    open("k107g.msrc", "w").write("\n".join(kh.L) + "\n")
