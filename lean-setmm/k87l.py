#!/usr/bin/env python3
"""Step 4d (k87, twelfth part): the names of restored expressions
( krstnm ): with no parameters, ` KRst ` replaces the constants of ` dom M `
by their templates at the constants' levels and keeps the rest of the
expression, so a restored expression whose expression mentions names in
` Y ` mentions names in ` Z ` when the templates do and every name of ` Y `
outside ` dom M ` is in ` Z ` .  Writes k87l.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from kasm import tsub
from k13b import cases, tag_of, OMM, up
from k13c import rsp_at
from k61c import texl
del kh.L[:]

DQ = "~P ( _om X. LW )"
TRs = lambda x: "( ( KRst ` %s ) ` <. (/) , M >. )" % x
NMf = lambda e, Y: "( ( KNm ` %s ) ` %s ) = 1o" % (e, Y)
TM = "A. o e. dom M ( M ` o ) e. KEx"
NMT = "A. o e. dom M %s" % NMf("( M ` o )", "Z")
YZ = "A. o e. Y ( -. o e. dom M -> o e. Z )"
KA = (("M e. %s" % DQ, TM), (NMT, YZ), ("Y e. ~P _om", "Z e. ~P _om"))
PH = lambda w: "( %s -> %s )" % (NMf(w, "Y"), NMf(TRs(w), "Z"))
NQ = "( (/) e. _om /\\ M e. %s )" % DQ
IFv = lambda cnd: "if ( %s , 1o , (/) )" % cnd


def from_if(p, cc, eqlab, cnd):
    """( cc.H -> cnd ) from eqlab : ( cc.H -> if ( cnd , 1o , (/) ) = 1o )"""
    cn = Ctx(p, (cc.t, "-. %s" % cnd))
    iff = cn.st("iffalsed", [cn.get("-. %s" % cnd)], "%s = (/)" % IFv(cnd))
    one = cn.st("eqtr3d", [up(p, eqlab, "%s = 1o" % IFv(cnd), [cc.H, cn.H]), iff], "1o = (/)")
    ne = cn.st("a1i", [p.st("neii", [p.st("1n0", [], "1o =/= (/)")], "-. 1o = (/)")], "-. 1o = (/)")
    return p.st("condan", [one, ne], "( %s -> %s )" % (cc.H, cnd))


def nm_eq(p, cc, eqlab, X, Y_, Z):
    """from eqlab : ( cc.H -> X = Y_ ) : ( cc.H -> ( ( KNm ` X ) ` Z ) = ( ( KNm ` Y_ ) ` Z ) )"""
    return cc.st("fveq1d", [cc.st("fveq2d", [eqlab], "( KNm ` %s ) = ( KNm ` %s )" % (X, Y_))], "( ( KNm ` %s ) ` %s ) = ( ( KNm ` %s ) ` %s )" % (X, Z, Y_, Z))


def gen_krstnm():
    def case(p, c, w, hs):
        t = tag_of(w)
        nq = c.st("jca", [c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), c.get("M e. %s" % DQ)], NQ)
        R = TRs(w)
        yP, zP = c.get("Y e. ~P _om"), c.get("Z e. ~P _om")
        if t in ("(/)", "1o"):
            sfx = {"(/)": "b", "1o": "s"}[t]
            e = c.st("syl", [nq, p.st("krst%sp" % sfx, hs, "( %s -> %s = %s )" % (NQ, R, w))], "%s = %s" % (R, w))
            n = c.st("syl", [zP, p.st("knm%sv" % sfx, hs, "( Z e. ~P _om -> ( ( KNm ` %s ) ` Z ) = 1o )" % w)], NMf(w, "Z"))
            k = c.st("eqtrd", [nm_eq(p, c, e, R, w, "Z"), n], NMf(R, "Z"))
            return c.st("a1d", [k], PH(w))
        if t == "2o":
            CND = "( c e. dom M /\\ (/) = (/) )"
            IL = "( ( KInsL ` ( M ` c ) ) ` u )"
            IFR = "if ( %s , %s , %s )" % (CND, IL, w)
            kr = c.st("syl", [nq, p.st("krstcp", hs, "( %s -> %s = %s )" % (NQ, R, IFR))], "%s = %s" % (R, IFR))
            c2 = Ctx(p, (c.t, NMf(w, "Y")))
            ch2 = [c.H, c2.H]
            L2 = lambda lab, x: up(p, lab, x, ch2)
            cvY = c2.st("syl", [L2(yP, "Y e. ~P _om"), p.st("knmcv", hs, "( Y e. ~P _om -> ( ( KNm ` %s ) ` Y ) = %s )" % (w, IFv("c e. Y")))], "( ( KNm ` %s ) ` Y ) = %s" % (w, IFv("c e. Y")))
            e1 = c2.st("eqtr3d", [cvY, c2.get(NMf(w, "Y"))], "%s = 1o" % IFv("c e. Y"))
            cy = from_if(p, c2, e1, "c e. Y")
            c4 = Ctx(p, (c2.t, "c e. dom M"))
            ch4 = ch2 + [c4.H]
            L4 = lambda lab, x: up(p, lab, x, ch4)
            cd = c4.get("c e. dom M")
            cnd = c4.st("jca", [cd, c4.st("a1i", [p.st("eqid", [], "(/) = (/)")], "(/) = (/)")], CND)
            r4 = c4.st("eqtrd", [L4(kr, "%s = %s" % (R, IFR)), c4.st("iftrued", [cnd], "%s = %s" % (IFR, IL))], "%s = %s" % (R, IL))
            mc = rsp_at(p, c4, "o", "c", "dom M", lambda o: "( M ` %s ) e. KEx" % o, c4.get(TM), cd)
            nmc = rsp_at(p, c4, "o", "c", "dom M", lambda o: NMf("( M ` %s )" % o, "Z"), c4.get(NMT), cd)
            uL = c4.st("syl", [c4.get("u e. %s" % OMM), p.st("sseli", [p.st("kulvmap", [], "%s C_ ( LW ^m _om )" % OMM)], "( u e. %s -> u e. ( LW ^m _om ) )" % OMM)], "u e. ( LW ^m _om )")
            kin = c4.st("syl2anc", [c4.st("jca", [uL, L4(zP, "Z e. ~P _om")], "( u e. ( LW ^m _om ) /\\ Z e. ~P _om )"), mc,
                                    p.st("knminsl", [], "( ( ( u e. ( LW ^m _om ) /\\ Z e. ~P _om ) /\\ ( M ` c ) e. KEx ) -> ( ( KNm ` %s ) ` Z ) = ( ( KNm ` ( M ` c ) ) ` Z ) )" % IL)],
                        "( ( KNm ` %s ) ` Z ) = ( ( KNm ` ( M ` c ) ) ` Z )" % IL)
            res4 = c4.st("eqtrd", [c4.st("eqtrd", [nm_eq(p, c4, r4, R, IL, "Z"), kin], "( ( KNm ` %s ) ` Z ) = ( ( KNm ` ( M ` c ) ) ` Z )" % R), nmc], NMf(R, "Z"))
            c5 = Ctx(p, (c2.t, "-. c e. dom M"))
            ch5 = ch2 + [c5.H]
            L5 = lambda lab, x: up(p, lab, x, ch5)
            nd = c5.get("-. c e. dom M")
            r5 = c5.st("eqtrd", [L5(kr, "%s = %s" % (R, IFR)), c5.st("iffalsed", [c5.st("intnanrd", [nd], "-. %s" % CND)], "%s = %s" % (IFR, w))], "%s = %s" % (R, w))
            cz = c5.st("mpd", [nd, rsp_at(p, c5, "o", "c", "Y", lambda o: "( -. %s e. dom M -> %s e. Z )" % (o, o), c5.get(YZ), up(p, cy, "c e. Y", [c2.H, c5.H]))], "c e. Z")
            cvZ = c5.st("syl", [L5(zP, "Z e. ~P _om"), p.st("knmcv", hs, "( Z e. ~P _om -> ( ( KNm ` %s ) ` Z ) = %s )" % (w, IFv("c e. Z")))], "( ( KNm ` %s ) ` Z ) = %s" % (w, IFv("c e. Z")))
            nwz = c5.st("eqtrd", [cvZ, c5.st("iftrued", [cz], "%s = 1o" % IFv("c e. Z"))], NMf(w, "Z"))
            res5 = c5.st("eqtrd", [nm_eq(p, c5, r5, R, w, "Z"), nwz], NMf(R, "Z"))
            res2 = p.st("pm2.61dan", [res4, res5], "( %s -> %s )" % (c2.H, NMf(R, "Z")))
            return p.st("ex", [res2], "( %s -> %s )" % (c.H, PH(w)))
        S3 = "<. %s , <. %s , %s >. >." % (t, TRs("a"), TRs("b"))
        if t in ("4o", "5o"):
            kr = c.st("syl", [nq, p.st("krst%sp" % {"4o": "l", "5o": "f"}[t], hs, "( %s -> %s = %s )" % (NQ, R, S3))], "%s = %s" % (R, S3))
        else:
            SPN = "( %s KSp (/) )" % w
            ALLi = "A. i e. (/) ( 1st ` ( %s KSp i ) ) = 3o" % w
            HD = "( 1st ` ( 2nd ` %s ) )" % SPN
            TL = "( 2nd ` ( 2nd ` %s ) )" % SPN
            FULL = "( %s /\\ ( 1st ` %s ) = 2o /\\ %s e. dom M )" % (ALLi, SPN, HD)
            ARG = lambda i: "( 2nd ` ( 2nd ` ( %s KSp %s ) ) )" % (S3, i)
            IL = "( ( KInsL ` ( M ` %s ) ) ` %s )" % (HD, TL)
            FM = "( i e. _om , y e. _V |-> ( ( KInst ` y ) ` <. %s , (/) >. ) )" % ARG("i")
            MI = "( seqom ( %s , %s ) ` (/) )" % (FM, IL)
            IFR = "if ( %s , %s , %s )" % (FULL, MI, S3)
            kr0 = c.st("syl", [nq, p.st("krstap", hs, "( %s -> %s = %s )" % (NQ, R, IFR))], "%s = %s" % (R, IFR))
            e1 = p.st("ksp0", [p.st("opex", [], "%s e. _V" % w)], "%s = %s" % (SPN, w))
            e2 = p.st("op1st", [texl(p, "3o"), p.st("opex", [], "<. a , b >. e. _V")], "( 1st ` %s ) = 3o" % w)
            e3 = p.st("eqtri", [p.st("fveq2i", [e1], "( 1st ` %s ) = ( 1st ` %s )" % (SPN, w)), e2], "( 1st ` %s ) = 3o" % SPN)
            n2 = p.st("neii", [p.st("eqnetri", [e3, p.st("kutag32", [], "3o =/= 2o")], "( 1st ` %s ) =/= 2o" % SPN)], "-. ( 1st ` %s ) = 2o" % SPN)
            nf = c.st("intn3an2d", [c.st("a1i", [n2], "-. ( 1st ` %s ) = 2o" % SPN)], "-. %s" % FULL)
            kr = c.st("eqtrd", [kr0, c.st("iffalsed", [nf], "%s = %s" % (IFR, S3))], "%s = %s" % (R, S3))
        nv = {"3o": "knmav", "4o": "knmlv", "5o": "knmfv"}[t]
        CY = "( %s /\\ %s )" % (NMf("a", "Y"), NMf("b", "Y"))
        CZ = "( %s /\\ %s )" % (NMf(TRs("a"), "Z"), NMf(TRs("b"), "Z"))
        c2 = Ctx(p, (c.t, NMf(w, "Y")))
        ch2 = [c.H, c2.H]
        L2 = lambda lab, x: up(p, lab, x, ch2)
        cvY = c2.st("syl", [L2(yP, "Y e. ~P _om"), p.st(nv, hs, "( Y e. ~P _om -> ( ( KNm ` %s ) ` Y ) = %s )" % (w, IFv(CY)))], "( ( KNm ` %s ) ` Y ) = %s" % (w, IFv(CY)))
        cy = from_if(p, c2, c2.st("eqtr3d", [cvY, c2.get(NMf(w, "Y"))], "%s = 1o" % IFv(CY)), CY)
        ia = c2.st("mpd", [c2.st("simpld", [cy], NMf("a", "Y")), c2.get(PH("a"))], NMf(TRs("a"), "Z"))
        ib = c2.st("mpd", [c2.st("simprd", [cy], NMf("b", "Y")), c2.get(PH("b"))], NMf(TRs("b"), "Z"))
        fa, fb = p.st("fvex", [], "%s e. _V" % TRs("a")), p.st("fvex", [], "%s e. _V" % TRs("b"))
        cvZ = c2.st("syl", [L2(zP, "Z e. ~P _om"), p.st(nv, [fa, fb], "( Z e. ~P _om -> ( ( KNm ` %s ) ` Z ) = %s )" % (S3, IFv(CZ)))], "( ( KNm ` %s ) ` Z ) = %s" % (S3, IFv(CZ)))
        n3 = c2.st("eqtrd", [cvZ, c2.st("iftrued", [c2.st("jca", [ia, ib], CZ)], "%s = 1o" % IFv(CZ))], NMf(S3, "Z"))
        res = c2.st("eqtrd", [nm_eq(p, c2, L2(kr, "%s = %s" % (R, S3)), R, S3, "Z"), n3], NMf(R, "Z"))
        return p.st("ex", [res], "( %s -> %s )" % (c.H, PH(w)))
    p, r = cases("krstnm", "With no parameters, a restored expression mentions names in ` Z ` when its expression mentions names in ` Y ` , the templates mention names in ` Z ` and every name of ` Y ` outside ` dom M ` is in ` Z ` .", KA, PH, case)
    p.done()


if __name__ == "__main__":
    gen_krstnm()
    open("k87l.msrc", "w").write("\n".join(kh.L) + "\n")
