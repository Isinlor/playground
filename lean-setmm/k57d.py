#!/usr/bin/env python3
"""Step 4e (k57, fourth part): at a level valuation where the former's
sort is zero, the fields of the structure's constructor take only the
value ` (/) ` .  knna3: two rearrangements of sums of natural numbers.
kstz: under the hypothesis ` UZ ` (at such a level valuation, the field
types' values are subsets of ` 1o ` ), a valuation reached through the
constructor's parameters and fields has ` (/) ` at every field position.
kubz: ` UZ ` follows from derivable universe levels of the fields that are
below the former's sort at every level valuation (4a's ` UBA ` ).
Writes k57d.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import W, KI, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import DM
from k16b import Pp
from k16c import XTl
import k21a
import k57a
from k57c import C0, NF, UU
from kasm import apply, tinst
del kh.L[:]

NPk = lambda k: "( %s +o %s )" % (Pp, k)
EVs = lambda S: "( ( KEv ` %s ) ` %s )" % (UU, S)
UZf = lambda S, T: "( %s = (/) -> A. k e. %s A. x' e. %s ( ( KI ` %s ) ` <. %s , <. x' , %s >. >. ) C_ 1o )" % (
    EVs(S), NF, XTl(C0, NPk("k"), R0, S, T), DM(C0, NPk("k")), S, T)
UZ = UZf("S", "T")
KNNA3 = "( ( J +o suc ( P +o M ) ) = ( P +o ( J +o suc M ) ) /\\ ( ( P +o M ) +o suc J ) = ( P +o ( J +o suc M ) ) )"


def gen_knna3():
    p = P("knna3", "Two rearrangements of ` J + ( P + M ) + 1 ` .")
    c = Ctx(p, ("P e. _om", "J e. _om", "M e. _om"))
    sP, sJ, sM = c.get("P e. _om"), c.get("J e. _om"), c.get("M e. _om")
    pm = c.st("syl2anc", [sP, sM, p.st("nnacl", [], "( ( P e. _om /\\ M e. _om ) -> ( P +o M ) e. _om )")], "( P +o M ) e. _om")
    jm = c.st("syl2anc", [sJ, sM, p.st("nnacl", [], "( ( J e. _om /\\ M e. _om ) -> ( J +o M ) e. _om )")], "( J +o M ) e. _om")
    sj = c.st("syl", [sJ, p.st("peano2", [], "( J e. _om -> suc J e. _om )")], "suc J e. _om")
    a1 = c.st("syl2anc", [sJ, pm, p.st("nnasuc", [], "( ( J e. _om /\\ ( P +o M ) e. _om ) -> ( J +o suc ( P +o M ) ) = suc ( J +o ( P +o M ) ) )")], "( J +o suc ( P +o M ) ) = suc ( J +o ( P +o M ) )")
    a2 = c.st("syl3anc", [sJ, sP, sM, p.st("nnaass", [], "( ( J e. _om /\\ P e. _om /\\ M e. _om ) -> ( ( J +o P ) +o M ) = ( J +o ( P +o M ) ) )")], "( ( J +o P ) +o M ) = ( J +o ( P +o M ) )")
    a3 = c.st("syl2anc", [sJ, sP, p.st("nnacom", [], "( ( J e. _om /\\ P e. _om ) -> ( J +o P ) = ( P +o J ) )")], "( J +o P ) = ( P +o J )")
    a4 = c.st("syl3anc", [sP, sJ, sM, p.st("nnaass", [], "( ( P e. _om /\\ J e. _om /\\ M e. _om ) -> ( ( P +o J ) +o M ) = ( P +o ( J +o M ) ) )")], "( ( P +o J ) +o M ) = ( P +o ( J +o M ) )")
    b1 = c.st("eqtr3d", [a2, c.st("eqtrd", [c.st("oveq1d", [a3], "( ( J +o P ) +o M ) = ( ( P +o J ) +o M )"), a4], "( ( J +o P ) +o M ) = ( P +o ( J +o M ) )")],
              "( J +o ( P +o M ) ) = ( P +o ( J +o M ) )")
    b2 = c.st("eqtrd", [a1, c.st("suceqd", [b1], "suc ( J +o ( P +o M ) ) = suc ( P +o ( J +o M ) )")], "( J +o suc ( P +o M ) ) = suc ( P +o ( J +o M ) )")
    d1 = c.st("syl2anc", [sP, jm, p.st("nnasuc", [], "( ( P e. _om /\\ ( J +o M ) e. _om ) -> ( P +o suc ( J +o M ) ) = suc ( P +o ( J +o M ) ) )")], "( P +o suc ( J +o M ) ) = suc ( P +o ( J +o M ) )")
    d2 = c.st("syl2anc", [sJ, sM, p.st("nnasuc", [], "( ( J e. _om /\\ M e. _om ) -> ( J +o suc M ) = suc ( J +o M ) )")], "( J +o suc M ) = suc ( J +o M )")
    d4 = c.st("oveq2d", [d2], "( P +o ( J +o suc M ) ) = ( P +o suc ( J +o M ) )")
    e1 = c.st("eqtrd", [d4, d1], "( P +o ( J +o suc M ) ) = suc ( P +o ( J +o M ) )")
    g1 = c.st("eqtr4d", [b2, e1], "( J +o suc ( P +o M ) ) = ( P +o ( J +o suc M ) )")
    f1 = c.st("syl3anc", [sP, sM, sj, p.st("nnaass", [], "( ( P e. _om /\\ M e. _om /\\ suc J e. _om ) -> ( ( P +o M ) +o suc J ) = ( P +o ( M +o suc J ) ) )")], "( ( P +o M ) +o suc J ) = ( P +o ( M +o suc J ) )")
    f2 = c.st("syl2anc", [sM, sJ, p.st("nnasuc", [], "( ( M e. _om /\\ J e. _om ) -> ( M +o suc J ) = suc ( M +o J ) )")], "( M +o suc J ) = suc ( M +o J )")
    f3 = c.st("syl2anc", [sM, sJ, p.st("nnacom", [], "( ( M e. _om /\\ J e. _om ) -> ( M +o J ) = ( J +o M ) )")], "( M +o J ) = ( J +o M )")
    f5 = c.st("eqtrd", [f2, c.st("suceqd", [f3], "suc ( M +o J ) = suc ( J +o M )")], "( M +o suc J ) = suc ( J +o M )")
    f6 = c.st("eqtr4d", [f5, d2], "( M +o suc J ) = ( J +o suc M )")
    g2 = c.st("eqtrd", [f1, c.st("oveq2d", [f6], "( P +o ( M +o suc J ) ) = ( P +o ( J +o suc M ) )")], "( ( P +o M ) +o suc J ) = ( P +o ( J +o suc M ) )")
    c.st("jca", [g1, g2], KNNA3)
    p.done()


KSTZ_H = ((("S e. %s" % D1, "T e. %s" % D3), ("%s e. KEx" % C0, "%s e. _om" % Pp, "%s e. _om" % NF)), (KPS(C0, NPk(NF)), UZ, "%s = (/)" % EVs("S")), "X e. %s" % XTl(C0, NPk(NF), R0, "S", "T"))
KSTZ = "A. j e. %s ( X ` j ) = (/)" % NF


def gen_kstz():
    p = P("kstz", "At a level valuation where the former's sort is zero and the field types' values are subsets of ` 1o ` , a valuation reached through the constructor's parameters and fields is ` (/) ` at every field position.")
    c = Ctx(p, KSTZ_H)
    g = c.get
    sS, sT, sC, sP, sN, kpC, uz, ev0, xX = [g(x) for x in k57a.leaves_of(KSTZ_H)]
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    PN = NPk(NF)
    pn = c.st("syl2anc", [sP, sN, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, PN))], "%s e. _om" % PN)
    UZB = "A. k e. %s A. x' e. %s ( ( KI ` %s ) ` <. S , <. x' , T >. >. ) C_ 1o" % (NF, XTl(C0, NPk("k"), R0, "S", "T"), DM(C0, NPk("k")))
    uzb = c.st("mpd", [ev0, uz], UZB)

    def pj(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bN = c2.get("b e. %s" % NF)
        sN2, sP2 = L(sN, "%s e. _om" % NF), L(sP, "%s e. _om" % Pp)
        bo = c2.st("syl2anc", [bN, sN2, p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NF, NF))], "b e. _om")
        M = "( KSb ` <. %s , suc b >. )" % NF
        rg = c2.st("syl2anc", [sN2, bN, p.st("ksbreg", [], "( ( %s e. _om /\\ b e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = b ) )" % (NF, NF, M, NF, NF, M))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = b )" % (M, NF, NF, M))
        mN = c2.st("simpld", [rg], "%s e. %s" % (M, NF))
        mo = c2.st("syl2anc", [mN, sN2, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (M, NF, NF, M))], "%s e. _om" % M)
        iv = c2.st("syl2anc", [sN2, bN, p.st("ksbinvg", [], "( ( %s e. _om /\\ b e. %s ) -> ( suc b +o %s ) = %s )" % (NF, NF, M, NF))], "( suc b +o %s ) = %s" % (M, NF))
        s1 = c2.st("syl2anc", [bo, mo, p.st("nnsucadd2", [], "( ( b e. _om /\\ %s e. _om ) -> ( suc b +o %s ) = suc ( b +o %s ) )" % (M, M, M))], "( suc b +o %s ) = suc ( b +o %s )" % (M, M))
        s2 = c2.st("syl2anc", [bo, mo, p.st("nnasuc", [], "( ( b e. _om /\\ %s e. _om ) -> ( b +o suc %s ) = suc ( b +o %s ) )" % (M, M, M))], "( b +o suc %s ) = suc ( b +o %s )" % (M, M))
        jsm = c2.st("eqtrd", [c2.st("eqtr4d", [s2, s1], "( b +o suc %s ) = ( suc b +o %s )" % (M, M)), iv], "( b +o suc %s ) = %s" % (M, NF))
        KN = KNNA3.replace("P", Pp).replace("J", "b").replace("M", M)
        kn = c2.st("syl3anc", [sP2, bo, mo, p.st("knna3", [], "( ( %s e. _om /\\ b e. _om /\\ %s e. _om ) -> %s )" % (Pp, M, KN))], KN)
        PM = "( %s +o %s )" % (Pp, M)
        n1 = c2.st("eqtrd", [c2.st("simpld", [kn], "( b +o suc %s ) = ( %s +o ( b +o suc %s ) )" % (PM, Pp, M)), c2.st("oveq2d", [jsm], "( %s +o ( b +o suc %s ) ) = %s" % (Pp, M, PN))],
                   "( b +o suc %s ) = %s" % (PM, PN))
        n2 = c2.st("eqtrd", [c2.st("simprd", [kn], "( %s +o suc b ) = ( %s +o ( b +o suc %s ) )" % (PM, Pp, M)), c2.st("oveq2d", [jsm], "( %s +o ( b +o suc %s ) ) = %s" % (Pp, M, PN))],
                   "( %s +o suc b ) = %s" % (PM, PN))
        pmo = c2.st("syl2anc", [sP2, mo, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, M, PM))], "%s e. _om" % PM)
        SRT = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)
        srt = c2.st("3jca", [L(sS, "S e. %s" % D1), L(r0, "%s e. %s" % (R0, D2)), L(sT, "T e. %s" % D3)], SRT)
        SH = "( w e. _om |-> ( X ` ( suc b +o w ) ) )"
        DMM = DM(C0, PM)
        HPT = "( ( %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) /\\ ( X e. %s /\\ ( b e. _om /\\ %s e. _om ) /\\ ( b +o suc %s ) = %s ) )" % (SRT, C0, PN, KPS(C0, PN), XTl(C0, PN, R0, "S", "T"), PM, PM, PN)
        hpt = c2.st("jca", [c2.st("jca", [srt, c2.st("3jca", [L(sC, "%s e. KEx" % C0), L(pn, "%s e. _om" % PN), L(kpC, KPS(C0, PN))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (C0, PN, KPS(C0, PN)))],
                                      "( %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (SRT, C0, PN, KPS(C0, PN))),
                            c2.st("3jca", [L(xX, "X e. %s" % XTl(C0, PN, R0, "S", "T")), c2.st("jca", [bo, pmo], "( b e. _om /\\ %s e. _om )" % PM), n1],
                                  "( X e. %s /\\ ( b e. _om /\\ %s e. _om ) /\\ ( b +o suc %s ) = %s )" % (XTl(C0, PN, R0, "S", "T"), PM, PM, PN))], HPT)
        VAL = "( ( KI ` %s ) ` <. S , <. %s , T >. >. )" % (DMM, SH)
        pt = c2.st("syl", [hpt, p.st("kxtpt", [], "( %s -> ( X ` b ) e. ( %s i^i LW ) )" % (HPT, VAL))], "( X ` b ) e. ( %s i^i LW )" % VAL)
        xb = c2.st("elin1d", [pt], "( X ` b ) e. %s" % VAL)
        PMS = "( %s +o suc b )" % PM
        n2c = c2.st("eqcomd", [n2], "%s = %s" % (PN, PMS))
        kpS, _ = rw(p, c2, L(kpC, KPS(C0, PN)), KPS(C0, PN), n2c, PN, PMS)
        xS, _ = rw(p, c2, L(xX, "X e. %s" % XTl(C0, PN, R0, "S", "T")), "X e. %s" % XTl(C0, PN, R0, "S", "T"), n2c, PN, PMS)
        sb = c2.st("syl", [bo, p.st("peano2", [], "( b e. _om -> suc b e. _om )")], "suc b e. _om")
        HPX = "( ( %s /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ suc b e. _om ) ) ) /\\ X e. %s )" % (SRT, C0, KPS(C0, PMS), PM, XTl(C0, PMS, R0, "S", "T"))
        hpx = c2.st("jca", [c2.st("jca", [srt, c2.st("jca", [c2.st("jca", [L(sC, "%s e. KEx" % C0), kpS], "( %s e. KEx /\\ %s )" % (C0, KPS(C0, PMS))), c2.st("jca", [pmo, sb], "( %s e. _om /\\ suc b e. _om )" % PM)],
                                                             "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ suc b e. _om ) )" % (C0, KPS(C0, PMS), PM))], "( %s /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ suc b e. _om ) ) )" % (SRT, C0, KPS(C0, PMS), PM)), xS], HPX)
        shx = c2.st("syl", [hpx, p.st("kparxt", [], "( %s -> %s e. %s )" % (HPX, SH, XTl(C0, PM, R0, "S", "T")))], "%s e. %s" % (SH, XTl(C0, PM, R0, "S", "T")))
        UQ = lambda k: "A. x' e. %s ( ( KI ` %s ) ` <. S , <. x' , T >. >. ) C_ 1o" % (XTl(C0, NPk(k), R0, "S", "T"), DM(C0, NPk(k)))
        u1 = rsp_at(p, c2, "k", M, NF, UQ, L(uzb, UZB), mN)
        u2 = rsp_at(p, c2, "x'", SH, XTl(C0, PM, R0, "S", "T"), lambda q: "( ( KI ` %s ) ` <. S , <. %s , T >. >. ) C_ 1o" % (DMM, q), u1, shx)
        x1 = c2.st("sseldd", [u2, xb], "( X ` b ) e. 1o")
        return c2.st("sylib", [x1, p.st("el1o", [], "( ( X ` b ) e. 1o <-> ( X ` b ) = (/) )")], "( X ` b ) = (/)")
    ral_intro(p, c, "j", "b", NF, lambda j: "( X ` %s ) = (/)" % j, pj)
    p.done()


UBH0 = "A. k e. %s E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (NF, k21a.JF("(/)", "k", "v"), k21a.LEv("v"))
KUBZ_H = (("T KMod F", ("%s e. KEx" % C0, "%s e. _om" % Pp, "%s e. _om" % NF)), (KPS(C0, NPk(NF)), UBH0))
KUBZ = "A. s e. %s %s" % (D1, UZf("s", "T"))


def gen_kubz():
    p = P("kubz", "Field types derivably of universe levels that are below the former's sort at every level valuation have values that are subsets of ` 1o ` where that sort is zero.")
    c = Ctx(p, KUBZ_H)
    g = c.get
    tm, sC, sP, sN, kpC, ubh = [g(x) for x in k57a.leaves_of(KUBZ_H)]
    tD = c.st("syl", [tm, p.st("kmodd3", [], "( T KMod F -> T e. %s )" % D3)], "T e. %s" % D3)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    ZS = "e'"

    def p_s(c2):
        ch2 = [c.H, c2.H]
        eD = c2.get("%s e. %s" % (ZS, D1))
        c3 = Ctx(p, (c2.t, "%s = (/)" % EVs(ZS)))
        ch3 = ch2 + [c3.H]
        e3 = up(p, eD, "%s e. %s" % (ZS, D1), [c2.H, c3.H])
        z3 = c3.get("%s = (/)" % EVs(ZS))

        def p_k(c4):
            ch4 = ch3 + [c4.H]
            L4 = lambda lab, st: up(p, lab, st, ch4)
            wN = c4.get("w' e. %s" % NF)
            wo = c4.st("syl2anc", [wN, L4(sN, "%s e. _om" % NF), p.st("elnn", [], "( ( w' e. %s /\\ %s e. _om ) -> w' e. _om )" % (NF, NF))], "w' e. _om")
            npw = c4.st("syl2anc", [L4(sP, "%s e. _om" % Pp), wo, p.st("nnacl", [], "( ( %s e. _om /\\ w' e. _om ) -> %s e. _om )" % (Pp, NPk("w'")))], "%s e. _om" % NPk("w'"))
            on = c4.st("syl", [L4(sN, "%s e. _om" % NF), p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NF, NF))], "Ord %s" % NF)
            wss = c4.st("syl2anc", [on, wN, p.st("ordelss", [], "( ( Ord %s /\\ w' e. %s ) -> w' C_ %s )" % (NF, NF, NF))], "w' C_ %s" % NF)
            ws2 = c4.st("mpbid", [wss, c4.st("syl3anc", [wo, L4(sN, "%s e. _om" % NF), L4(sP, "%s e. _om" % Pp),
                                                          p.st("nnaword", [], "( ( w' e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( w' C_ %s <-> %s C_ %s ) )" % (NF, Pp, NF, NPk("w'"), NPk(NF)))],
                                             "( w' C_ %s <-> %s C_ %s )" % (NF, NPk("w'"), NPk(NF)))], "%s C_ %s" % (NPk("w'"), NPk(NF)))
            kpw = c4.st("mpd", [L4(kpC, KPS(C0, NPk(NF))), c4.st("syl", [ws2, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (NPk("w'"), NPk(NF), KPS(C0, NPk(NF)), KPS(C0, NPk("w'"))))],
                                                                  "( %s -> %s )" % (KPS(C0, NPk(NF)), KPS(C0, NPk("w'"))))], KPS(C0, NPk("w'")))
            XC = XTl(C0, NPk("w'"), R0, ZS, "T")
            DMx = DM(C0, NPk("w'"))

            def p_q(c5):
                ch5 = ch4 + [c5.H]
                L5 = lambda lab, st: up(p, lab, st, [c4.H, c5.H])
                qC = c5.get("q e. %s" % XC)
                SRT = "( ( %s e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (ZS, D1, R0, D2, D3, C0, NPk("w'"), KPS(C0, NPk("w'")))
                srt = c5.st("jca", [c5.st("3jca", [up(p, e3, "%s e. %s" % (ZS, D1), [c3.H, c4.H, c5.H]), up(p, r0, "%s e. %s" % (R0, D2), ch5), up(p, tD, "T e. %s" % D3, ch5)],
                                          "( %s e. %s /\\ %s e. %s /\\ T e. %s )" % (ZS, D1, R0, D2, D3)),
                                    c5.st("3jca", [up(p, sC, "%s e. KEx" % C0, ch5), L5(npw, "%s e. _om" % NPk("w'")), L5(kpw, KPS(C0, NPk("w'")))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (C0, NPk("w'"), KPS(C0, NPk("w'"))))], SRT)
                qD = c5.st("simpld", [c5.st("syl2anc", [srt, qC, p.st("kxtshr", [], "( ( %s /\\ q e. %s ) -> ( q e. %s /\\ A. v e. _om ( q ` ( %s +o v ) ) = ( %s ` v ) ) )" % (SRT, XC, D2, NPk("w'"), R0))],
                                                    "( q e. %s /\\ A. v e. _om ( q ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NPk("w'"), R0))], "q e. %s" % D2)
                ub = rsp_at(p, c5, "k", "w'", NF, lambda k: "E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (k21a.JF("(/)", k, "v"), k21a.LEv("v")), up(p, ubh, UBH0, ch5), L5(wN, "w' e. %s" % NF))
                CJ = lambda v: "( %s e. ( KDer ` F ) /\\ %s )" % (k21a.JF("(/)", "w'", v), k21a.LEv(v))
                ub2 = c5.st("sylib", [ub, p.st("cbvrexvw", [p.st("!cong", [], "( v = y' -> ( %s <-> %s ) )" % (CJ("v"), CJ("y'")))], "( E. v e. ( KLv ` _om ) %s <-> E. y' e. ( KLv ` _om ) %s )" % (CJ("v"), CJ("y'")))],
                            "E. y' e. ( KLv ` _om ) %s" % CJ("y'"))
                c7 = Ctx(p, (c5.t, "y' e. ( KLv ` _om )"))
                c8 = Ctx(p, (c7.t, CJ("y'")))
                ch8 = [c5.H, c7.H, c8.H]
                L8 = lambda lab, st: up(p, lab, st, ch8)
                jd = c8.st("simpld", [c8.get(CJ("y'"))], "%s e. ( KDer ` F )" % k21a.JF("(/)", "w'", "y'"))
                le = c8.st("simprd", [c8.get(CJ("y'"))], k21a.LEv("y'"))
                SRT1 = "<. 1o , y' >."
                H = tinst(k21a.KDERXT_H, {"E": C0, "N": NPk("w'"), "X": DMx, "A": SRT1, "S": ZS, "R": R0})
                e8 = up(p, e3, "%s e. %s" % (ZS, D1), [c3.H, c4.H, c5.H, c7.H, c8.H])
                f = {H[1][0]: jd, "%s e. _V" % DMx: c8.st("a1i", [p.st("fvex", [], "%s e. _V" % DMx)], "%s e. _V" % DMx), "%s e. _V" % SRT1: c8.st("a1i", [p.st("opex", [], "%s e. _V" % SRT1)], "%s e. _V" % SRT1),
                     "%s e. %s" % (R0, D2): up(p, r0, "%s e. %s" % (R0, D2), ch5 + [c7.H, c8.H]), "%s e. KEx" % C0: up(p, sC, "%s e. KEx" % C0, ch5 + [c7.H, c8.H]),
                     "%s e. _om" % NPk("w'"): up(p, npw, "%s e. _om" % NPk("w'"), [c4.H, c5.H, c7.H, c8.H]), KPS(C0, NPk("w'")): up(p, kpw, KPS(C0, NPk("w'")), [c4.H, c5.H, c7.H, c8.H]),
                     "T KMod F": up(p, tm, "T KMod F", ch5 + [c7.H, c8.H]), "%s e. %s" % (ZS, D1): e8}
                PHq = lambda q: "%s e. %s" % (k21a.KIv(DMx, ZS, q, "T"), k21a.KIv(SRT1, ZS, q, "T"))
                kd = apply(p, c8, "kderxt", H, "A. q e. %s %s" % (XC, PHq("q")), f)
                kq = c8.st("mpd", [L8(qC, "q e. %s" % XC), c8.st("syl", [kd, p.st("rsp", [], "( A. q e. %s %s -> ( q e. %s -> %s ) )" % (XC, PHq("q"), XC, PHq("q")))], "( q e. %s -> %s )" % (XC, PHq("q")))], PHq("q"))
                EVy = "( ( KEv ` y' ) ` %s )" % ZS
                t8 = up(p, tD, "T e. %s" % D3, ch5 + [c7.H, c8.H])
                ks = c8.st("syl3anc", [e8, L8(qD, "q e. %s" % D2), t8, p.st("kist", [p.st("vex", [], "y' e. _V")], "( ( %s e. %s /\\ q e. %s /\\ T e. %s ) -> %s = ( LSort ` %s ) )" % (ZS, D1, D2, D3, k21a.KIv(SRT1, ZS, "q", "T"), EVy))],
                           "%s = ( LSort ` %s )" % (k21a.KIv(SRT1, ZS, "q", "T"), EVy))
                m1 = c8.st("eleqtrd", [kq, ks], "%s e. ( LSort ` %s )" % (k21a.KIv(DMx, ZS, "q", "T"), EVy))
                l1 = rsp_at(p, c8, "s", ZS, D1, lambda s_: "( ( KEv ` y' ) ` %s ) C_ %s" % (s_, EVs(s_)), le, e8)
                z8 = up(p, z3, "%s = (/)" % EVs(ZS), [c3.H, c4.H, c5.H, c7.H, c8.H])
                l0 = c8.st("sseqtrd", [l1, z8], "%s C_ (/)" % EVy)
                l00 = c8.st("syl", [l0, p.st("ss0", [], "( %s C_ (/) -> %s = (/) )" % (EVy, EVy))], "%s = (/)" % EVy)
                ls = c8.st("eqtrd", [c8.st("fveq2d", [l00], "( LSort ` %s ) = ( LSort ` (/) )" % EVy), c8.st("a1i", [p.st("lsort0", [], "( LSort ` (/) ) = 2o")], "( LSort ` (/) ) = 2o")], "( LSort ` %s ) = 2o" % EVy)
                VQ = k21a.KIv(DMx, ZS, "q", "T")
                m2 = c8.st("eleqtrd", [m1, ls], "%s e. 2o" % VQ)
                m3 = c8.st("eleqtrd", [m2, c8.st("a1i", [p.st("df-2o", [], "2o = suc 1o")], "2o = suc 1o")], "%s e. suc 1o" % VQ)
                vo = c8.st("syl2anc", [c8.st("a1i", [p.st("2on", [], "2o e. On")], "2o e. On"), m2, p.st("onelon", [], "( ( 2o e. On /\\ %s e. 2o ) -> %s e. On )" % (VQ, VQ))], "%s e. On" % VQ)
                os_ = c8.st("syl2anc", [vo, c8.st("a1i", [p.st("1on", [], "1o e. On")], "1o e. On"), p.st("onsssuc", [], "( ( %s e. On /\\ 1o e. On ) -> ( %s C_ 1o <-> %s e. suc 1o ) )" % (VQ, VQ, VQ))],
                            "( %s C_ 1o <-> %s e. suc 1o )" % (VQ, VQ))
                res = c8.st("mpbird", [m3, os_], "%s C_ 1o" % VQ)
                rx = p.st("rexlimdva", [p.st("ex", [res], "( %s -> ( %s -> %s C_ 1o ) )" % (c7.H, CJ("y'"), VQ))], "( %s -> ( E. y' e. ( KLv ` _om ) %s -> %s C_ 1o ) )" % (c5.H, CJ("y'"), VQ))
                return c5.st("mpd", [ub2, rx], "%s C_ 1o" % VQ)
            return ral_intro(p, c4, "x'", "q", XC, lambda q: "( ( KI ` %s ) ` <. %s , <. %s , T >. >. ) C_ 1o" % (DMx, ZS, q), p_q)
        BK = lambda k: "A. x' e. %s ( ( KI ` %s ) ` <. %s , <. x' , T >. >. ) C_ 1o" % (XTl(C0, NPk(k), R0, ZS, "T"), DM(C0, NPk(k)), ZS)
        ak = ral_intro(p, c3, "k", "w'", NF, BK, p_k)
        return p.st("ex", [ak], "( %s -> ( %s = (/) -> A. k e. %s %s ) )" % (c2.H, EVs(ZS), NF, BK("k")))
    ral_intro(p, c, "s", ZS, D1, lambda s_: UZf(s_, "T"), p_s)
    p.done()


if __name__ == "__main__":
    gen_knna3()
    gen_kstz()
    gen_kubz()
    open("k57d.msrc", "w").write("\n".join(kh.L) + "\n")
