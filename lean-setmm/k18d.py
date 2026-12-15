#!/usr/bin/env python3
"""Step 4a (k18, fourth part): the hypothesis IXH of kiota (the indices and
parameters of constructor ` J ` 's result type give a valuation reached
through the type's telescope) from the typing of the result type's
arguments, as kvctyp assumes it ( kixh , through kity ); kiota at every
tail under that typing ( kiotat ).  Writes k18d.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import KPS, trep, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM
from k16b import HD_t, GC, GCo, Cs, Fs, Ks, Bs, Pp, Qq, Mm, As, NN
from k16c import KIl, XTl
from k16d import elnn_l, sgp_d1, xtshr_g, sh_at, fvmpt_at, SGp
from k15b import R0
from k17c import IXH, ZIh, KIOTA_H, SEMH, UR
from k17a import J, fJ, NJc
from k18b import CLH
from k18c import KIOTAF, KIOTAF_H
from karith import Arith

BJ = Bs(J)
GH = ("G e. _V", "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( G ` k ) )" % (NN, NN, NN, BJ),
      "A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( %s +o w ) >." % (Pp, BJ, Qq, fJ))
XC = XTl(Cs(J), NJc, R0, SGp, "T")
TYq = lambda q: "A. k e. %s ( ( KI ` ( G ` k ) ) ` <. %s , <. %s , T >. >. ) e. ( ( KI ` ( 1st ` ( 2nd ` ( <. %s , G >. KTy k ) ) ) ) ` <. %s , <. %s , T >. >. )" % (NN, SGp, q, As, SGp, q)
TY = ("A. k e. %s ( G ` k ) e. KEx" % NN, "A. q e. %s %s" % (XC, TYq("q")))
KIXH_H = ((HD_t, ("J e. %s" % Mm, CL(As, "(/)"))), (GH, TY))
ARGS = lambda h: "( k e. _om |-> if ( ( G ` k ) e. KEx , ( ( KI ` ( G ` k ) ) ` <. %s , <. %s , T >. >. ) , (/) ) )" % (SGp, h)
KPV = lambda h: "( KPv ` <. %s , <. %s , %s >. >. )" % (R0, ARGS(h), NN)
ZB = lambda h, x: "if ( %s e. %s , %s , ( %s ` ( %s +o ( KSb ` <. %s , %s >. ) ) ) )" % (x, Qq, KIl("( %s KAg %s )" % (BJ, x), h, SGp, "T"), h, fJ, x, Qq)


def lift(p, lab, st, frm, to):
    """lift ( frm.H -> st ) to ( to.H -> st ); to extends frm by left-nested conjuncts"""
    lst, t = [], to.t
    while t != frm.t:
        lst.append(tstr(t))
        t = t[0]
    return up(p, lab, st, [frm.H] + list(reversed(lst)))


def gen_kixh():
    p = P("kixh", "If the arguments of constructor ` J ` 's result type are typed in the instantiated binder domains of the type (the hypothesis of kvctyp, at the levels instantiated by the declaration's level parameters), then the indices and parameters of the result type give, at every valuation reached through the constructor's binders, a valuation reached through the type's telescope (the hypothesis IXH of kiota).")
    c = Ctx(p, KIXH_H)
    g = c.get
    sS, sT, sP, sQ, sM, sA, kpA, gc, jM, clA = [g(x) for x in ("S e. %s" % D1, "T e. %s" % D3, "%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. _om" % Mm, "%s e. KEx" % As, KPS(As, NN), GC, "J e. %s" % Mm, CL(As, "(/)"))]
    gcj = rsp_at(p, c, "j'", J, Mm, GCo, gc, jM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (Qq, BJ)))
    kpC = c.st("simp2d", [g2], KPS(Cs(J), NJc))
    sgd = sgp_d1(p, c, sS)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    base = {Pp: (sP, "%s e. _om" % Pp), Qq: (sQ, "%s e. _om" % Qq), fJ: (sF, "%s e. _om" % fJ)}

    def arith(cx, extra=()):
        labs = {k: lift(p, v[0], v[1], c, cx) for k, v in base.items()}
        labs.update(dict(extra))
        return Arith(p, cx, labs)

    YA = XTl(As, NN, R0, SGp, "T")
    Z_ = ZIh("h")
    assert Z_ == "( a' e. _om |-> %s )" % ZB("h", "a'")
    PT = lambda x: "( %s ` %s ) = ( %s ` %s )" % (Z_, x, KPV("h"), x)
    IBJ = lambda x: KIl("( %s KAg %s )" % (BJ, x), "h", SGp, "T")
    SRT = "( %s e. %s /\\ h e. %s /\\ T e. %s )" % (SGp, D1, D2, D3)

    def prove_h(c2):
        L2 = lambda lab, st: lift(p, lab, st, c, c2)
        hX = c2.get("h e. %s" % XC)
        A = arith(c2)
        kNJ, kNN = A.mem(NJc), A.mem(NN)
        sgd2, sT2, r02 = L2(sgd, "%s e. %s" % (SGp, D1)), c2.get("T e. %s" % D3), L2(r0, "%s e. %s" % (R0, D2))
        sh = xtshr_g(p, c2, Cs(J), L2(sC, "%s e. KEx" % Cs(J)), NJc, kNJ, L2(kpC, KPS(Cs(J), NJc)), R0, r02, "h", hX, SGp, sgd2, "T", sT2)
        SH = "( h e. %s /\\ A. v e. _om ( h ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NJc, R0)
        hD = c2.st("simpld", [sh], "h e. %s" % D2)
        tyh = rsp_at(p, c2, "q", "h", XC, TYq, c2.get(TY[1]), hX)
        srt = c2.st("3jca", [sgd2, hD, sT2], SRT)
        K1 = "( %s /\\ ( %s e. %s /\\ G e. _V ) )" % (SRT, R0, D2)
        K2 = "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s ) /\\ %s )" % (As, CL(As, "(/)"), NN, KPS(As, NN), TY[0])
        KH = "( ( %s /\\ %s ) /\\ %s )" % (K1, K2, TYq("h"))
        k1 = c2.st("jca", [srt, c2.st("jca", [r02, c2.get(GH[0])], "( %s e. %s /\\ G e. _V )" % (R0, D2))], K1)
        k2 = c2.st("3jca", [c2.st("jca", [c2.get("%s e. KEx" % As), c2.get(CL(As, "(/)"))], "( %s e. KEx /\\ %s )" % (As, CL(As, "(/)"))),
                            c2.st("jca", [kNN, c2.get(KPS(As, NN))], "( %s e. _om /\\ %s )" % (NN, KPS(As, NN))), c2.get(TY[0])], K2)
        kh_ = c2.st("jca", [c2.st("jca", [k1, k2], "( %s /\\ %s )" % (K1, K2)), tyh], KH)
        ky = c2.st("syl", [kh_, p.st("kity", [], "( %s -> %s e. %s )" % (KH, KPV("h"), YA))], "%s e. %s" % (KPV("h"), YA))
        # ZIh(h) = KPV(h), pointwise
        zv = p.st("ifex", [p.st("fvex", [], "%s e. _V" % KIl("( %s KAg a' )" % BJ, "h", SGp, "T")), p.st("fvex", [], "( h ` ( %s +o ( KSb ` <. a' , %s >. ) ) ) e. _V" % (fJ, Qq))], "%s e. _V" % ZB("h", "a'"))
        fnZ = c2.st("a1i", [p.st("fnmpti", [zv, p.st("eqid", [], "%s = %s" % (Z_, Z_))], "%s Fn _om" % Z_)], "%s Fn _om" % Z_)
        aD = c2.st("syl2anc", [srt, c2.get(GH[0]), p.st("kvvd2", [], "( ( %s /\\ G e. _V ) -> %s e. %s )" % (SRT, ARGS("h"), D2))], "%s e. %s" % (ARGS("h"), D2))
        kpc = c2.st("syl3anc", [r02, aD, kNN, p.st("kppcl", [], "( ( %s e. %s /\\ %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (R0, D2, ARGS("h"), D2, NN, KPV("h"), D2))], "%s e. %s" % (KPV("h"), D2))
        fnK = c2.st("syl", [c2.st("syl", [kpc, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (KPV("h"), D2, KPV("h")))], "%s : _om --> LW" % KPV("h")),
                            p.st("ffn", [], "( %s : _om --> LW -> %s Fn _om )" % (KPV("h"), KPV("h")))], "%s Fn _om" % KPV("h"))

        def prove_pt(c3):
            L3 = lambda lab, st: lift(p, lab, st, c2, c3)
            bo = c3.get("b' e. _om")
            fz = fvmpt_at(p, c3, "a'", Z_, lambda x: ZB("h", x), "b'", bo, p.st("ifex", [p.st("fvex", [], "%s e. _V" % IBJ("b'")), p.st("fvex", [], "( h ` ( %s +o ( KSb ` <. b' , %s >. ) ) ) e. _V" % (fJ, Qq))], "%s e. _V" % ZB("h", "b'")))
            FZ = "( %s ` b' ) = %s" % (Z_, ZB("h", "b'"))
            A3 = arith(c3, [("b'", bo)])
            kNN3, kQ3 = A3.mem(NN), A3.mem(Qq)
            aD3, r03, srt3 = L3(aD, "%s e. %s" % (ARGS("h"), D2)), L3(r02, "%s e. %s" % (R0, D2)), L3(srt, SRT)

            def notin(cx, X, Xl, nl):
                """( cx.H -> X C_ b' ) from ( cx.H -> -. b' e. X )"""
                bx = cx.get("b' e. _om")
                return cx.st("mpbird", [nl, cx.st("syl2anc", [cx.st("syl", [Xl, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (X, X))], "%s e. On" % X), cx.st("syl", [bx, p.st("nnon", [], "( b' e. _om -> b' e. On )")], "b' e. On"),
                                                             p.st("ontri1", [], "( ( %s e. On /\\ b' e. On ) -> ( %s C_ b' <-> -. b' e. %s ) )" % (X, X, X))], "( %s C_ b' <-> -. b' e. %s )" % (X, X))], "%s C_ b'" % X)

            def wex(cx, X, Xl, ssl):
                bx = cx.get("b' e. _om")
                return cx.st("mpbid", [ssl, cx.st("syl2anc", [Xl, bx, p.st("nnawordex", [], "( ( %s e. _om /\\ b' e. _om ) -> ( %s C_ b' <-> E. d' e. _om ( %s +o d' ) = b' ) )" % (X, X, X))], "( %s C_ b' <-> E. d' e. _om ( %s +o d' ) = b' )" % (X, X))],
                             "E. d' e. _om ( %s +o d' ) = b'" % X)

            # ---- b' e. NN
            c4 = Ctx(p, (c3.t, "b' e. %s" % NN))
            bN4 = c4.get("b' e. %s" % NN)
            ex = c4.st("syl2anc", [lift(p, kNN3, "%s e. _om" % NN, c3, c4), bN4, p.st("nnsubsuc", [], "( ( %s e. _om /\\ b' e. %s ) -> E. j e. %s ( b' +o suc j ) = %s )" % (NN, NN, NN, NN))],
                       "E. j e. %s ( b' +o suc j ) = %s" % (NN, NN))
            c5 = Ctx(p, ((c4.t, "j e. %s" % NN), "( b' +o suc j ) = %s" % NN))
            L5 = lambda lab, st: lift(p, lab, st, c3, c5)
            jN, ej = c5.get("j e. %s" % NN), c5.get("( b' +o suc j ) = %s" % NN)
            kNN5 = L5(kNN3, "%s e. _om" % NN)
            jo = elnn_l(p, c5, "j", jN, NN, kNN5)
            pa = c5.st("syl3anc", [c5.st("jca", [L5(r03, "%s e. %s" % (R0, D2)), L5(aD3, "%s e. %s" % (ARGS("h"), D2))], "( %s e. %s /\\ %s e. %s )" % (R0, D2, ARGS("h"), D2)),
                                   c5.st("3jca", [kNN5, c5.get("b' e. _om"), jo], "( %s e. _om /\\ b' e. _om /\\ j e. _om )" % NN), ej,
                                   p.st("kppat", [], "( ( ( %s e. %s /\\ %s e. %s ) /\\ ( %s e. _om /\\ b' e. _om /\\ j e. _om ) /\\ ( b' +o suc j ) = %s ) -> ( %s ` b' ) = ( %s ` j ) )" % (R0, D2, ARGS("h"), D2, NN, NN, KPV("h"), ARGS("h")))],
                       "( %s ` b' ) = ( %s ` j )" % (KPV("h"), ARGS("h")))
            AB = lambda k: "if ( ( G ` %s ) e. KEx , ( ( KI ` ( G ` %s ) ) ` <. %s , <. h , T >. >. ) , (/) )" % (k, k, SGp)
            KG = "( ( KI ` ( G ` j ) ) ` <. %s , <. h , T >. >. )" % SGp
            aj = fvmpt_at(p, c5, "k", ARGS("h"), AB, "j", jo, p.st("ifex", [p.st("fvex", [], "%s e. _V" % KG), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % AB("j")))
            gK = rsp_at(p, c5, "k", "j", NN, lambda k: "( G ` %s ) e. KEx" % k, c5.get(TY[0]), jN)
            it = c5.st("syl", [gK, p.st("iftrue", [], "( ( G ` j ) e. KEx -> %s = %s )" % (AB("j"), KG))], "%s = %s" % (AB("j"), KG))
            gq0 = rsp_at(p, c5, "o", "b'", NN, lambda o: "A. k e. %s ( ( %s +o suc k ) = %s -> ( %s KAg %s ) = ( G ` k ) )" % (NN, o, NN, BJ, o), c5.get(GH[1]), c5.get("b' e. %s" % NN))
            gq1 = rsp_at(p, c5, "k", "j", NN, lambda k: "( ( b' +o suc %s ) = %s -> ( %s KAg b' ) = ( G ` %s ) )" % (k, NN, BJ, k), gq0, jN)
            gq = c5.st("mpd", [ej, gq1], "( %s KAg b' ) = ( G ` j )" % BJ)
            ig = c5.st("fveq1d", [c5.st("fveq2d", [gq], "( KI ` ( %s KAg b' ) ) = ( KI ` ( G ` j ) )" % BJ)], "%s = %s" % (IBJ("b'"), KG))
            R5 = c5.st("eqtr4d", [c5.st("eqtrd", [pa, c5.st("eqtrd", [aj, it], "( %s ` j ) = %s" % (ARGS("h"), KG))], "( %s ` b' ) = %s" % (KPV("h"), KG)), ig], "( %s ` b' ) = %s" % (KPV("h"), IBJ("b'")))
            # the left side, by cases on b' e. Q
            c6 = Ctx(p, (c5.t, "b' e. %s" % Qq))
            l6 = c6.st("syl", [c6.get("b' e. %s" % Qq), p.st("iftrue", [], "( b' e. %s -> %s = %s )" % (Qq, ZB("h", "b'"), IBJ("b'")))], "%s = %s" % (ZB("h", "b'"), IBJ("b'")))
            c7 = Ctx(p, (c5.t, "-. b' e. %s" % Qq))
            nb = c7.get("-. b' e. %s" % Qq)
            qo7 = lift(p, kQ3, "%s e. _om" % Qq, c3, c7)
            ex7 = wex(c7, Qq, qo7, notin(c7, Qq, qo7, nb))
            c8 = Ctx(p, ((c7.t, "d' e. _om"), "( %s +o d' ) = b'" % Qq))
            do, ed = c8.get("d' e. _om"), c8.get("( %s +o d' ) = b'" % Qq)
            A8 = arith(c8, [("d'", do)])
            qdN, _ = rw(p, c8, c8.get("b' e. %s" % NN), "b' e. %s" % NN, c8.st("eqcomd", [ed], "b' = ( %s +o d' )" % Qq), "b'", "( %s +o d' )" % Qq)
            QP = "( %s +o %s )" % (Qq, Pp)
            qdQ, _ = rw(p, c8, qdN, "( %s +o d' ) e. %s" % (Qq, NN), A8.eq(NN, QP), NN, QP)
            dP = c8.st("mpbird", [qdQ, c8.st("syl3anc", [do, A8.mem(Pp), A8.mem(Qq), p.st("nnaord", [], "( ( d' e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( d' e. %s <-> ( %s +o d' ) e. %s ) )" % (Pp, Qq, Pp, Qq, QP))],
                                                          "( d' e. %s <-> ( %s +o d' ) e. %s )" % (Pp, Qq, QP))], "d' e. %s" % Pp)
            ks0 = c8.st("syl2anc", [A8.mem(Qq), do, p.st("ksbadd", [], "( ( %s e. _om /\\ d' e. _om ) -> ( KSb ` <. ( %s +o d' ) , %s >. ) = d' )" % (Qq, Qq, Qq))], "( KSb ` <. ( %s +o d' ) , %s >. ) = d'" % (Qq, Qq))
            ks1 = c8.st("syl", [ed, p.st("!cong", [], "( ( %s +o d' ) = b' -> ( KSb ` <. ( %s +o d' ) , %s >. ) = ( KSb ` <. b' , %s >. ) )" % (Qq, Qq, Qq, Qq))], "( KSb ` <. ( %s +o d' ) , %s >. ) = ( KSb ` <. b' , %s >. )" % (Qq, Qq, Qq))
            ks = c8.st("eqtr3d", [ks1, ks0], "( KSb ` <. b' , %s >. ) = d'" % Qq)
            HB = "( h ` ( %s +o ( KSb ` <. b' , %s >. ) ) )" % (fJ, Qq)
            HD_ = "( h ` ( %s +o d' ) )" % fJ
            l8a = c8.st("syl", [c8.get("-. b' e. %s" % Qq), p.st("iffalse", [], "( -. b' e. %s -> %s = %s )" % (Qq, ZB("h", "b'"), HB))], "%s = %s" % (ZB("h", "b'"), HB))
            l8b = c8.st("fveq2d", [c8.st("oveq2d", [ks], "( %s +o ( KSb ` <. b' , %s >. ) ) = ( %s +o d' )" % (fJ, Qq, fJ))], "%s = %s" % (HB, HD_))
            gb = rsp_at(p, c8, "w", "d'", Pp, lambda w: "( %s KAg ( %s +o %s ) ) = <. (/) , ( %s +o %s ) >." % (BJ, Qq, w, fJ, w), c8.get(GH[2]), dP)
            gb2, _ = rw(p, c8, gb, "( %s KAg ( %s +o d' ) ) = <. (/) , ( %s +o d' ) >." % (BJ, Qq, fJ), ed, "( %s +o d' )" % Qq, "b'")
            BVD = "<. (/) , ( %s +o d' ) >." % fJ
            iv = c8.st("fveq1d", [c8.st("fveq2d", [gb2], "( KI ` ( %s KAg b' ) ) = ( KI ` %s )" % (BJ, BVD))], "%s = %s" % (IBJ("b'"), KIl(BVD, "h", SGp, "T")))
            kb = c8.st("syl", [lift(p, srt3, SRT, c3, c8), p.st("kibt", [p.st("ovex", [], "( %s +o d' ) e. _V" % fJ)], "( %s -> %s = %s )" % (SRT, KIl(BVD, "h", SGp, "T"), HD_))],
                       "%s = %s" % (KIl(BVD, "h", SGp, "T"), HD_))
            l8 = c8.st("eqtr4d", [c8.st("eqtrd", [l8a, l8b], "%s = %s" % (ZB("h", "b'"), HD_)), c8.st("eqtrd", [iv, kb], "%s = %s" % (IBJ("b'"), HD_))], "%s = %s" % (ZB("h", "b'"), IBJ("b'")))
            r8 = p.st("rexlimdva", [p.st("ex", [l8], "( %s -> ( ( %s +o d' ) = b' -> %s = %s ) )" % (tstr((c7.t, "d' e. _om")), Qq, ZB("h", "b'"), IBJ("b'")))],
                      "( %s -> ( E. d' e. _om ( %s +o d' ) = b' -> %s = %s ) )" % (c7.H, Qq, ZB("h", "b'"), IBJ("b'")))
            l7 = c7.st("mpd", [ex7, r8], "%s = %s" % (ZB("h", "b'"), IBJ("b'")))
            Lz = p.st("pm2.61dan", [l6, l7], "( %s -> %s = %s )" % (c5.H, ZB("h", "b'"), IBJ("b'")))
            e5 = c5.st("eqtr4d", [c5.st("eqtrd", [L5(fz, FZ), Lz], "( %s ` b' ) = %s" % (Z_, IBJ("b'"))), R5], PT("b'"))
            r5 = p.st("rexlimdva", [p.st("ex", [e5], "( %s -> ( ( b' +o suc j ) = %s -> %s ) )" % (tstr((c4.t, "j e. %s" % NN)), NN, PT("b'")))], "( %s -> ( E. j e. %s ( b' +o suc j ) = %s -> %s ) )" % (c4.H, NN, NN, PT("b'")))
            l4 = c4.st("mpd", [ex, r5], PT("b'"))

            # ---- -. b' e. NN
            c9 = Ctx(p, (c3.t, "-. b' e. %s" % NN))
            nN = c9.get("-. b' e. %s" % NN)
            kNN9 = lift(p, kNN3, "%s e. _om" % NN, c3, c9)
            ex9 = wex(c9, NN, kNN9, notin(c9, NN, kNN9, nN))
            c10 = Ctx(p, ((c9.t, "d' e. _om"), "( %s +o d' ) = b'" % NN))
            L10 = lambda lab, st: lift(p, lab, st, c3, c10)
            do, ed = c10.get("d' e. _om"), c10.get("( %s +o d' ) = b'" % NN)
            A10 = arith(c10, [("d'", do)])
            # the right side: KPV at NN + d' is R0 ` d' = (/)
            DZ = "( z e. _om |-> ( %s ` ( %s +o z ) ) )" % (KPV("h"), NN)
            dr = c10.st("syl3anc", [L10(r03, "%s e. %s" % (R0, D2)), L10(aD3, "%s e. %s" % (ARGS("h"), D2)), A10.mem(NN),
                                    p.st("kppdrop", [], "( ( %s e. %s /\\ %s e. %s /\\ %s e. _om ) -> %s = %s )" % (R0, D2, ARGS("h"), D2, NN, DZ, R0))], "%s = %s" % (DZ, R0))
            d1 = fvmpt_at(p, c10, "z", DZ, lambda z: "( %s ` ( %s +o %s ) )" % (KPV("h"), NN, z), "d'", do, p.st("fvex", [], "( %s ` ( %s +o d' ) ) e. _V" % (KPV("h"), NN)))
            d2 = c10.st("fveq1d", [dr], "( %s ` d' ) = ( %s ` d' )" % (DZ, R0))
            d3 = c10.st("syl2anc", [c10.st("a1i", [p.st("0ex", [], "(/) e. _V")], "(/) e. _V"), do, p.st("fvconst2g", [], "( ( (/) e. _V /\\ d' e. _om ) -> ( %s ` d' ) = (/) )" % R0)], "( %s ` d' ) = (/)" % R0)
            rv0 = c10.st("eqtrd", [c10.st("eqtr3d", [d1, d2], "( %s ` ( %s +o d' ) ) = ( %s ` d' )" % (KPV("h"), NN, R0)), d3], "( %s ` ( %s +o d' ) ) = (/)" % (KPV("h"), NN))
            rv = c10.st("eqtr3d", [c10.st("fveq2d", [ed], "( %s ` ( %s +o d' ) ) = ( %s ` b' )" % (KPV("h"), NN, KPV("h"))), rv0], "( %s ` b' ) = (/)" % KPV("h"))
            # the left side: h at its tail
            qN = c10.st("syl2anc", [A10.mem(Qq), A10.mem(Pp), p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))
            nq = c10.st("mtod", [c10.get("-. b' e. %s" % NN), c10.st("sseld", [qN], "( b' e. %s -> b' e. %s )" % (Qq, NN))], "-. b' e. %s" % Qq)
            HB = "( h ` ( %s +o ( KSb ` <. b' , %s >. ) ) )" % (fJ, Qq)
            z1 = c10.st("syl", [nq, p.st("iffalse", [], "( -. b' e. %s -> %s = %s )" % (Qq, ZB("h", "b'"), HB))], "%s = %s" % (ZB("h", "b'"), HB))
            PD = "( %s +o d' )" % Pp
            bq = c10.st("eqtr3d", [ed, A10.eq("( %s +o d' )" % NN, "( %s +o %s )" % (Qq, PD))], "b' = ( %s +o %s )" % (Qq, PD))
            ks0 = c10.st("syl2anc", [A10.mem(Qq), A10.mem(PD), p.st("ksbadd", [], "( ( %s e. _om /\\ %s e. _om ) -> ( KSb ` <. ( %s +o %s ) , %s >. ) = %s )" % (Qq, PD, Qq, PD, Qq, PD))], "( KSb ` <. ( %s +o %s ) , %s >. ) = %s" % (Qq, PD, Qq, PD))
            ks1 = c10.st("syl", [bq, p.st("!cong", [], "( b' = ( %s +o %s ) -> ( KSb ` <. b' , %s >. ) = ( KSb ` <. ( %s +o %s ) , %s >. ) )" % (Qq, PD, Qq, Qq, PD, Qq))], "( KSb ` <. b' , %s >. ) = ( KSb ` <. ( %s +o %s ) , %s >. )" % (Qq, Qq, PD, Qq))
            ks = c10.st("eqtrd", [ks1, ks0], "( KSb ` <. b' , %s >. ) = %s" % (Qq, PD))
            ar = c10.st("eqtrd", [c10.st("oveq2d", [ks], "( %s +o ( KSb ` <. b' , %s >. ) ) = ( %s +o %s )" % (fJ, Qq, fJ, PD)), A10.eq("( %s +o %s )" % (fJ, PD), "( %s +o d' )" % NJc)],
                         "( %s +o ( KSb ` <. b' , %s >. ) ) = ( %s +o d' )" % (fJ, Qq, NJc))
            z2 = c10.st("fveq2d", [ar], "%s = ( h ` ( %s +o d' ) )" % (HB, NJc))
            z3 = sh_at(p, c10, "h", NJc, R0, lift(p, sh, SH, c2, c10), "d'", do)
            lv = c10.st("eqtrd", [c10.st("eqtrd", [c10.st("eqtrd", [z1, z2], "%s = ( h ` ( %s +o d' ) )" % (ZB("h", "b'"), NJc)), z3], "%s = ( %s ` d' )" % (ZB("h", "b'"), R0)), d3], "%s = (/)" % ZB("h", "b'"))
            e10 = c10.st("eqtr4d", [c10.st("eqtrd", [L10(fz, FZ), lv], "( %s ` b' ) = (/)" % Z_), rv], PT("b'"))
            r10 = p.st("rexlimdva", [p.st("ex", [e10], "( %s -> ( ( %s +o d' ) = b' -> %s ) )" % (tstr((c9.t, "d' e. _om")), NN, PT("b'")))], "( %s -> ( E. d' e. _om ( %s +o d' ) = b' -> %s ) )" % (c9.H, NN, PT("b'")))
            l9 = c9.st("mpd", [ex9, r10], PT("b'"))
            return p.st("pm2.61dan", [l4, l9], "( %s -> %s )" % (c3.H, PT("b'")))
        pts = ral_intro(p, c2, "x", "b'", "_om", PT, prove_pt)
        eqf = c2.st("syl2anc", [fnZ, fnK, p.st("eqfnfv", [], "( ( %s Fn _om /\\ %s Fn _om ) -> ( %s = %s <-> A. x e. _om %s ) )" % (Z_, KPV("h"), Z_, KPV("h"), PT("x")))], "( %s = %s <-> A. x e. _om %s )" % (Z_, KPV("h"), PT("x")))
        zk = c2.st("mpbird", [pts, eqf], "%s = %s" % (Z_, KPV("h")))
        return c2.st("eqeltrd", [zk, ky], "%s e. %s" % (Z_, YA))
    ral_intro(p, c, "h", "h", XC, lambda h: "%s e. %s" % (ZIh(h), YA), prove_h)
    p.done()


# ------------------------------------------------------------------ kiotat
KIOTAT_H = ((KIOTA_H[0], KIOTA_H[1], (KIOTA_H[2][0], KIOTA_H[2][1], (GH, TY))), CLH)
assert KIOTA_H[2][2] == IXH


def gen_kiotat():
    p = P("kiotat", "Rule ` J ` of the recursor named ` R ` holds in the model at every tail, given closed declaration types, the hypotheses of kvrtyp and the typing of the arguments of constructor ` J ` 's result type (as kvctyp assumes it, at the instantiated levels).")
    c = Ctx(p, KIOTAT_H)
    g = c.get
    XH = ((HD_t, ("J e. %s" % Mm, CL(As, "(/)"))), (GH, TY))
    xh = c.st("jca", [c.st("jca", [g(tstr(HD_t)), c.st("jca", [g("J e. %s" % Mm), g(CL(As, "(/)"))], "( J e. %s /\\ %s )" % (Mm, CL(As, "(/)")))], tstr(XH[0])),
                      g(tstr(XH[1]))], tstr(XH))
    assert XH == KIXH_H
    ix = c.st("syl", [xh, p.st("kixh", [], "( %s -> %s )" % (tstr(KIXH_H), IXH))], IXH)
    k3 = c.st("3jca", [g(KIOTA_H[2][0]), g(tstr(KIOTA_H[2][1])), ix], tstr(KIOTA_H[2]))
    kh_ = c.st("3jca", [g(tstr(KIOTA_H[0])), g(tstr(KIOTA_H[1])), k3], tstr(KIOTA_H))
    kf = c.st("jca", [kh_, g(tstr(CLH))], tstr(KIOTAF_H))
    c.st("syl", [kf, p.st("kiotaf", [], "( %s -> %s )" % (tstr(KIOTAF_H), KIOTAF))], KIOTAF)
    p.done()


if __name__ == "__main__":
    gen_kixh()
    gen_kiotat()
    open("k18d.msrc", "w").write("\n".join(kh.L) + "\n")
