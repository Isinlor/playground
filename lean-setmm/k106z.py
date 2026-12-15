#!/usr/bin/env python3
"""v3 (k106, twenty-sixth part): kxtrlp, k78c's ` kxtrl ` for fields that refer
to the parameters.  When the first ` F ` binder types of ` A ` and of ` E `
are the fields of ` C ` lifted over ` K ` and over ` L ` binders, and the
two bases agree past the lifts ( ` R ` past ` K ` is ` Q ` past ` L ` : the
parameters' valuation), a valuation reached through ` A ` 's first ` F `
binders from ` R ` gives, rebased onto ` Q ` , one reached through ` E ` 's
from ` Q ` ( ` kxtcnvr ` with the identity conversion; ` kdmliftv ` ; the
unlifted prefixes are equal: they agree below the field, and past it both
are the common tail).  Writes k106z.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, up, rw, eq_sub
from k13c import rsp_at, ral_intro
from karith import Arith
from k16a import DM, LIFT
from k63a import D1, D2, D3, CV
from k64b import RB, KXTCNVR_H, KXTCNVR_C
del kh.L[:]

om = lambda x: "%s e. _om" % x
XT = lambda e, r: "( ( KXt ` %s ) ` <. F , <. s , <. %s , U >. >. >. )" % (e, r)
KIs = lambda e, r: "( ( KI ` %s ) ` <. s , <. %s , U >. >. )" % (e, r)
GI = "( l0 e. _om |-> ( y0 e. LW |-> y0 ) )"
RQA = "A. w e. _om ( R ` ( K +o w ) ) = ( Q ` ( L +o w ) )"
DMA = "A. k e. F %s = %s" % (DM("A", "k"), DM(LIFT("C", "K", "(/)"), "k"))
DME = "A. k e. F %s = %s" % (DM("E", "k"), DM(LIFT("C", "L", "(/)"), "k"))
KXTRL_H = ((("s e. %s" % D1, "U e. %s" % D3, "R e. %s" % D2), ("Q e. %s" % D2, "F e. _om", "Z e. %s" % XT("A", "R"))),
           (("A e. KEx", KPS("A", "F"), DMA), ("E e. KEx", KPS("E", "F"), DME), (("C e. KEx", KPS("C", "F"), RQA), ("K e. _om", "L e. _om"))))
KXTRL_C = "%s e. %s" % (RB("Z", "F", "Q"), XT("E", "Q"))


def gen_kxtrlp():
    p = P("kxtrlp", "A valuation of a constructor's fields lifted over ` K ` binders, rebased onto ` Q ` , is a valuation of its fields lifted over ` L ` binders from ` Q ` : the fields' domains are "
          "closed at their positions.  v3: the bases agree past the lifts.")
    c = Ctx(p, KXTRL_H)
    g = c.get
    L_ = lambda ch: (lambda lab, st: up(p, lab, st, ch))
    sS, sU, rD, qD, fO, zX = g("s e. %s" % D1), g("U e. %s" % D3), g("R e. %s" % D2), g("Q e. %s" % D2), g("F e. _om"), g("Z e. %s" % XT("A", "R"))
    aK, kpA, eK, kpE, cK, kpC = g("A e. KEx"), g(KPS("A", "F")), g("E e. KEx"), g(KPS("E", "F")), g("C e. KEx"), g(KPS("C", "F"))
    kO, lO = g("K e. _om"), g("L e. _om")
    SHR = "( Z e. %s /\\ A. v e. _om ( Z ` ( F +o v ) ) = ( R ` v ) )" % D2
    XS = "( ( ( s e. %s /\\ R e. %s /\\ U e. %s ) /\\ ( A e. KEx /\\ F e. _om /\\ %s ) ) /\\ Z e. %s )" % (D1, D2, D3, KPS("A", "F"), XT("A", "R"))
    sh = c.st("syl", [c.st("jca", [c.st("jca", [c.st("3jca", [sS, rD, sU], "( s e. %s /\\ R e. %s /\\ U e. %s )" % (D1, D2, D3)), c.st("3jca", [aK, fO, kpA], "( A e. KEx /\\ F e. _om /\\ %s )" % KPS("A", "F"))],
                                                  "( ( s e. %s /\\ R e. %s /\\ U e. %s ) /\\ ( A e. KEx /\\ F e. _om /\\ %s ) )" % (D1, D2, D3, KPS("A", "F"))), zX], XS),
                           p.st("kxtshr", [], "( %s -> %s )" % (XS, SHR))], SHR)
    zD = c.st("simpld", [sh], "Z e. %s" % D2)

    def gi_at(cc, b, bl, y, yl):
        """( cc.H -> ( ( GI ` b ) ` y ) = y ) for b e. _om , y e. LW"""
        G1 = "( y0 e. LW |-> y0 )"
        e1 = cc.st("syl", [bl, p.st("fvmpt", [p.st("!cong", [], "( l0 = %s -> %s = %s )" % (b, G1, G1)), p.st("eqid", [], "%s = %s" % (GI, GI)), p.st("mptex", [p.st("lwex", [], "LW e. _V")], "%s e. _V" % G1)],
                                    "( %s e. _om -> ( %s ` %s ) = %s )" % (b, GI, b, G1))], "( %s ` %s ) = %s" % (GI, b, G1))
        e2 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (G1, G1)), p.st("!cong", [], "( y0 = %s -> y0 = %s )" % (y, y)), yl, cc.st("elexd", [yl], "%s e. _V" % y)], "( %s ` %s ) = %s" % (G1, y, y))
        return cc.st("eqtrd", [cc.st("fveq1d", [e1], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GI, b, y, G1, y)), e2], "( ( %s ` %s ) ` %s ) = %s" % (GI, b, y, y))

    def elnn(cc, a, al, b, bl):
        return cc.st("syl2anc", [al, bl, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (a, b, b, a))], om(a))

    PFk = lambda k: "( v e. _om |-> ( Z ` ( ( KSb ` <. F , %s >. ) +o v ) ) )" % k
    CVk = lambda k: trep_G(CV(k, PFk(k)))
    WRk = lambda k: RB(CVk(k), k, "Q")
    XK = lambda k: "( Z ` ( KSb ` <. F , suc %s >. ) )" % k
    UNL = lambda r, M, k: "( v1 e. _om |-> ( %s ` if ( v1 e. %s , v1 , ( %s +o v1 ) ) ) )" % (r, k, M)
    K_ = "h0"

    def prove_hyp(c2):
        ck = Ctx(p, (c2.t, "%s e. %s" % (CVk(K_), D2)))
        ch = [c.H, c2.H, ck.H]
        L = L_(ch)
        kF = ck.get("%s e. F" % K_)
        kOk = elnn(ck, K_, kF, "F", L(fO, "F e. _om"))
        # the source value
        V3 = "( s e. %s /\\ R e. %s /\\ U e. %s )" % (D1, D2, D3)
        E3 = "( A e. KEx /\\ F e. _om /\\ %s )" % KPS("A", "F")
        XI = "%s e. %s" % (XK(K_), KIs(DM("A", K_), PFk(K_)))
        FLD = "( ( %s /\\ %s /\\ ( Z e. %s /\\ %s e. F ) ) -> %s )" % (V3, E3, XT("A", "R"), K_, XI)
        xi = ck.st("syl3anc", [ck.st("3jca", [L(sS, "s e. %s" % D1), L(rD, "R e. %s" % D2), L(sU, "U e. %s" % D3)], V3), ck.st("3jca", [L(aK, "A e. KEx"), L(fO, "F e. _om"), L(kpA, KPS("A", "F"))], E3),
                               ck.st("jca", [L(zX, "Z e. %s" % XT("A", "R")), kF], "( Z e. %s /\\ %s e. F )" % (XT("A", "R"), K_)), p.st("kxtfld", [], FLD)], XI)
        xL = ck.st("syl", [L(zD, "Z e. %s" % D2), p.st("kfvlw", [], "( Z e. %s -> %s e. LW )" % (D2, XK(K_)))], "%s e. LW" % XK(K_))
        # the domains through the lifts
        kpS = ck.st("mpd", [L(kpC, KPS("C", "F")), ck.st("syl", [ck.st("mpd", [kF, ck.st("syl", [ck.st("syl", [L(fO, "F e. _om"), p.st("nnord", [], "( F e. _om -> Ord F )")], "Ord F"),
                                                                                                         p.st("ordsucss", [], "( Ord F -> ( %s e. F -> suc %s C_ F ) )" % (K_, K_))], "( %s e. F -> suc %s C_ F )" % (K_, K_))],
                                                                                    "suc %s C_ F" % K_), p.st("ssralv", [], "( suc %s C_ F -> ( %s -> %s ) )" % (K_, KPS("C", "F"), KPS("C", "suc %s" % K_)))],
                                                                  "( %s -> %s )" % (KPS("C", "F"), KPS("C", "suc %s" % K_)))], KPS("C", "suc %s" % K_))

        def liftv(Tel, Dm, M, Ml, r, rl):
            dm = rsp_at(p, ck, "k", K_, "F", lambda k: "%s = %s" % (DM(Tel, k), DM(LIFT("C", M, "(/)"), k)), L(g(Dm), Dm), kF)
            e1 = ck.st("fveq1d", [ck.st("fveq2d", [dm], "( KI ` %s ) = ( KI ` %s )" % (DM(Tel, K_), DM(LIFT("C", M, "(/)"), K_)))], "%s = %s" % (KIs(DM(Tel, K_), r), KIs(DM(LIFT("C", M, "(/)"), K_), r)))
            V3_ = "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, r, D2, D3)
            E3_ = "( C e. KEx /\\ %s e. _om /\\ %s )" % (K_, KPS("C", "suc %s" % K_))
            st = "%s = %s" % (KIs(DM(LIFT("C", M, "(/)"), K_), r), KIs(DM("C", K_), UNL(r, M, K_)))
            e2 = ck.st("syl3anc", [ck.st("3jca", [L(sS, "s e. %s" % D1), rl, L(sU, "U e. %s" % D3)], V3_), ck.st("3jca", [L(cK, "C e. KEx"), kOk, kpS], E3_), Ml,
                                   p.st("kdmliftv", [], "( ( %s /\\ %s /\\ %s e. _om ) -> %s )" % (V3_, E3_, M, st))], st)
            return ck.st("eqtrd", [e1, e2], "%s = %s" % (KIs(DM(Tel, K_), r), KIs(DM("C", K_), UNL(r, M, K_))))
        PST = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( R ` w ) )" % (PFk(K_), D2, PFk(K_), K_)
        pst = ck.st("syl22anc", [L(zD, "Z e. %s" % D2), L(fO, "F e. _om"), kF, L(shw, SHW),
                                 p.st("kpfsh", [], "( ( ( Z e. %s /\\ F e. _om ) /\\ ( %s e. F /\\ %s ) ) -> %s )" % (D2, K_, SHW, PST))], PST)
        pfD = ck.st("simpld", [pst], "%s e. %s" % (PFk(K_), D2))
        SHP = "A. w e. _om ( %s ` ( %s +o w ) ) = ( R ` w )" % (PFk(K_), K_)
        shp = ck.st("simprd", [pst], SHP)
        WSk = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( Q ` w ) /\\ A. x e. %s ( %s ` x ) = ( %s ` x ) )" % (WRk(K_), D2, WRk(K_), K_, K_, WRk(K_), CVk(K_))
        wrk = ck.st("syl3anc", [ck.get("%s e. %s" % (CVk(K_), D2)), L(qD, "Q e. %s" % D2), kOk, p.st("krbsh", [], "( ( %s e. %s /\\ Q e. %s /\\ %s e. _om ) -> %s )" % (CVk(K_), D2, D2, K_, WSk))], WSk)
        wrD = ck.st("simp1d", [wrk], "%s e. %s" % (WRk(K_), D2))
        lvA = liftv("A", DMA, "K", L(kO, "K e. _om"), PFk(K_), pfD)
        lvE = liftv("E", DME, "L", L(lO, "L e. _om"), WRk(K_), wrD)
        DC = DM("C", K_)
        SHQ = "A. w e. _om ( %s ` ( %s +o w ) ) = ( Q ` w )" % (WRk(K_), K_)
        shq = ck.st("simp2d", [wrk], SHQ)
        uA, uE = unl_d2(ck, UNL(PFk(K_), "K", K_), PFk(K_), pfD, "K", K_), unl_d2(ck, UNL(WRk(K_), "L", K_), WRk(K_), wrD, "L", K_)
        AGb = lambda o: "( %s ` %s ) = ( %s ` %s )" % (UNL(PFk(K_), "K", K_), o, UNL(WRk(K_), "L", K_), o)

        def pag(c3):
            ch3 = ch + [c3.H]
            L3 = L_(ch3)
            Lk3 = L_([ck.H, c3.H])
            o = "j0"
            oK = c3.get("%s e. %s" % (o, K_))
            kO3 = Lk3(kOk, om(K_))
            oO = elnn(c3, o, oK, K_, kO3)

            def unl_at(r, M):
                IFo = "if ( %s e. %s , %s , ( %s +o %s ) )" % (o, K_, o, M, o)
                IFv = "if ( v1 e. %s , v1 , ( %s +o v1 ) )" % (K_, M)
                U_ = UNL(r, M, K_)
                e1_ = c3.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (U_, U_)), p.st("!cong", [], "( v1 = %s -> ( %s ` %s ) = ( %s ` %s ) )" % (o, r, IFv, r, IFo)), oO,
                                        c3.st("a1i", [p.st("fvex", [], "( %s ` %s ) e. _V" % (r, IFo))], "( %s ` %s ) e. _V" % (r, IFo))], "( %s ` %s ) = ( %s ` %s )" % (U_, o, r, IFo))
                return c3.st("eqtrd", [e1_, c3.st("fveq2d", [c3.st("iftrued", [oK], "%s = %s" % (IFo, o))], "( %s ` %s ) = ( %s ` %s )" % (r, IFo, r, o))], "( %s ` %s ) = ( %s ` %s )" % (U_, o, r, o))
            ua, ue = unl_at(PFk(K_), "K"), unl_at(WRk(K_), "L")
            w1 = rsp_at(p, c3, "x", o, K_, lambda x: "( %s ` %s ) = ( %s ` %s )" % (WRk(K_), x, CVk(K_), x),
                        c3.st("simp3d", [Lk3(wrk, WSk)], "A. x e. %s ( %s ` x ) = ( %s ` x )" % (K_, WRk(K_), CVk(K_))), oK)
            KSP = "( KSb ` <. %s , suc %s >. )" % (K_, o)
            T1 = "( ( %s ` %s ) ` ( %s ` %s ) )" % (GI, KSP, PFk(K_), o)
            IFc = "if ( %s e. %s , %s , ( %s ` %s ) )" % (o, K_, T1, PFk(K_), o)
            IFi = "if ( i e. %s , ( ( %s ` ( KSb ` <. %s , suc i >. ) ) ` ( %s ` i ) ) , ( %s ` i ) )" % (K_, GI, K_, PFk(K_), PFk(K_))
            w2 = c3.st("eqtrd", [c3.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (CVk(K_), CVk(K_))), p.st("!cong", [], "( i = %s -> %s = %s )" % (o, IFi, IFc)), oO,
                                                    c3.st("ifcld", [c3.st("a1i", [p.st("fvex", [], "%s e. _V" % T1)], "%s e. _V" % T1), c3.st("a1i", [p.st("fvex", [], "( %s ` %s ) e. _V" % (PFk(K_), o))], "( %s ` %s ) e. _V" % (PFk(K_), o))],
                                                           "%s e. _V" % IFc)], "( %s ` %s ) = %s" % (CVk(K_), o, IFc)),
                                 c3.st("iftrued", [oK], "%s = %s" % (IFc, T1))], "( %s ` %s ) = %s" % (CVk(K_), o, T1))
            kr = c3.st("syl2anc", [kO3, oK, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (K_, o, K_, KSP, K_, K_, KSP, o))],
                       "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (KSP, K_, K_, KSP, o))
            ksO = elnn(c3, KSP, c3.st("simpld", [kr], "%s e. %s" % (KSP, K_)), K_, kO3)
            pvL = c3.st("syl", [Lk3(pfD, "%s e. %s" % (PFk(K_), D2)), p.st("kfvlw", [], "( %s e. %s -> ( %s ` %s ) e. LW )" % (PFk(K_), D2, PFk(K_), o))], "( %s ` %s ) e. LW" % (PFk(K_), o))
            w3 = gi_at(c3, KSP, ksO, "( %s ` %s )" % (PFk(K_), o), pvL)
            we = c3.st("3eqtrd", [w1, w2, w3], "( %s ` %s ) = ( %s ` %s )" % (WRk(K_), o, PFk(K_), o))
            return c3.st("eqtr4d", [ua, c3.st("eqtrd", [ue, we], "( %s ` %s ) = ( %s ` %s )" % (UNL(WRk(K_), "L", K_), o, PFk(K_), o))], AGb(o))
        ag = ral_intro(p, ck, "o", "j0", K_, AGb, pag)
        UP, UQ = UNL(PFk(K_), "K", K_), UNL(WRk(K_), "L", K_)

        def far(cc, r, M, ml, hl, rsh, B, o, oO, nT, W, WO, eqW):
            """( cc.H -> ( UNL ( r , M , h0 ) ` o ) = ( B ` ( M +o W ) ) ) from -. o e. h0 , ( h0 +o W ) = o , r shifting by h0 to B"""
            U_ = UNL(r, M, K_)
            IFo = "if ( %s e. %s , %s , ( %s +o %s ) )" % (o, K_, o, M, o)
            IFv = "if ( v1 e. %s , v1 , ( %s +o v1 ) )" % (K_, M)
            e1 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (U_, U_)), p.st("!cong", [], "( v1 = %s -> ( %s ` %s ) = ( %s ` %s ) )" % (o, r, IFv, r, IFo)), oO,
                                   cc.st("a1i", [p.st("fvex", [], "( %s ` %s ) e. _V" % (r, IFo))], "( %s ` %s ) e. _V" % (r, IFo))], "( %s ` %s ) = ( %s ` %s )" % (U_, o, r, IFo))
            MO = "( %s +o %s )" % (M, o)
            e2 = cc.st("fveq2d", [cc.st("iffalsed", [nT], "%s = %s" % (IFo, MO))], "( %s ` %s ) = ( %s ` %s )" % (r, IFo, r, MO))
            MW = "( %s +o %s )" % (M, W)
            Ar = Arith(p, cc, {M: ml, K_: hl, W: WO})
            a1 = cc.st("oveq2d", [cc.st("eqcomd", [eqW], "%s = ( %s +o %s )" % (o, K_, W))], "%s = ( %s +o ( %s +o %s ) )" % (MO, M, K_, W))
            a2 = cc.st("eqtrd", [a1, Ar.eq("( %s +o ( %s +o %s ) )" % (M, K_, W), "( %s +o %s )" % (K_, MW))], "%s = ( %s +o %s )" % (MO, K_, MW))
            e3 = cc.st("fveq2d", [a2], "( %s ` %s ) = ( %s ` ( %s +o %s ) )" % (r, MO, r, K_, MW))
            e4 = rsp_at(p, cc, "w", MW, "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (r, K_, w, B, w), rsh, Ar.mem(MW))
            return cc.st("eqtrd", [cc.st("3eqtrd", [e1, e2, e3], "( %s ` %s ) = ( %s ` ( %s +o %s ) )" % (U_, o, r, K_, MW)), e4], "( %s ` %s ) = ( %s ` %s )" % (U_, o, B, MW))

        def pagf(c3):
            o = "j0"
            oO = c3.get("%s e. _om" % o)
            ca = Ctx(p, (c3.t, "%s e. %s" % (o, K_)))
            ina = rsp_at(p, ca, "o", o, K_, AGb, up(p, ag, "A. o e. %s %s" % (K_, AGb("o")), [ck.H, c3.H, ca.H]), ca.get("%s e. %s" % (o, K_)))
            cb = Ctx(p, (c3.t, "-. %s e. %s" % (o, K_)))
            chb = [c.H, c2.H, ck.H, c3.H, cb.H]
            Lb = lambda lab, st: up(p, lab, st, [ck.H, c3.H, cb.H])
            nT = cb.get("-. %s e. %s" % (o, K_))
            W = "( KSb ` <. %s , %s >. )" % (o, K_)
            oOb = up(p, oO, om(o), [c3.H, cb.H])
            wg = cb.st("syl3anc", [Lb(kOk, om(K_)), oOb, nT, p.st("ksbge", [], "( ( %s e. _om /\\ %s e. _om /\\ -. %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (K_, o, o, K_, W, K_, W, o))],
                       "( %s e. _om /\\ ( %s +o %s ) = %s )" % (W, K_, W, o))
            wO, wq = cb.st("simpld", [wg], om(W)), cb.st("simprd", [wg], "( %s +o %s ) = %s" % (K_, W, o))
            hb = Lb(kOk, om(K_))
            fP = far(cb, PFk(K_), "K", up(p, kO, "K e. _om", chb), hb, Lb(shp, SHP), "R", o, oOb, nT, W, wO, wq)
            fQ = far(cb, WRk(K_), "L", up(p, lO, "L e. _om", chb), hb, Lb(shq, SHQ), "Q", o, oOb, nT, W, wO, wq)
            rq = rsp_at(p, cb, "w", W, "_om", lambda w: "( R ` ( K +o %s ) ) = ( Q ` ( L +o %s ) )" % (w, w), up(p, g(RQA), RQA, chb), wO)
            inb = cb.st("eqtr4d", [cb.st("eqtrd", [fP, rq], "( %s ` %s ) = ( Q ` ( L +o %s ) )" % (UP, o, W)), fQ], AGb(o))
            return p.st("pm2.61dan", [ina, inb], "( %s -> %s )" % (c3.H, AGb(o)))
        agf = ral_intro(p, ck, "o", "j0", "_om", AGb, pagf)
        fnU = lambda r, rl: ck.st("syl", [ck.st("syl", [rl, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (r, D2, r))], "%s : _om --> LW" % r),
                                           p.st("ffn", [], "( %s : _om --> LW -> %s Fn _om )" % (r, r))], "%s Fn _om" % r)
        eqf = ck.st("mpbird", [agf, ck.st("syl2anc", [fnU(UP, uA), fnU(UQ, uE), p.st("eqfnfv", [], "( ( %s Fn _om /\\ %s Fn _om ) -> ( %s = %s <-> A. o e. _om %s ) )" % (UP, UQ, UP, UQ, AGb("o")))],
                                                 "( %s = %s <-> A. o e. _om %s )" % (UP, UQ, AGb("o")))], "%s = %s" % (UP, UQ))
        kc, _ = eq_sub(p, ck, eqf, UP, UQ, KIs(DC, UP))
        teq = ck.st("eqtr4d", [ck.st("eqtrd", [lvA, kc], "%s = %s" % (KIs(DM("A", K_), PFk(K_)), KIs(DC, UNL(WRk(K_), "L", K_)))), lvE], "%s = %s" % (KIs(DM("A", K_), PFk(K_)), KIs(DM("E", K_), WRk(K_))))
        xE = ck.st("eleqtrd", [xi, teq], "%s e. %s" % (XK(K_), KIs(DM("E", K_), WRk(K_))))
        GV = "( ( %s ` %s ) ` %s )" % (GI, K_, XK(K_))
        gv = gi_at(ck, K_, kOk, XK(K_), xL)
        res = ck.st("eqeltrd", [gv, ck.st("elind", [xE, xL], "%s e. ( %s i^i LW )" % (XK(K_), KIs(DM("E", K_), WRk(K_))))], "%s e. ( %s i^i LW )" % (GV, KIs(DM("E", K_), WRk(K_))))
        return p.st("ex", [res], "( %s -> ( %s e. %s -> %s e. ( %s i^i LW ) ) )" % (c2.H, CVk(K_), D2, GV, KIs(DM("E", K_), WRk(K_))))

    def unl_d2(cc, U_, r, rl, M, k):
        cv = Ctx(p, (cc.t, "v1 e. _om"))
        IFv = "if ( v1 e. %s , v1 , ( %s +o v1 ) )" % (k, M)
        val = cv.st("syl", [up(p, rl, "%s e. %s" % (r, D2), [cc.H, cv.H]), p.st("kfvlw", [], "( %s e. %s -> ( %s ` %s ) e. LW )" % (r, D2, r, IFv))], "( %s ` %s ) e. LW" % (r, IFv))
        fm = cc.st("fmptd", [val, p.st("eqid", [], "%s = %s" % (U_, U_))], "%s : _om --> LW" % U_)
        em = p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (U_, D2, U_))
        em2 = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), em], "( %s e. %s <-> %s : _om --> LW )" % (U_, D2, U_))
        return cc.st("mpbird", [fm, cc.st("a1i", [em2], "( %s e. %s <-> %s : _om --> LW )" % (U_, D2, U_))], "%s e. %s" % (U_, D2))
    SHV = "A. v e. _om ( Z ` ( F +o v ) ) = ( R ` v )"
    SHW = "A. w e. _om ( Z ` ( F +o w ) ) = ( R ` w )"
    shw = c.st("sylib", [c.st("simprd", [sh], SHV), p.st("cbvralvw", [p.st("!cong", [], "( v = w -> ( ( Z ` ( F +o v ) ) = ( R ` v ) <-> ( Z ` ( F +o w ) ) = ( R ` w ) ) )")], "( %s <-> %s )" % (SHV, SHW))], SHW)
    HYb = lambda k: "( %s e. %s -> ( ( %s ` %s ) ` %s ) e. ( %s i^i LW ) )" % (CVk(k), D2, GI, k, XK(k), KIs(DM("E", k), WRk(k)))
    hy = ral_intro(p, c, "k", K_, "F", HYb, prove_hyp)
    mx = {"S": "s", "L": "s", "R": "R", "Q": "Q", "T": "U", "U": "U", "E": "E", "F": "A", "N": "F", "Z": "Z", "G": GI}
    Hx, Cx = tinst(KXTCNVR_H, mx), tinst(KXTCNVR_C, mx)
    HYs = "A. k e. F %s" % HYb("k")
    assert Hx[2][1] == HYs, (Hx[2][1][:400], HYs[:400])
    CVF = trep_G(CV("F", "Z"))
    assert Cx == "%s e. %s" % (RB(CVF, "F", "Q"), XT("E", "Q")), Cx[:300]
    kx = kasm.apply(p, c, "kxtcnvr", Hx, Cx, {HYs: hy, "s e. %s" % D1: sS, "R e. %s" % D2: rD, "Q e. %s" % D2: qD, "U e. %s" % D3: sU, "E e. KEx": eK, "A e. KEx": aK,
                                              "F e. _om": fO, KPS("E", "F"): kpE, KPS("A", "F"): kpA, "Z e. %s" % XT("A", "R"): zX})
    # with the identity conversion the converted valuation is Z
    ci = Ctx(p, (c.t, "i e. _om"))
    chi = [c.H, ci.H]
    iO = ci.get("i e. _om")
    ZI = "( Z ` i )"
    T1 = "( ( %s ` ( KSb ` <. F , suc i >. ) ) ` %s )" % (GI, ZI)
    cf = Ctx(p, (ci.t, "i e. F"))
    chf = chi + [cf.H]
    iF = cf.get("i e. F")
    kr = cf.st("syl2anc", [up(p, fO, "F e. _om", chf), iF, p.st("ksbreg", [], "( ( F e. _om /\\ i e. F ) -> ( ( KSb ` <. F , suc i >. ) e. F /\\ ( KSb ` <. F , suc ( KSb ` <. F , suc i >. ) >. ) = i ) )")],
               "( ( KSb ` <. F , suc i >. ) e. F /\\ ( KSb ` <. F , suc ( KSb ` <. F , suc i >. ) >. ) = i )")
    ksO = elnn(cf, "( KSb ` <. F , suc i >. )", cf.st("simpld", [kr], "( KSb ` <. F , suc i >. ) e. F"), "F", up(p, fO, "F e. _om", chf))
    ziL = cf.st("syl", [up(p, zD, "Z e. %s" % D2, chf), p.st("kfvlw", [], "( Z e. %s -> %s e. LW )" % (D2, ZI))], "%s e. LW" % ZI)
    t1 = gi_at(cf, "( KSb ` <. F , suc i >. )", ksO, ZI, ziL)
    i1 = p.st("ifeq1da", [t1], "( %s -> if ( i e. F , %s , %s ) = if ( i e. F , %s , %s ) )" % (ci.H, T1, ZI, ZI, ZI))
    i2 = ci.st("eqtrd", [i1, ci.st("a1i", [p.st("ifid", [], "if ( i e. F , %s , %s ) = %s" % (ZI, ZI, ZI))], "if ( i e. F , %s , %s ) = %s" % (ZI, ZI, ZI))], "if ( i e. F , %s , %s ) = %s" % (T1, ZI, ZI))
    m1 = c.st("mpteq2dva", [i2], "%s = ( i e. _om |-> %s )" % (CVF, ZI))
    zfn = c.st("ffnd", [c.st("syl", [zD, p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW")], "Z Fn _om")
    z5 = c.st("sylib", [zfn, p.st("dffn5", [], "( Z Fn _om <-> Z = ( i e. _om |-> %s ) )" % ZI)], "Z = ( i e. _om |-> %s )" % ZI)
    cvz = c.st("eqtr4d", [m1, z5], "%s = Z" % CVF)
    rbe, RBE = eq_sub(p, c, cvz, CVF, "Z", RB(CVF, "F", "Q"))
    assert RBE == RB("Z", "F", "Q")
    c.st("eqeltrrd", [rbe, kx], KXTRL_C)
    p.done()


def trep_G(s):
    return s.replace("( ( G ` ", "( ( %s ` " % GI)


if __name__ == "__main__":
    gen_kxtrlp()
    open("k106z.msrc", "w").write("\n".join(kh.L) + "\n")
