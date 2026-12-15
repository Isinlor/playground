#!/usr/bin/env python3
"""Step 4d (k67, third part): ktoinj, KTo's injectivity (v1).  With the
auxiliary constructors of one former sent to distinct recorded constructors
(` MINJ `), two coherent trees of the same auxiliary former with the same
conversion are equal: ` kmcoind ` over the class ` HI ` of trees determined
by their conversion among the trees of their former.  At a label ` a ` with
children ` g ` and another tree ` vv ` : ` lwtinv ` and ` kmcoinv ` give
` vv ` 's label and children, ` tree_kto ` (k66b) the two conversions as
pairs, ` opth ` and ` MINJ ` the same constructor, and ` ktoinj1 ` the same
label and children (the children by the induction hypothesis at the
auxiliary fields), ` kbr0all ` covering every branch.  Writes k67c.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from k57a import leaves_of
from k13b import D2, up
from k13c import ral_intro, rsp_at
from k42c import cg
from k24a import ROOT
from k40a import MRXbody, TGK
from k41h import Os
from k42d import RPJ, Mm, INV
from k64a import KTO, BRH
from k66b import (KTOIN_H, KTOIN_C, HS, HC, LBt, BRt, WTt, COt, RXt, CXt, RF, BAa, LLa, CONDa, Glob, tree_kto, child_rf, top_op, fst_pair)
from k65c import KTOV
from k67a import KBR0ALL_H, KBR0ALL_C
import k67b
from k67b import KTOINJ1_H, KTOINJ1_C
del kh.L[:]

MINJ = "A. m e. %s A. n e. %s ( ( -. %s e. N /\\ ( %s = %s /\\ ( M ` m ) = ( M ` n ) ) ) -> m = n )" % (Mm, Mm, Os("m"), Os("m"), Os("n"))
HIP = lambda w: "( -. %s e. N -> A. v e. %s ( ( %s = %s /\\ %s = %s ) -> v = %s ) )" % (RF(w), COt, RF("v"), RF(w), KTO("v"), KTO(w), w)
HI = "{ w | %s }" % HIP("w")
KTOINJ_H = (KTOIN_H, MINJ)
KTOINJ_C = "%s C_ %s" % (COt, HI)
CANDS = ("t", "z", "f", "n", "p", "q", "c", "d", "l", "a'", "b'", "d'", "f'", "g'", "h'", "j'", "l'", "m'", "p'", "r'", "t'", "u'", "x'", "z'", "t0", "z0", "d0", "l0")


def fresh2(k, *ss):
    used = set()
    for s in ss:
        used |= set(s.split())
    return [v for v in CANDS if v not in used][:k]


def gen_ktoinj():
    p = P("ktoinj", "v1: ` KTo ` is injective on the coherent trees of each auxiliary former of the auxiliary block.")
    c = Ctx(p, KTOINJ_H)
    g = c.get
    assert not set(c.H.split()) & set(["a", "g"])
    G0 = Glob(p, c)
    kin = kasm.apply(p, c, "ktoin", KTOIN_H, KTOIN_C, {})
    BA = BAa("a")
    CI = "( %s i^i %s )" % (COt, HI)
    LL = LLa("a", "g", "y")
    T0 = "( a LWm %s )" % LL
    J1 = "( 1st ` a )"
    O1 = Os(J1)
    CONDg = CONDa("a", "g")
    BODY = "( %s -> %s e. %s )" % (CONDg, T0, CI)
    CL = "A. a e. %s A. g e. ( %s ^m %s ) %s" % (LBt, CI, BA, BODY)
    coV = p.st("fvex", [], "%s e. _V" % COt)
    brV = p.st("fvex", [], "%s e. _V" % BRt)
    LV = p.st("lwtftex", [brV], "%s e. _V" % LL)
    aV = p.st("vex", [], "a e. _V")
    MSS = "( %s ^m %s ) C_ ( %s ^m %s )" % (CI, BA, COt, BA)
    mss = p.st("mp2an", [coV, p.st("inss1", [], "%s C_ %s" % (CI, COt)), p.st("mapss", [], "( ( %s e. _V /\\ %s C_ %s ) -> %s )" % (COt, CI, COt, MSS))], MSS)
    rt = p.st("lwmroot2", [aV, LV], "%s = a" % ROOT(T0))
    HIA = HIP(T0).replace(ROOT(T0), "a")
    ab = p.st("ax-mp", [rt, p.st("!cong", [], "( %s = a -> ( %s <-> %s ) )" % (ROOT(T0), HIP(T0), HIA))], "( %s <-> %s )" % (HIP(T0), HIA))
    elT = p.st("elabg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (T0, HIP("w"), HIP(T0)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (T0, T0, HI, HIP(T0)))
    elT3 = p.st("bitri", [p.st("ax-mp", [p.st("ovex", [], "%s e. _V" % T0), elT], "( %s e. %s <-> %s )" % (T0, HI, HIP(T0))), ab], "( %s e. %s <-> %s )" % (T0, HI, HIA))
    RA1 = "( 1st ` %s )" % RXt("a")
    HIO = HIA.replace(RA1, O1)
    VB = lambda v: "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (RF(v), O1, KTO(v), KTO(T0), v, T0)
    assert HIO == "( -. %s e. N -> A. v e. %s %s )" % (O1, COt, VB("v"))

    def rx_first(cx, chx, a, aVl):
        """( cx.H -> ( 1st ` RXt ( a ) ) = Os ( ( 1st ` a ) ) ), chx: the chain from c to cx"""
        RXB = MRXbody("D", "S", "T", "Z", a)
        Lx = lambda lab, st: up(p, lab, st, chx)
        rxv = cx.st("syl2anc", [cx.st("jca", [Lx(G0.vD, "D e. _V"), Lx(G0.vS, "S e. _V")], "( D e. _V /\\ S e. _V )"),
                                cx.st("3jca", [Lx(G0.vT, "T e. _V"), Lx(G0.vZ, "Z e. _V"), cx.st("a1i", [aVl], "%s e. _V" % a)], "( T e. _V /\\ Z e. _V /\\ %s e. _V )" % a),
                                p.st("kmrxval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) ) -> %s = %s )" % (a, RXt(a), RXB))],
                     "%s = %s" % (RXt(a), RXB))
        assert top_op(RXB)[0] == Os("( 1st ` %s )" % a)
        return fst_pair(p, cx, rxv, RXt(a), RXB)

    def beta(cv, gn, an, v, vB):
        """( LLa ( an , gn ) " { v } ) = ( gn ` v ) from vB : v e. BAa ( an )"""
        L_ = LLa(an, gn, "y")
        return cv.st("syl", [vB, p.st("lamlbeta", [p.st("!cong", [], "( y = %s -> ( %s ` y ) = ( %s ` %s ) )" % (v, gn, gn, v))], "( %s e. %s -> ( %s \" { %s } ) = ( %s ` %s ) )" % (v, BAa(an), L_, v, gn, v))],
                     "( %s \" { %s } ) = ( %s ` %s )" % (L_, v, gn, v))

    def in_a(ca):
        def in_g(cg_):
            cc = Ctx(p, (cg_.t, CONDg))
            chc = [c.H, ca.H, cg_.H, cc.H]
            Lc = lambda lab, st: up(p, lab, st, chc)
            aL = up(p, ca.get("a e. %s" % LBt), "a e. %s" % LBt, [ca.H, cg_.H, cc.H])
            gM = up(p, cg_.get("g e. ( %s ^m %s )" % (CI, BA)), "g e. ( %s ^m %s )" % (CI, BA), [cg_.H, cc.H])
            cnd = cc.get(CONDg)
            gC = cc.st("sseldd", [cc.st("a1i", [mss], MSS), gM], "g e. ( %s ^m %s )" % (COt, BA))
            KH = "( ( %s /\\ %s /\\ %s ) /\\ ( Z e. %s /\\ a e. %s ) /\\ ( g e. ( %s ^m %s ) /\\ %s ) )" % (HC + (D2, LBt, COt, BA, CONDg))
            kh_ = cc.st("3jca", [cc.st("3jca", [Lc(g(x), x) for x in HC], "( %s /\\ %s /\\ %s )" % HC),
                                 cc.st("jca", [Lc(G0.sZ, "Z e. %s" % D2), aL], "( Z e. %s /\\ a e. %s )" % (D2, LBt)),
                                 cc.st("jca", [gC, cnd], "( g e. ( %s ^m %s ) /\\ %s )" % (COt, BA, CONDg))], KH)
            tC = cc.st("syl", [kh_, p.st("kmcocl", [], "( %s -> %s e. %s )" % (KH, T0, COt))], "%s e. %s" % (T0, COt))
            gf = cc.st("elmaprd", [gM], "g : %s --> %s" % (BA, CI))
            rx1 = rx_first(cc, chc, "a", aV)
            # the auxiliary case
            cn = Ctx(p, (cc.t, "-. %s e. N" % O1))
            chn = chc + [cn.H]
            nO = cn.get("-. %s e. N" % O1)
            gfn = up(p, gf, "g : %s --> %s" % (BA, CI), [cc.H, cn.H])
            cndn = up(p, cnd, CONDg, [cc.H, cn.H])

            def frm(lab, st, hx, chain):
                """lift lab : ( hx -> st ) along chain (which passes through hx)"""
                return up(p, lab, st, chain[chain.index(hx):])

            def gI(cx2, chain, v, vB):
                return cx2.st("ffvelcdmd", [frm(gfn, "g : %s --> %s" % (BA, CI), cn.H, chain), vB], "( g ` %s ) e. %s" % (v, CI))
            gco_a = lambda cv, v, vB: cv.st("elin1d", [gI(cv, chn + [cv.H], v, vB)], "( g ` %s ) e. %s" % (v, COt))
            memb_a = lambda cv, v, vB: cv.st("sseldd", [up(p, kin, KTOIN_C, chn + [cv.H]), gco_a(cv, v, vB)], "( g ` %s ) e. %s" % (v, HS))
            labs = {"aV": aV, "aL": up(p, aL, "a e. %s" % LBt, [cc.H, cn.H]), "cnd": cndn, "nO": nO, "tC": up(p, tC, "%s e. %s" % (T0, COt), [cc.H, cn.H]), "gco": gco_a}
            ky_a, KYa, fx_a, MAPa = tree_kto(G0, cn, chn, "a", "g", labs, memb_a)
            PVa = tinst(KTOV, MAPa)
            kva = cn.st("simpld", [ky_a], "%s = %s" % (KTO(T0), PVa))
            vv, A2, G2 = fresh2(3, cn.H, HI, HS, LL, "x y z")
            BA2 = BAa(A2)
            LL2 = LLa(A2, G2, "y")
            T1 = "( %s LWm %s )" % (A2, LL2)
            J2 = "( 1st ` %s )" % A2
            WB = "( %s ^m %s )" % (WTt, BA2)
            EX2 = "E. %s e. %s E. %s e. %s %s = %s" % (A2, LBt, G2, WB, vv, T1)
            VH = "( %s = %s /\\ %s = %s )" % (RF(vv), O1, KTO(vv), KTO(T0))

            def in_v(cv):
                vC = cv.get("%s e. %s" % (vv, COt))
                cw = Ctx(p, (cv.t, VH))
                chw = chn + [cv.H, cw.H]
                rfv, ktv = cw.st("simpld", [cw.get(VH)], "%s = %s" % (RF(vv), O1)), cw.st("simprd", [cw.get(VH)], "%s = %s" % (KTO(vv), KTO(T0)))
                vW = cw.st("sseldd", [up(p, G0.cos, "%s C_ %s" % (COt, WTt), chw), up(p, vC, "%s e. %s" % (vv, COt), [cv.H, cw.H])], "%s e. %s" % (vv, WTt))
                lwi = p.st("lwtinv", [p.st("fvex", [], "%s e. _V" % LBt), brV], "( %s e. %s -> %s )" % (vv, WTt, EX2))
                ex2 = cw.st("syl", [vW, lwi], EX2)
                cu = Ctx(p, (cw.t, ("%s e. %s" % (A2, LBt), "%s e. %s" % (G2, WB))))
                ce = Ctx(p, (cu.t, "%s = %s" % (vv, T1)))
                che = chw + [cu.H, ce.H]
                a2L = up(p, cu.get("%s e. %s" % (A2, LBt)), "%s e. %s" % (A2, LBt), [cu.H, ce.H])
                vq = ce.get("%s = %s" % (vv, T1))
                t1C = ce.st("eqeltrrd", [vq, frm(vC, "%s e. %s" % (vv, COt), cv.H, che)], "%s e. %s" % (T1, COt))
                # the second tree's children are coherent
                a2V = p.st("vex", [], "%s e. _V" % A2)
                LV2 = p.st("lwtftex", [brV], "%s e. _V" % LL2)
                KCIH = "( %s /\\ ( %s e. _V /\\ %s e. _V ) /\\ %s e. %s )" % (G0.H1, A2, LL2, T1, COt)
                KCI = "A. b e. %s %s" % (BA2, INV(A2, LL2, "b"))
                kci = ce.st("syl3anc", [up(p, G0.sH1, G0.H1, che), ce.st("jca", [ce.st("a1i", [a2V], "%s e. _V" % A2), ce.st("a1i", [LV2], "%s e. _V" % LL2)], "( %s e. _V /\\ %s e. _V )" % (A2, LL2)), t1C,
                                        p.st("kmcoinv", [], "( %s -> %s )" % (KCIH, KCI))], KCI)

                def inv_at(cx2, chain, v, vB):
                    return rsp_at(p, cx2, "b", v, BA2, lambda b: INV(A2, LL2, b), frm(kci, KCI, ce.H, chain), vB)

                def gco_2c(cx2, chain, v, vB):
                    iv = inv_at(cx2, chain, v, vB)
                    return cx2.st("eqeltrrd", [beta(cx2, G2, A2, v, vB), cx2.st("simpld", [iv], "( %s \" { %s } ) e. %s" % (LL2, v, COt))], "( %s ` %s ) e. %s" % (G2, v, COt))
                RXC2 = lambda b: "%s = %s" % (RXt(ROOT("( %s ` %s )" % (G2, b))), CXt("<. %s , %s >." % (A2, b)))
                assert "A. b e. %s %s" % (BA2, RXC2("b")) == CONDa(A2, G2)
                bv = fresh2(1, ce.H, KCI)[0]

                def in_c2(cb):
                    vB = cb.get("%s e. %s" % (bv, BA2))
                    iv = inv_at(cb, che + [cb.H], bv, vB)
                    R1 = "%s = %s" % (RXt(ROOT("( %s \" { %s } )" % (LL2, bv))), CXt("<. %s , %s >." % (A2, bv)))
                    r1 = cb.st("simprd", [iv], R1)
                    bi = cb.st("syl", [beta(cb, G2, A2, bv, vB), p.st("!cong", [], "( ( %s \" { %s } ) = ( %s ` %s ) -> ( %s <-> %s ) )" % (LL2, bv, G2, bv, R1, RXC2(bv)))], "( %s <-> %s )" % (R1, RXC2(bv)))
                    return cb.st("mpbid", [r1, bi], RXC2(bv))
                cnd2 = ral_intro(p, ce, "b", bv, BA2, RXC2, in_c2)
                # the second tree's former is O1
                RF2 = "( 1st ` %s )" % RXt(A2)
                rt2 = p.st("lwmroot2", [a2V, LV2], "%s = %s" % (ROOT(T1), A2))
                rfa = ce.st("a1i", [p.st("ax-mp", [rt2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (ROOT(T1), A2, RF(T1), RF2))], "%s = %s" % (RF(T1), RF2))], "%s = %s" % (RF(T1), RF2))
                rfb = ce.st("eqtr3d", [ce.st("syl", [vq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (vv, T1, RF(vv), RF(T1)))], "%s = %s" % (RF(vv), RF(T1))),
                                       frm(rfv, "%s = %s" % (RF(vv), O1), cw.H, che)], "%s = %s" % (RF(T1), O1))
                rf1 = ce.st("eqtr3d", [rfa, rfb], "%s = %s" % (RF2, O1))
                os2 = ce.st("eqtr3d", [rx_first(ce, che, A2, a2V), rf1], "%s = %s" % (Os(J2), O1))
                nO2 = ce.st("mtbird", [frm(nO, "-. %s e. N" % O1, cn.H, che),
                                       ce.st("syl", [os2, p.st("!cong", [], "( %s = %s -> ( %s e. N <-> %s e. N ) )" % (Os(J2), O1, Os(J2), O1))], "( %s e. N <-> %s e. N )" % (Os(J2), O1))], "-. %s e. N" % Os(J2))
                gco_2 = lambda cx2, v, vB: gco_2c(cx2, che + [cx2.H], v, vB)
                memb_2 = lambda cx2, v, vB: cx2.st("sseldd", [up(p, kin, KTOIN_C, che + [cx2.H]), gco_2(cx2, v, vB)], "( %s ` %s ) e. %s" % (G2, v, HS))
                labs2 = {"aV": a2V, "aL": a2L, "cnd": cnd2, "nO": nO2, "tC": t1C, "gco": gco_2}
                ky_2, KY2, fx_2, MAP2 = tree_kto(G0, ce, che, A2, G2, labs2, memb_2)
                PV2 = tinst(KTOV, MAP2)
                kv2 = ce.st("simpld", [ky_2], "%s = %s" % (KTO(T1), PV2))
                # the two conversions agree
                k10 = ce.st("eqtr3d", [ce.st("syl", [vq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (vv, T1, KTO(vv), KTO(T1)))], "%s = %s" % (KTO(vv), KTO(T1))),
                                       frm(ktv, "%s = %s" % (KTO(vv), KTO(T0)), cw.H, che)], "%s = %s" % (KTO(T1), KTO(T0)))
                pv = ce.st("eqtr3d", [kv2, ce.st("eqtrd", [k10, frm(kva, "%s = %s" % (KTO(T0), PVa), cn.H, che)], "%s = %s" % (KTO(T1), PVa))], "%s = %s" % (PV2, PVa))
                MJ2, TU2 = top_op(PV2)
                MJ1, TUa = top_op(PVa)
                OPC = "( %s = %s /\\ %s = %s )" % (MJ2, MJ1, TU2, TUa)
                op = ce.st("sylib", [pv, p.st("opth", [p.st("fvex", [], "%s e. _V" % MJ2), p.st("ovex", [], "%s e. _V" % TU2)], "( %s = %s <-> %s )" % (PV2, PVa, OPC))], OPC)
                mj, tu = ce.st("simpld", [op], "%s = %s" % (MJ2, MJ1)), ce.st("simprd", [op], "%s = %s" % (TU2, TUa))
                assert MJ2 == "( M ` %s )" % J2 and MJ1 == "( M ` %s )" % J1
                # the same constructor
                j2M = fx_2["%s e. %s" % (J2, Mm)]
                j1M = frm(fx_a["%s e. %s" % (J1, Mm)], "%s e. %s" % (J1, Mm), cn.H, che)
                MB = lambda m: "A. n e. %s ( ( -. %s e. N /\\ ( %s = %s /\\ ( M ` %s ) = ( M ` n ) ) ) -> %s = n )" % (Mm, Os(m), Os(m), Os("n"), m, m)
                assert MINJ == "A. m e. %s %s" % (Mm, MB("m"))
                m1 = rsp_at(p, ce, "m", J2, Mm, MB, up(p, g(MINJ), MINJ, che), j2M)
                NB = lambda n: "( ( -. %s e. N /\\ ( %s = %s /\\ ( M ` %s ) = ( M ` %s ) ) ) -> %s = %s )" % (Os(J2), Os(J2), Os(n), J2, n, J2, n)
                m2 = rsp_at(p, ce, "n", J1, Mm, NB, m1, j1M)
                PRE = "( -. %s e. N /\\ ( %s = %s /\\ ( M ` %s ) = ( M ` %s ) ) )" % (Os(J2), Os(J2), O1, J2, J1)
                jj = ce.st("mpd", [ce.st("jca", [nO2, ce.st("jca", [os2, mj], "( %s = %s /\\ ( M ` %s ) = ( M ` %s ) )" % (Os(J2), O1, J2, J1))], PRE), m2], "%s = %s" % (J2, J1))
                # ktoinj1's context
                MAPI = {"X": "a", "F": LL, "G": MAPa["G"], "Q": A2, "H": LL2, "W": MAP2["G"], "J": J1}
                HI1 = tinst(KTOINJ1_H, MAPI)
                need = set(leaves_of(HI1))
                fI = {"%s = %s" % (J2, J1): jj}
                for k, v in fx_a.items():
                    if k in need and k not in fI:
                        fI[k] = frm(v, k, cn.H, che)
                for k, v in fx_2.items():
                    k1 = k.replace(J2, J1)
                    if k1 in need and k1 not in fI and k1 == k:
                        fI[k1] = v
                    elif k1 in need and k1 not in fI:
                        fI[k1] = cg(p, ce, v, jj, J2, J1, k)
                TUi = tinst(k67b.TUEQ, MAPI)
                tu1 = cg(p, ce, tu, jj, J2, J1, "%s = %s" % (TU2, TUa))
                assert "%s = %s" % (TUa, TU2.replace(J2, J1)) == TUi
                fI[TUi] = ce.st("eqcomd", [tu1], TUi)
                # the induction hypothesis at the auxiliary fields
                IHi = tinst(k67b.IHC, MAPI)
                RPJ1 = tinst(RPJ, MAPI)
                IB = IHi[len("A. k e. %s " % RPJ1):]
                assert IHi == "A. k e. %s %s" % (RPJ1, IB)
                kk = fresh2(1, ce.H, IHi, HI)[0]
                BRa = tinst(BRH, MAPa)
                BR2 = tinst(BRH, MAP2).replace(J2, J1)
                BRB = lambda an: lambda k: "<. %s , (/) >. e. %s" % (k, BAa(an))
                assert BRa == "A. k e. %s %s" % (RPJ1, BRB("a")("k")) and BR2 == "A. k e. %s %s" % (RPJ1, BRB(A2)("k"))
                TG = TGK("D", J1, kk)
                bk = "<. %s , (/) >." % kk
                FBa, FB2 = "( %s \" { %s } )" % (LL, bk), "( %s \" { %s } )" % (LL2, bk)
                gbk, g2bk = "( g ` %s )" % bk, "( %s ` %s )" % (G2, bk)
                KQ = "%s = %s" % (KTO(FBa), KTO(FB2))

                def in_k(ck):
                    kR = ck.get("%s e. %s" % (kk, RPJ1))
                    ci = Ctx(p, (ck.t, "-. %s e. N" % TG))
                    cj = Ctx(p, (ci.t, KQ))
                    chj = che + [ck.H, ci.H, cj.H]
                    kRj = up(p, kR, "%s e. %s" % (kk, RPJ1), [ck.H, ci.H, cj.H])
                    bBa = rsp_at(p, cj, "k", kk, RPJ1, BRB("a"), frm(fI[BRa], BRa, ce.H, chj), kRj)
                    bB2 = rsp_at(p, cj, "k", kk, RPJ1, BRB(A2), frm(fI[BR2], BR2, ce.H, chj), kRj)
                    fa = beta(cj, "g", "a", bk, bBa)
                    f2 = beta(cj, G2, A2, bk, bB2)
                    gH = cj.st("elin2d", [gI(cj, chj, bk, bBa)], "%s e. %s" % (gbk, HI))
                    el = cj.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % gbk),
                                                      p.st("elabg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (gbk, HIP("w"), HIP(gbk)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (gbk, gbk, HI, HIP(gbk)))],
                                       "( %s e. %s <-> %s )" % (gbk, HI, HIP(gbk)))], "( %s e. %s <-> %s )" % (gbk, HI, HIP(gbk)))
                    hp = cj.st("mpbid", [gH, el], HIP(gbk))
                    rfg = child_rf(G0, cn, cj, chj, "a", "g", cndn, kk, bBa, aV)
                    HP2 = HIP(gbk).replace(RF(gbk), TG)
                    hp2 = cj.st("mpbid", [hp, cj.st("syl", [rfg, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (RF(gbk), TG, HIP(gbk), HP2))], "( %s <-> %s )" % (HIP(gbk), HP2))], HP2)
                    VB2 = lambda v: "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (RF(v), TG, KTO(v), KTO(gbk), v, gbk)
                    assert HP2 == "( -. %s e. N -> A. v e. %s %s )" % (TG, COt, VB2("v"))
                    av = cj.st("mpd", [up(p, ci.get("-. %s e. N" % TG), "-. %s e. N" % TG, [ci.H, cj.H]), hp2], "A. v e. %s %s" % (COt, VB2("v")))
                    g2C = gco_2c(cj, chj, bk, bB2)
                    rf2 = child_rf(G0, ce, cj, chj, A2, G2, cnd2, kk, bB2, a2V)
                    rf2j = cg(p, cj, rf2, frm(jj, "%s = %s" % (J2, J1), ce.H, chj), J2, J1, "%s = %s" % (RF(g2bk), TGK("D", J2, kk)))
                    assert RF(g2bk).replace(J2, J1) == RF(g2bk)
                    ka = cj.st("syl", [fa, p.st("!cong", [], "( %s = %s -> %s = %s )" % (FBa, gbk, KTO(FBa), KTO(gbk)))], "%s = %s" % (KTO(FBa), KTO(gbk)))
                    k2 = cj.st("syl", [f2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (FB2, g2bk, KTO(FB2), KTO(g2bk)))], "%s = %s" % (KTO(FB2), KTO(g2bk)))
                    kq = cj.st("eqtr3d", [ka, cj.st("eqtrd", [cj.get(KQ), k2], "%s = %s" % (KTO(FBa), KTO(g2bk)))], "%s = %s" % (KTO(gbk), KTO(g2bk)))
                    inst = rsp_at(p, cj, "v", g2bk, COt, VB2, av, g2C)
                    eq = cj.st("mpd", [cj.st("jca", [rf2j, cj.st("eqcomd", [kq], "%s = %s" % (KTO(g2bk), KTO(gbk)))], "( %s = %s /\\ %s = %s )" % (RF(g2bk), TG, KTO(g2bk), KTO(gbk))), inst],
                                   "%s = %s" % (g2bk, gbk))
                    fq = cj.st("eqtr4d", [fa, cj.st("eqtrd", [f2, eq], "%s = %s" % (FB2, gbk))], "%s = %s" % (FBa, FB2))
                    r1 = p.st("ex", [fq], "( %s -> ( %s -> %s = %s ) )" % (ci.H, KQ, FBa, FB2))
                    return p.st("ex", [r1], "( %s -> ( -. %s e. N -> ( %s -> %s = %s ) ) )" % (ck.H, TG, KQ, FBa, FB2))
                assert tinst(IB, {"k": kk}) == "( -. %s e. N -> ( %s -> %s = %s ) )" % (TG, KQ, FBa, FB2)
                fI[IHi] = ral_intro(p, ce, "k", kk, RPJ1, lambda k: tinst(IB, {"k": k}), in_k)
                miss = kasm.missing(ce, HI1, fI)
                assert not miss, [x[:150] for x in miss]
                ki = kasm.apply(p, ce, "ktoinj1", HI1, tinst(KTOINJ1_C, MAPI), fI)
                FBk = lambda k: "( %s \" { <. %s , (/) >. } ) = ( %s \" { <. %s , (/) >. } )" % (LL, k, LL2, k)
                assert tinst(KTOINJ1_C, MAPI) == "( a = %s /\\ A. k e. %s %s )" % (A2, RPJ1, FBk("k"))
                aq = ce.st("simpld", [ki], "a = %s" % A2)
                fbq = ce.st("simprd", [ki], "A. k e. %s %s" % (RPJ1, FBk("k")))
                # the same children
                yv = fresh2(1, ce.H, LL2, HI)[0]
                MB0 = dict(MAPa, P=yv)

                def in_y(cy):
                    chy = che + [cy.H]
                    yB = cy.get("%s e. %s" % (yv, BA))
                    HB = tinst(KBR0ALL_H, MB0)
                    nb = set(leaves_of(HB))
                    fb = dict((k, frm(v, k, cn.H, chy)) for k, v in fx_a.items() if k in nb)
                    fb["%s e. %s" % (yv, BA)] = yB
                    kb = kasm.apply(p, cy, "kbr0all", HB, tinst(KBR0ALL_C, MB0), fb)
                    Y1 = "( 1st ` %s )" % yv
                    YQ = "%s = <. %s , (/) >." % (yv, Y1)
                    assert tinst(KBR0ALL_C, MB0) == "( %s e. %s /\\ %s )" % (Y1, RPJ1, YQ)
                    f1 = rsp_at(p, cy, "k", Y1, RPJ1, FBk, up(p, fbq, "A. k e. %s %s" % (RPJ1, FBk("k")), [ce.H, cy.H]), cy.st("simpld", [kb], "%s e. %s" % (Y1, RPJ1)))
                    YY = "( %s \" { %s } ) = ( %s \" { %s } )" % (LL, yv, LL2, yv)
                    yy = cy.st("mpbird", [f1, cy.st("syl", [cy.st("simprd", [kb], YQ), p.st("!cong", [], "( %s -> ( %s <-> %s ) )" % (YQ, YY, FBk(Y1)))], "( %s <-> %s )" % (YY, FBk(Y1)))], YY)
                    yB2 = cy.st("mpbid", [yB, cy.st("syl", [up(p, aq, "a = %s" % A2, [ce.H, cy.H]), p.st("!cong", [], "( a = %s -> ( %s e. %s <-> %s e. %s ) )" % (A2, yv, BA, yv, BA2))],
                                                    "( %s e. %s <-> %s e. %s )" % (yv, BA, yv, BA2))], "%s e. %s" % (yv, BA2))
                    return cy.st("eqtr3d", [beta(cy, "g", "a", yv, yB), cy.st("eqtrd", [yy, beta(cy, G2, A2, yv, yB2)], "( %s \" { %s } ) = ( %s ` %s )" % (LL, yv, G2, yv))],
                                 "( g ` %s ) = ( %s ` %s )" % (yv, G2, yv))
                aly = ral_intro(p, ce, "y", yv, BA, lambda y: "( g ` %s ) = ( %s ` %s )" % (y, G2, y), in_y)
                LM = "LamL y e. %s ( %s ` y )" % (BA, G2)
                le = ce.st("syl", [aly, p.st("lamleq", [], "( A. y e. %s ( g ` y ) = ( %s ` y ) -> %s = %s )" % (BA, G2, LL, LM))], "%s = %s" % (LL, LM))
                le2 = ce.st("syl", [aq, p.st("!cong", [], "( a = %s -> %s = %s )" % (A2, LM, LL2))], "%s = %s" % (LM, LL2))
                tt = ce.st("oveq12d", [aq, ce.st("eqtrd", [le, le2], "%s = %s" % (LL, LL2))], "%s = %s" % (T0, T1))
                res = ce.st("eqtr4d", [vq, tt], "%s = %s" % (vv, T0))
                r1 = p.st("ex", [res], "( %s -> ( %s = %s -> %s = %s ) )" % (cu.H, vv, T1, vv, T0))
                r2 = p.st("ex", [r1], "( %s -> ( ( %s e. %s /\\ %s e. %s ) -> ( %s = %s -> %s = %s ) ) )" % (cw.H, A2, LBt, G2, WB, vv, T1, vv, T0))
                r3 = p.st("rexlimdvv", [r2], "( %s -> ( %s -> %s = %s ) )" % (cw.H, EX2, vv, T0))
                rw = cw.st("mpd", [ex2, r3], "%s = %s" % (vv, T0))
                return p.st("ex", [rw], "( %s -> %s )" % (cv.H, VB(vv)))
            alv = ral_intro(p, cn, "v", vv, COt, VB, in_v)
            imp = p.st("ex", [alv], "( %s -> %s )" % (cc.H, HIO))
            bi = cc.st("syl", [rx1, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (RA1, O1, HIA, HIO))], "( %s <-> %s )" % (HIA, HIO))
            hia = cc.st("mpbird", [imp, bi], HIA)
            tH = cc.st("mpbird", [hia, cc.st("a1i", [elT3], "( %s e. %s <-> %s )" % (T0, HI, HIA))], "%s e. %s" % (T0, HI))
            tI = cc.st("elind", [tC, tH], "%s e. %s" % (T0, CI))
            return p.st("ex", [tI], "( %s -> %s )" % (cg_.H, BODY))
        return ral_intro(p, ca, "g", "g", "( %s ^m %s )" % (CI, BA), lambda gg: BODY, in_g)
    cl = ral_intro(p, c, "a", "a", LBt, lambda a: "A. g e. ( %s ^m %s ) %s" % (CI, BA, BODY), in_a)
    c.st("syl2anc", [G0.sH1, cl, p.st("kmcoind", [], "( ( %s /\\ %s ) -> %s C_ %s )" % (G0.H1, CL, COt, HI))], KTOINJ_C)
    p.done()


if __name__ == "__main__":
    gen_ktoinj()
    open("k67c.msrc", "w").write("\n".join(kh.L) + "\n")
