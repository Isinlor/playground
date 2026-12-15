#!/usr/bin/env python3
"""v2 (k92, fourteenth part): ktwinj, ` KTw ` 's injectivity.  With the
auxiliary constructors of one former sent to distinct recorded
constructors ( ` MINJ ` ), two coherent trees of the same auxiliary former
with the same image under ` KTw ` are equal: ` kmcoind ` over the class
` HI ` of trees determined by their image among the trees of their former
(k67c's ` ktoinj ` ).  At a label ` a ` with children ` g ` and another tree
` ( A2 LWm LL2 ) ` of the same former: when the former is in ` K ` both
images are trees ( ` ktwin1b ` ), whose roots ( ` lwmroot2 ` , ` opth ` ) give
the same recorded constructor, hence the same constructor ( ` MINJ ` ), and
the same converted fields, and whose children ( ` lwmfun ` ) give the same
images under ` Q ` of the children at the fields targeting the former;
otherwise both images are pairs ( ` ktwin1a ` , ` opth ` , ` kcvwq ` ).  Then
` ktwinj1 ` gives the same label and children (the children by the
induction hypothesis at the auxiliary fields), ` kbr0all ` covering every
branch.  Writes k92n.msrc."""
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
from k66b import (HC, LBt, BRt, WTt, COt, RXt, CXt, RF, BAa, LLa, CONDa, Glob, child_rf, top_op, fst_pair)
from k67a import KBR0ALL_H, KBR0ALL_C
from k67c import MINJ, fresh2
import k92b
from k92a import SELF
from k92c import BRH, TREES
from k92k import KCVWQ_H, KCVWQ
from k92c import CVG as CVW
from k92f import CVQ, ZN
from k92l import KTWIN_H, KTWIN_C, HS, QTW, tree_facts, case_a, case_b
from k92m import KTWINJ1_H, KTWINJ1_C, TUEQ, IHC, IHS, SV, TW as TWI
from k42d import fJ as fJ0
from k92l import NLA, NALLA, SUBm
del kh.L[:]

KTW = k92b.KTW
HIP = lambda w: "( -. %s e. N -> A. v e. %s ( ( %s = %s /\\ %s = %s ) -> v = %s ) )" % (RF(w), COt, RF("v"), RF(w), KTW("v"), KTW(w), w)
HI = "{ w | %s }" % HIP("w")
KTWINJ_H = (KTWIN_H, MINJ)
KTWINJ_C = "%s C_ %s" % (COt, HI)


def split_lwm(t):
    """the label and the children of the tree written ( L LWm C )"""
    tk = t.split()
    assert tk[0] == "(" and tk[-1] == ")"
    d = 0
    for i in range(1, len(tk) - 1):
        d += (tk[i] in ("(", "<.", "{")) - (tk[i] in (")", ">.", "}"))
        if d == 0 and tk[i] == "LWm":
            return " ".join(tk[1:i]), " ".join(tk[i + 1:-1])
    raise ValueError(t[:200])


def lam_ex(p, CH, BA, LZ):
    """|- CH e. _V for CH = LamL y e. ( S X. { (/) } ) ( GL \" { y } ) with GL = LamL x e. BA ( Q ` ( LZ \" { x } ) )"""
    tk = CH.split()
    assert tk[:4] == ["LamL", "y", "e.", "("]
    GLs = "LamL x e. %s ( Q ` ( %s \" { x } ) )" % (BA, LZ)
    SX = CH[len("LamL y e. "):CH.index(" ( %s \" { y } )" % GLs)]
    assert CH == "LamL y e. %s ( %s \" { y } )" % (SX, GLs)
    S_ = SX[2:-len(" X. { (/) } )")]
    assert SX == "( %s X. { (/) } )" % S_
    baV = p.st("imaex", [p.st("fvex", [], "%s e. _V" % BRt)], "%s e. _V" % BA)
    qv = p.st("rgenw", [p.st("fvex", [], "( Q ` ( %s \" { x } ) ) e. _V" % LZ)], "A. x e. %s ( Q ` ( %s \" { x } ) ) e. _V" % (BA, LZ))
    glV = p.st("mp2an", [baV, qv, p.st("lamlex", [], "( ( %s e. _V /\\ A. x e. %s ( Q ` ( %s \" { x } ) ) e. _V ) -> %s e. _V )" % (BA, BA, LZ, GLs))], "%s e. _V" % GLs)
    gi = p.st("rgenw", [p.st("ax-mp", [glV, p.st("imaexg", [], "( %s e. _V -> ( %s \" { y } ) e. _V )" % (GLs, GLs))], "( %s \" { y } ) e. _V" % GLs)], "A. y e. %s ( %s \" { y } ) e. _V" % (SX, GLs))
    sV = p.st("xpex", [p.st("rabex", [p.st("fvex", [], "%s e. _V" % S_.split(" | ")[0][len("{ k e. "):])], "%s e. _V" % S_), p.st("snex", [], "{ (/) } e. _V")], "%s e. _V" % SX)
    return p.st("mp2an", [sV, gi, p.st("lamlex", [], "( ( %s e. _V /\\ A. y e. %s ( %s \" { y } ) e. _V ) -> %s e. _V )" % (SX, SX, GLs, CH))], "%s e. _V" % CH)


def gen_ktwinj():
    p = P("ktwinj", "v2: ` KTw ` is injective on the coherent trees of each auxiliary former of the auxiliary block.")
    c = Ctx(p, KTWINJ_H)
    g = c.get
    assert not set(c.H.split()) & set(["a", "g"])
    G0 = Glob(p, c)
    kin = kasm.apply(p, c, "ktwin", KTWIN_H, KTWIN_C, {})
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
    VB = lambda v: "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (RF(v), O1, KTW(v), KTW(T0), v, T0)
    assert HIO == "( -. %s e. N -> A. v e. %s %s )" % (O1, COt, VB("v"))

    def rx_first(cx, chx, a, aVl):
        RXB = MRXbody("D", "S", "T", "Z", a)
        Lx = lambda lab, st: up(p, lab, st, chx)
        rxv = cx.st("syl2anc", [cx.st("jca", [Lx(G0.vD, "D e. _V"), Lx(G0.vS, "S e. _V")], "( D e. _V /\\ S e. _V )"),
                                cx.st("3jca", [Lx(G0.vT, "T e. _V"), Lx(G0.vZ, "Z e. _V"), cx.st("a1i", [aVl], "%s e. _V" % a)], "( T e. _V /\\ Z e. _V /\\ %s e. _V )" % a),
                                p.st("kmrxval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) ) -> %s = %s )" % (a, RXt(a), RXB))],
                     "%s = %s" % (RXt(a), RXB))
        assert top_op(RXB)[0] == Os("( 1st ` %s )" % a)
        return fst_pair(p, cx, rxv, RXt(a), RXB)

    def beta(cv, gn, an, v, vB, y="y"):
        """( LLa ( an , gn , y ) " { v } ) = ( gn ` v ) from vB : v e. BAa ( an )"""
        L_ = LLa(an, gn, y)
        return cv.st("syl", [vB, p.st("lamlbeta", [p.st("!cong", [], "( %s = %s -> ( %s ` %s ) = ( %s ` %s ) )" % (y, v, gn, y, gn, v))], "( %s e. %s -> ( %s \" { %s } ) = ( %s ` %s ) )" % (v, BAa(an), L_, v, gn, v))],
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
            cn = Ctx(p, (cc.t, "-. %s e. N" % O1))
            chn = chc + [cn.H]
            nO = cn.get("-. %s e. N" % O1)
            gfn = up(p, gf, "g : %s --> %s" % (BA, CI), [cc.H, cn.H])
            cndn = up(p, cnd, CONDg, [cc.H, cn.H])

            def frm(lab, st, hx, chain):
                return up(p, lab, st, chain[chain.index(hx):])

            def gI(cx2, chain, v, vB):
                return cx2.st("ffvelcdmd", [frm(gfn, "g : %s --> %s" % (BA, CI), cn.H, chain), vB], "( g ` %s ) e. %s" % (v, CI))
            gco_a = lambda cv, v, vB: cv.st("elin1d", [gI(cv, chn + [cv.H], v, vB)], "( g ` %s ) e. %s" % (v, COt))
            memb_a = lambda cv, v, vB: cv.st("sseldd", [up(p, kin, KTWIN_C, chn + [cv.H]), gco_a(cv, v, vB)], "( g ` %s ) e. %s" % (v, HS))
            labs = {"aV": aV, "aL": up(p, aL, "a e. %s" % LBt, [cc.H, cn.H]), "cnd": cndn, "nO": nO, "tC": up(p, tC, "%s e. %s" % (T0, COt), [cc.H, cn.H]), "gco": gco_a}
            T1 = tree_facts(G0, cn, chn, "a", "g", labs, memb_a)
            LZ1 = T1["LZ"]
            TZ1 = T1["TZ"]
            vv, A2, G2 = fresh2(3, cn.H, HI, HS, LL, "x y z")
            BA2 = BAa(A2)
            LL2 = LLa(A2, G2, "y")
            T1t = "( %s LWm %s )" % (A2, LL2)
            J2 = "( 1st ` %s )" % A2
            WB = "( %s ^m %s )" % (WTt, BA2)
            EX2 = "E. %s e. %s E. %s e. %s %s = %s" % (A2, LBt, G2, WB, vv, T1t)
            VH = "( %s = %s /\\ %s = %s )" % (RF(vv), O1, KTW(vv), KTW(T0))

            def in_v(cv):
                vC = cv.get("%s e. %s" % (vv, COt))
                cw = Ctx(p, (cv.t, VH))
                chw = chn + [cv.H, cw.H]
                rfv, ktv = cw.st("simpld", [cw.get(VH)], "%s = %s" % (RF(vv), O1)), cw.st("simprd", [cw.get(VH)], "%s = %s" % (KTW(vv), KTW(T0)))
                vW = cw.st("sseldd", [up(p, G0.cos, "%s C_ %s" % (COt, WTt), chw), up(p, vC, "%s e. %s" % (vv, COt), [cv.H, cw.H])], "%s e. %s" % (vv, WTt))
                lwi = p.st("lwtinv", [p.st("fvex", [], "%s e. _V" % LBt), brV], "( %s e. %s -> %s )" % (vv, WTt, EX2))
                ex2 = cw.st("syl", [vW, lwi], EX2)
                cu = Ctx(p, (cw.t, ("%s e. %s" % (A2, LBt), "%s e. %s" % (G2, WB))))
                ce = Ctx(p, (cu.t, "%s = %s" % (vv, T1t)))
                che = chw + [cu.H, ce.H]
                a2L = up(p, cu.get("%s e. %s" % (A2, LBt)), "%s e. %s" % (A2, LBt), [cu.H, ce.H])
                vq = ce.get("%s = %s" % (vv, T1t))
                t1C = ce.st("eqeltrrd", [vq, frm(vC, "%s e. %s" % (vv, COt), cv.H, che)], "%s e. %s" % (T1t, COt))
                a2V = p.st("vex", [], "%s e. _V" % A2)
                LV2 = p.st("lwtftex", [brV], "%s e. _V" % LL2)
                KCIH = "( %s /\\ ( %s e. _V /\\ %s e. _V ) /\\ %s e. %s )" % (G0.H1, A2, LL2, T1t, COt)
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
                RF2 = "( 1st ` %s )" % RXt(A2)
                rt2 = p.st("lwmroot2", [a2V, LV2], "%s = %s" % (ROOT(T1t), A2))
                rfa = ce.st("a1i", [p.st("ax-mp", [rt2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (ROOT(T1t), A2, RF(T1t), RF2))], "%s = %s" % (RF(T1t), RF2))], "%s = %s" % (RF(T1t), RF2))
                rfb = ce.st("eqtr3d", [ce.st("syl", [vq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (vv, T1t, RF(vv), RF(T1t)))], "%s = %s" % (RF(vv), RF(T1t))),
                                       frm(rfv, "%s = %s" % (RF(vv), O1), cw.H, che)], "%s = %s" % (RF(T1t), O1))
                rf1 = ce.st("eqtr3d", [rfa, rfb], "%s = %s" % (RF2, O1))
                os2 = ce.st("eqtr3d", [rx_first(ce, che, A2, a2V), rf1], "%s = %s" % (Os(J2), O1))
                nO2 = ce.st("mtbird", [frm(nO, "-. %s e. N" % O1, cn.H, che),
                                       ce.st("syl", [os2, p.st("!cong", [], "( %s = %s -> ( %s e. N <-> %s e. N ) )" % (Os(J2), O1, Os(J2), O1))], "( %s e. N <-> %s e. N )" % (Os(J2), O1))], "-. %s e. N" % Os(J2))
                gco_2 = lambda cx2, v, vB: gco_2c(cx2, che + [cx2.H], v, vB)
                memb_2 = lambda cx2, v, vB: cx2.st("sseldd", [up(p, kin, KTWIN_C, che + [cx2.H]), gco_2(cx2, v, vB)], "( %s ` %s ) e. %s" % (G2, v, HS))
                labs2 = {"aV": a2V, "aL": a2L, "cnd": cnd2, "nO": nO2, "tC": t1C, "gco": gco_2}
                T2 = tree_facts(G0, ce, che, A2, G2, labs2, memb_2)
                LZ2, TZ2 = T2["LZ"], T2["TZ"]
                # the two images agree ( z-form )
                k10 = ce.st("eqtr3d", [ce.st("syl", [vq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (vv, T1t, KTW(vv), KTW(T1t)))], "%s = %s" % (KTW(vv), KTW(T1t))),
                                       frm(ktv, "%s = %s" % (KTW(vv), KTW(T0)), cw.H, che)], "%s = %s" % (KTW(T1t), KTW(T0)))
                z1 = ce.st("a1i", [p.st("ax-mp", [T1["yz"], p.st("!cong", [], "( %s = %s -> %s = %s )" % (LL, LZ1, KTW(T0), KTW(TZ1)))], "%s = %s" % (KTW(T0), KTW(TZ1)))], "%s = %s" % (KTW(T0), KTW(TZ1)))
                z2 = ce.st("a1i", [p.st("ax-mp", [T2["yz"], p.st("!cong", [], "( %s = %s -> %s = %s )" % (LL2, LZ2, KTW(T1t), KTW(TZ2)))], "%s = %s" % (KTW(T1t), KTW(TZ2)))], "%s = %s" % (KTW(T1t), KTW(TZ2)))
                kz = ce.st("eqtr3d", [z2, ce.st("eqtrd", [k10, z1], "%s = %s" % (KTW(T1t), KTW(TZ1)))], "%s = %s" % (KTW(TZ2), KTW(TZ1)))
                j1M = frm(T1["jm"], "%s e. %s" % (J1, Mm), cn.H, che)
                j2M = T2["jm"]
                MB = lambda m: "A. n e. %s ( ( -. %s e. N /\\ ( %s = %s /\\ ( M ` %s ) = ( M ` n ) ) ) -> %s = n )" % (Mm, Os(m), Os(m), Os("n"), m, m)
                assert MINJ == "A. m e. %s %s" % (Mm, MB("m"))
                NB = lambda n: "( ( -. %s e. N /\\ ( %s = %s /\\ ( M ` %s ) = ( M ` %s ) ) ) -> %s = %s )" % (Os(J2), Os(J2), Os(n), J2, n, J2, n)

                def same_j(cx2, chain, mj):
                    """( cx2.H -> J2 = J1 ) from mj : ( M ` J2 ) = ( M ` J1 )"""
                    m1 = rsp_at(p, cx2, "m", J2, Mm, MB, up(p, g(MINJ), MINJ, chain), frm(j2M, "%s e. %s" % (J2, Mm), ce.H, chain))
                    m2 = rsp_at(p, cx2, "n", J1, Mm, NB, m1, frm(j1M, "%s e. %s" % (J1, Mm), ce.H, chain))
                    PRE = "( -. %s e. N /\\ ( %s = %s /\\ ( M ` %s ) = ( M ` %s ) ) )" % (Os(J2), Os(J2), O1, J2, J1)
                    pre = cx2.st("jca", [frm(nO2, "-. %s e. N" % Os(J2), ce.H, chain), cx2.st("jca", [frm(os2, "%s = %s" % (Os(J2), O1), ce.H, chain), mj], "( %s = %s /\\ ( M ` %s ) = ( M ` %s ) )" % (Os(J2), O1, J2, J1))], PRE)
                    return cx2.st("mpd", [pre, m2], "%s = %s" % (J2, J1))

                MAPI = {"X": "a", "F": LZ1, "G": T1["GLz"], "P": A2, "H": LZ2, "V": T2["GLz"], "J": J1}
                HI1 = tinst(KTWINJ1_H, MAPI)
                need = set(leaves_of(HI1))
                RPJ1 = tinst(RPJ, MAPI)
                kk = fresh2(1, ce.H, tinst(IHC, MAPI), HI)[0]
                TG = TGK("D", J1, kk)
                bk = "<. %s , (/) >." % kk
                FBa, FB2 = "( %s \" { %s } )" % (LZ1, bk), "( %s \" { %s } )" % (LZ2, bk)
                gbk, g2bk = "( g ` %s )" % bk, "( %s ` %s )" % (G2, bk)
                BRB = lambda an: lambda k: "<. %s , (/) >. e. %s" % (k, BAa(an))
                BRa = tinst(BRH, T1["MAP"])
                BR2 = tinst(BRH, T2["MAP"])
                assert BRa == "A. k e. %s %s" % (RPJ1, BRB("a")("k")) and BR2.replace(J2, J1) == "A. k e. %s %s" % (RPJ1, BRB(A2)("k"))

                def ihc(cx2, chain, jj):
                    """( cx2.H -> IHC at MAPI ) : the children at the auxiliary fields are determined by their images under Q"""
                    IHi = tinst(IHC, MAPI)
                    IB = IHi[len("A. k e. %s " % RPJ1):]
                    assert IHi == "A. k e. %s %s" % (RPJ1, IB)
                    KQ = "( Q ` %s ) = ( Q ` %s )" % (FBa, FB2)
                    br2 = cg(p, cx2, frm(T2["fx"][BR2], BR2, ce.H, chain), jj, J2, J1, BR2)

                    def in_k(ck):
                        kR = ck.get("%s e. %s" % (kk, RPJ1))
                        ci = Ctx(p, (ck.t, "-. %s e. N" % TG))
                        cj = Ctx(p, (ci.t, KQ))
                        chj = chain + [ck.H, ci.H, cj.H]
                        kRj = up(p, kR, "%s e. %s" % (kk, RPJ1), [ck.H, ci.H, cj.H])
                        bBa = rsp_at(p, cj, "k", kk, RPJ1, BRB("a"), frm(T1["fx"][BRa], BRa, cn.H, chj), kRj)
                        bB2 = rsp_at(p, cj, "k", kk, RPJ1, BRB(A2), up(p, br2, BR2.replace(J2, J1), [cx2.H, ck.H, ci.H, cj.H]), kRj)
                        fa = beta(cj, "g", "a", bk, bBa, "z")
                        f2 = beta(cj, G2, A2, bk, bB2, "z")
                        gH = cj.st("elin2d", [gI(cj, chj, bk, bBa)], "%s e. %s" % (gbk, HI))
                        el = cj.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % gbk),
                                                          p.st("elabg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (gbk, HIP("w"), HIP(gbk)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (gbk, gbk, HI, HIP(gbk)))],
                                           "( %s e. %s <-> %s )" % (gbk, HI, HIP(gbk)))], "( %s e. %s <-> %s )" % (gbk, HI, HIP(gbk)))
                        hp = cj.st("mpbid", [gH, el], HIP(gbk))
                        rfg = child_rf(G0, cn, cj, chj, "a", "g", cndn, kk, bBa, aV)
                        HP2 = HIP(gbk).replace(RF(gbk), TG)
                        hp2 = cj.st("mpbid", [hp, cj.st("syl", [rfg, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (RF(gbk), TG, HIP(gbk), HP2))], "( %s <-> %s )" % (HIP(gbk), HP2))], HP2)
                        VB2 = lambda v: "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (RF(v), TG, KTW(v), KTW(gbk), v, gbk)
                        assert HP2 == "( -. %s e. N -> A. v e. %s %s )" % (TG, COt, VB2("v"))
                        av = cj.st("mpd", [up(p, ci.get("-. %s e. N" % TG), "-. %s e. N" % TG, [ci.H, cj.H]), hp2], "A. v e. %s %s" % (COt, VB2("v")))
                        g2C = gco_2c(cj, chj, bk, bB2)
                        rf2 = child_rf(G0, ce, cj, chj, A2, G2, cnd2, kk, bB2, a2V)
                        rf2j = cg(p, cj, rf2, up(p, jj, "%s = %s" % (J2, J1), [cx2.H, ck.H, ci.H, cj.H]), J2, J1, "%s = %s" % (RF(g2bk), TGK("D", J2, kk)))
                        gaT = cj.st("sseldd", [up(p, G0.cos, "%s C_ %s" % (COt, WTt), chj), cj.st("elin1d", [gI(cj, chj, bk, bBa)], "%s e. %s" % (gbk, COt))], "%s e. %s" % (gbk, TREES))
                        g2T = cj.st("sseldd", [up(p, G0.cos, "%s C_ %s" % (COt, WTt), chj), g2C], "%s e. %s" % (g2bk, TREES))
                        QT = lambda w: "( Q ` %s ) = %s" % (w, KTW(w))
                        qa = rsp_at(p, cj, "w", gbk, TREES, QT, up(p, g(QTW), QTW, chj), gaT)
                        q2 = rsp_at(p, cj, "w", g2bk, TREES, QT, up(p, g(QTW), QTW, chj), g2T)
                        ka = cj.st("syl", [fa, p.st("!cong", [], "( %s = %s -> ( Q ` %s ) = ( Q ` %s ) )" % (FBa, gbk, FBa, gbk))], "( Q ` %s ) = ( Q ` %s )" % (FBa, gbk))
                        k2 = cj.st("syl", [f2, p.st("!cong", [], "( %s = %s -> ( Q ` %s ) = ( Q ` %s ) )" % (FB2, g2bk, FB2, g2bk))], "( Q ` %s ) = ( Q ` %s )" % (FB2, g2bk))
                        kq0 = cj.st("eqtr3d", [ka, cj.st("eqtrd", [cj.get(KQ), k2], "( Q ` %s ) = ( Q ` %s )" % (FBa, g2bk))], "( Q ` %s ) = ( Q ` %s )" % (gbk, g2bk))
                        kq = cj.st("eqtr3d", [qa, cj.st("eqtrd", [kq0, q2], "( Q ` %s ) = %s" % (gbk, KTW(g2bk)))], "%s = %s" % (KTW(gbk), KTW(g2bk)))
                        inst = rsp_at(p, cj, "v", g2bk, COt, VB2, av, g2C)
                        eq = cj.st("mpd", [cj.st("jca", [rf2j, cj.st("eqcomd", [kq], "%s = %s" % (KTW(g2bk), KTW(gbk)))], "( %s = %s /\\ %s = %s )" % (RF(g2bk), TG, KTW(g2bk), KTW(gbk))), inst],
                                       "%s = %s" % (g2bk, gbk))
                        fq = cj.st("eqtr4d", [fa, cj.st("eqtrd", [f2, eq], "%s = %s" % (FB2, gbk))], "%s = %s" % (FBa, FB2))
                        r1 = p.st("ex", [fq], "( %s -> ( %s -> %s = %s ) )" % (ci.H, KQ, FBa, FB2))
                        return p.st("ex", [r1], "( %s -> ( -. %s e. N -> ( %s -> %s = %s ) ) )" % (ck.H, TG, KQ, FBa, FB2))
                    assert tinst(IB, {"k": kk}) == "( -. %s e. N -> ( ( Q ` %s ) = ( Q ` %s ) -> %s = %s ) )" % (TG, FBa, FB2, FBa, FB2)
                    return ral_intro(p, cx2, "k", kk, RPJ1, lambda k: tinst(IB, {"k": k}), in_k)

                def inj1(cx2, chain, jj, tuq, ihs):
                    """ktwinj1 in cx2 (chain from ce) with jj : J2 = J1 , tuq : TUEQ at MAPI , ihs : IHS at MAPI"""
                    fI = {"%s = %s" % (J2, J1): jj}
                    for k, v in T1["fz"].items():
                        if k in need and k not in fI:
                            fI[k] = frm(v, k, cn.H, chain)
                    for k, v in T2["fz"].items():
                        k1 = k.replace(J2, J1)
                        if k1 in need and k1 not in fI:
                            v2 = frm(v, k, ce.H, chain)
                            fI[k1] = v2 if k1 == k else cg(p, cx2, v2, jj, J2, J1, k)
                    fI[tinst(TUEQ, MAPI)] = tuq
                    fI[tinst(IHS, MAPI)] = ihs
                    fI[tinst(IHC, MAPI)] = ihc(cx2, chain, jj)
                    miss = kasm.missing(cx2, HI1, fI)
                    assert not miss, [x[:150] for x in miss]
                    return kasm.apply(p, cx2, "ktwinj1", HI1, tinst(KTWINJ1_C, MAPI), fI)

                # the former has a Step 4b container
                cbk = Ctx(p, (ce.t, "%s e. K" % O1))
                chb = che + [cbk.H]
                oK = cbk.get("%s e. K" % O1)
                oK2 = cbk.st("eqeltrd", [up(p, os2, "%s = %s" % (Os(J2), O1), [ce.H, cbk.H]), oK], "%s e. K" % Os(J2))
                rb1, _k1, VB1 = case_b(G0, T1, cbk, chn[chn.index(cn.H):] + [cv.H, cw.H, cu.H, ce.H, cbk.H], oK, frm(nO, "-. %s e. N" % O1, cn.H, chb))
                rb2, _k2, VB2 = case_b(G0, T2, cbk, [ce.H, cbk.H], oK2, up(p, nO2, "-. %s e. N" % Os(J2), [ce.H, cbk.H]))
                vb1 = cbk.st("simpld", [rb1], "%s = %s" % (KTW(TZ1), VB1))
                vb2 = cbk.st("simpld", [rb2], "%s = %s" % (KTW(TZ2), VB2))
                pvb = cbk.st("eqtr3d", [vb2, cbk.st("eqtrd", [up(p, kz, "%s = %s" % (KTW(TZ2), KTW(TZ1)), [ce.H, cbk.H]), vb1], "%s = %s" % (KTW(TZ2), VB1))], "%s = %s" % (VB2, VB1))
                LB1, CH1 = split_lwm(VB1)
                LB2, CH2 = split_lwm(VB2)
                lb1V, lb2V = p.st("opex", [], "%s e. _V" % LB1), p.st("opex", [], "%s e. _V" % LB2)
                ch1V, ch2V = lam_ex(p, CH1, T1["BA"], LZ1), lam_ex(p, CH2, T2["BA"], LZ2)
                r1 = p.st("lwmroot2", [lb1V, ch1V], "%s = %s" % (ROOT(VB1), LB1))
                r2 = p.st("lwmroot2", [lb2V, ch2V], "%s = %s" % (ROOT(VB2), LB2))
                lbq = cbk.st("eqtr3d", [cbk.st("a1i", [r2], "%s = %s" % (ROOT(VB2), LB2)),
                                        cbk.st("eqtrd", [cbk.st("syl", [pvb, p.st("!cong", [], "( %s = %s -> %s = %s )" % (VB2, VB1, ROOT(VB2), ROOT(VB1)))], "%s = %s" % (ROOT(VB2), ROOT(VB1))),
                                                         cbk.st("a1i", [r1], "%s = %s" % (ROOT(VB1), LB1))], "%s = %s" % (ROOT(VB2), LB1))], "%s = %s" % (LB2, LB1))
                MJ2, TU2 = top_op(LB2)
                MJ1, TU1 = top_op(LB1)
                OPC = "( %s = %s /\\ %s = %s )" % (MJ2, MJ1, TU2, TU1)
                opb = cbk.st("sylib", [lbq, p.st("opth", [p.st("fvex", [], "%s e. _V" % MJ2), p.st("ovex", [], "%s e. _V" % TU2)], "( %s = %s <-> %s )" % (LB2, LB1, OPC))], OPC)
                assert MJ2 == "( M ` %s )" % J2 and MJ1 == "( M ` %s )" % J1
                jjb = same_j(cbk, chb, cbk.st("simpld", [opb], "%s = %s" % (MJ2, MJ1)))
                tub = cg(p, cbk, cbk.st("simprd", [opb], "%s = %s" % (TU2, TU1)), jjb, J2, J1, "%s = %s" % (TU2, TU1))
                TUi = tinst(TUEQ, MAPI)
                assert TUi == "%s = %s" % (TU1, TU2.replace(J2, J1))
                tuqb = cbk.st("eqcomd", [tub], TUi)
                f1 = p.st("lwmfun", [lb1V, ch1V], "( %s \" { 1o } ) = %s" % (VB1, CH1))
                f2_ = p.st("lwmfun", [lb2V, ch2V], "( %s \" { 1o } ) = %s" % (VB2, CH2))
                chq = cbk.st("eqtr3d", [cbk.st("a1i", [f2_], "( %s \" { 1o } ) = %s" % (VB2, CH2)),
                                        cbk.st("eqtrd", [cbk.st("imaeq1d", [pvb], "( %s \" { 1o } ) = ( %s \" { 1o } )" % (VB2, VB1)), cbk.st("a1i", [f1], "( %s \" { 1o } ) = %s" % (VB1, CH1))],
                                               "( %s \" { 1o } ) = %s" % (VB2, CH1))], "%s = %s" % (CH2, CH1))
                chq1 = cg(p, cbk, chq, jjb, J2, J1, "%s = %s" % (CH2, CH1))
                CH2j = CH2.replace(J2, J1)
                ihcb = ihc(cbk, chb, jjb)
                SELF1 = SELF("D", J1)
                IHSi = tinst(IHS, MAPI)
                IHSb = lambda j: "( %s \" { <. %s , (/) >. } ) = ( %s \" { <. %s , (/) >. } )" % (LZ1, j, LZ2, j)
                assert IHSi == "A. %s e. %s %s" % (SV, SELF1, IHSb(SV))
                jv = fresh2(1, cbk.H, IHSi, CH1, CH2j)[0]
                GL1, GL2 = T1["GLz"], T2["GLz"]
                assert GL2.replace(J2, J1) == GL2
                SX1 = "( %s X. { (/) } )" % SELF1
                assert CH1 == "LamL y e. %s ( %s \" { y } )" % (SX1, GL1) and CH2j == "LamL y e. %s ( %s \" { y } )" % (SX1, GL2)
                SCb = lambda k: "%s = %s" % (TGK("D", J1, k), O1)
                assert SELF1 == "{ k e. %s | %s }" % (RPJ1, SCb("k"))
                IHCi = tinst(IHC, MAPI)
                IB = IHCi[len("A. k e. %s " % RPJ1):]

                def in_s(cs):
                    chs = chb + [cs.H]
                    jS = cs.get("%s e. %s" % (jv, SELF1))
                    bj = "<. %s , (/) >." % jv
                    yS = cs.st("syl2anc", [jS, cs.st("a1i", [p.st("snid", [p.st("0ex", [], "(/) e. _V")], "(/) e. { (/) }")], "(/) e. { (/) }"),
                                           p.st("opelxpi", [], "( ( %s e. %s /\\ (/) e. { (/) } ) -> %s e. %s )" % (jv, SELF1, bj, SX1))], "%s e. %s" % (bj, SX1))
                    el = cs.st("sylib", [jS, p.st("elrab", [p.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (jv, SCb("k"), SCb(jv)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (jv, SELF1, jv, RPJ1, SCb(jv)))],
                               "( %s e. %s /\\ %s )" % (jv, RPJ1, SCb(jv)))
                    jR = cs.st("simpld", [el], "%s e. %s" % (jv, RPJ1))
                    tg = cs.st("simprd", [el], SCb(jv))
                    ba1 = rsp_at(p, cs, "k", jv, RPJ1, BRB("a"), frm(T1["fx"][BRa], BRa, cn.H, chs), jR)
                    ba2 = rsp_at(p, cs, "k", jv, RPJ1, BRB(A2), up(p, cg(p, cbk, frm(T2["fx"][BR2], BR2, ce.H, chb), jjb, J2, J1, BR2), BR2.replace(J2, J1), [cbk.H, cs.H]), jR)
                    LB_ = lambda CH, GL: cs.st("syl", [yS, p.st("lamlbeta", [p.st("!cong", [], "( y = %s -> ( %s \" { y } ) = ( %s \" { %s } ) )" % (bj, GL, GL, bj))],
                                                                  "( %s e. %s -> ( %s \" { %s } ) = ( %s \" { %s } ) )" % (bj, SX1, CH, bj, GL, bj))], "( %s \" { %s } ) = ( %s \" { %s } )" % (CH, bj, GL, bj))
                    GB_ = lambda GL, LZ_, BAx, bl: cs.st("syl", [bl, p.st("lamlbeta", [p.st("!cong", [], "( x = %s -> ( Q ` ( %s \" { x } ) ) = ( Q ` ( %s \" { %s } ) ) )" % (bj, LZ_, LZ_, bj))],
                                                                         "( %s e. %s -> ( %s \" { %s } ) = ( Q ` ( %s \" { %s } ) ) )" % (bj, BAx, GL, bj, LZ_, bj))], "( %s \" { %s } ) = ( Q ` ( %s \" { %s } ) )" % (GL, bj, LZ_, bj))
                    c1 = cs.st("eqtrd", [LB_(CH1, GL1), GB_(GL1, LZ1, T1["BA"], ba1)], "( %s \" { %s } ) = ( Q ` ( %s \" { %s } ) )" % (CH1, bj, LZ1, bj))
                    c2 = cs.st("eqtrd", [LB_(CH2j, GL2), GB_(GL2, LZ2, T2["BA"], ba2)], "( %s \" { %s } ) = ( Q ` ( %s \" { %s } ) )" % (CH2j, bj, LZ2, bj))
                    ci_ = cs.st("imaeq1d", [up(p, chq1, "%s = %s" % (CH2j, CH1), [cbk.H, cs.H])], "( %s \" { %s } ) = ( %s \" { %s } )" % (CH2j, bj, CH1, bj))
                    qq = cs.st("eqtr3d", [c1, cs.st("eqtr3d", [ci_, c2], "( %s \" { %s } ) = ( Q ` ( %s \" { %s } ) )" % (CH1, bj, LZ2, bj))], "( Q ` ( %s \" { %s } ) ) = ( Q ` ( %s \" { %s } ) )" % (LZ1, bj, LZ2, bj))
                    ih = rsp_at(p, cs, "k", jv, RPJ1, lambda k: tinst(IB, {"k": k}), up(p, ihcb, IHCi, [cbk.H, cs.H]), jR)
                    nt = cs.st("mtbird", [up(p, nO, "-. %s e. N" % O1, chs[chs.index(cn.H):]), cs.st("eleq1d", [tg], "( %s e. N <-> %s e. N )" % (TGK("D", J1, jv), O1))], "-. %s e. N" % TGK("D", J1, jv))
                    return cs.st("mpd", [qq, cs.st("mpd", [nt, ih], "( ( Q ` ( %s \" { %s } ) ) = ( Q ` ( %s \" { %s } ) ) -> %s )" % (LZ1, bj, LZ2, bj, IHSb(jv)))], IHSb(jv))
                ihsb = ral_intro(p, cbk, SV, jv, SELF1, IHSb, in_s)
                kib = inj1(cbk, chb, jjb, tuqb, ihsb)
                # the former has no Step 4b container
                cak = Ctx(p, (ce.t, "-. %s e. K" % O1))
                cha = che + [cak.H]
                noK = cak.get("-. %s e. K" % O1)
                noK2 = cak.st("mtbird", [noK, cak.st("eleq1d", [up(p, os2, "%s = %s" % (Os(J2), O1), [ce.H, cak.H])], "( %s e. K <-> %s e. K )" % (Os(J2), O1))], "-. %s e. K" % Os(J2))
                ra1, _k3, VA1 = case_a(G0, T1, cak, chn[chn.index(cn.H):] + [cv.H, cw.H, cu.H, ce.H, cak.H], noK, frm(nO, "-. %s e. N" % O1, cn.H, cha))
                ra2, _k4, VA2 = case_a(G0, T2, cak, [ce.H, cak.H], noK2, up(p, nO2, "-. %s e. N" % Os(J2), [ce.H, cak.H]))
                va1 = cak.st("simpld", [ra1], "%s = %s" % (KTW(TZ1), VA1))
                va2 = cak.st("simpld", [ra2], "%s = %s" % (KTW(TZ2), VA2))
                pva = cak.st("eqtr3d", [va2, cak.st("eqtrd", [up(p, kz, "%s = %s" % (KTW(TZ2), KTW(TZ1)), [ce.H, cak.H]), va1], "%s = %s" % (KTW(TZ2), VA1))], "%s = %s" % (VA2, VA1))
                MJa2, TUa2 = top_op(VA2)
                MJa1, TUa1 = top_op(VA1)
                OPA = "( %s = %s /\\ %s = %s )" % (MJa2, MJa1, TUa2, TUa1)
                opa = cak.st("sylib", [pva, p.st("opth", [p.st("fvex", [], "%s e. _V" % MJa2), p.st("ovex", [], "%s e. _V" % TUa2)], "( %s = %s <-> %s )" % (VA2, VA1, OPA))], OPA)
                jja = same_j(cak, cha, cak.st("simpld", [opa], "%s = %s" % (MJa2, MJa1)))
                tua = cg(p, cak, cak.st("simprd", [opa], "%s = %s" % (TUa2, TUa1)), jja, J2, J1, "%s = %s" % (TUa2, TUa1))
                CQa, CQb = tinst(CVQ(fJ0, ZN), MAPI), tinst(tinst(CVQ(fJ0, ZN), TWI), MAPI)
                CWa, CWb = tinst(CVW(fJ0, ZN), MAPI), tinst(tinst(CVW(fJ0, ZN), TWI), MAPI)
                fJ1 = tinst(fJ0, MAPI)
                assert TUa1 == "( %s KTu %s )" % (CQa, fJ1) and TUa2.replace(J2, J1) == "( %s KTu %s )" % (CQb, fJ1)
                assert TUi == "( %s KTu %s ) = ( %s KTu %s )" % (CWa, fJ1, CWb, fJ1)
                SFL = tinst(KCVWQ_H, MAPI)
                assert SFL == "%s = (/)" % SELF1
                lA = [l for l in NLA if l == KCVWQ_H][0]
                imA = rsp_at(p, cak, "m", J1, Mm, lambda m: "( ( -. %s e. N /\\ -. %s e. K ) -> %s )" % (Os(m), Os(m), tinst(lA, SUBm(m))), up(p, g(NALLA(lA)), NALLA(lA), cha), frm(j1M, "%s e. %s" % (J1, Mm), ce.H, cha))
                sf = cak.st("mpd", [cak.st("jca", [frm(nO, "-. %s e. N" % O1, cn.H, cha), noK], "( -. %s e. N /\\ -. %s e. K )" % (O1, O1)), imA], SFL)
                wq = kasm.apply(p, cak, "kcvwq", SFL, tinst(KCVWQ, MAPI), {SFL: sf})
                GWQ = tinst(KCVWQ, MAPI)
                qa_ = cak.st("syl", [wq, p.st("!cong", [], "( %s -> %s = %s )" % (GWQ, CWa, CQa))], "%s = %s" % (CWa, CQa))
                qb_ = cak.st("syl", [wq, p.st("!cong", [], "( %s -> %s = %s )" % (GWQ, CWb, CQb))], "%s = %s" % (CWb, CQb))
                ta = cak.st("oveq1d", [qa_], "( %s KTu %s ) = ( %s KTu %s )" % (CWa, fJ1, CQa, fJ1))
                tb = cak.st("oveq1d", [qb_], "( %s KTu %s ) = ( %s KTu %s )" % (CWb, fJ1, CQb, fJ1))
                tuqa = cak.st("eqtrd", [ta, cak.st("eqtr4d", [cak.st("eqcomd", [tua], "%s = %s" % (TUa1, TUa2.replace(J2, J1))), tb], "%s = ( %s KTu %s )" % (TUa1, CWb, fJ1))], TUi)
                r0 = p.st("ral0", [], "A. %s e. (/) %s" % (SV, IHSb(SV)))
                ihsa = cak.st("mpbird", [cak.st("a1i", [r0], "A. %s e. (/) %s" % (SV, IHSb(SV))),
                                         cak.st("syl", [sf, p.st("!cong", [], "( %s -> ( %s <-> A. %s e. (/) %s ) )" % (SFL, IHSi, SV, IHSb(SV)))], "( %s <-> A. %s e. (/) %s )" % (IHSi, SV, IHSb(SV)))], IHSi)
                kia = inj1(cak, cha, jja, tuqa, ihsa)
                KIC_ = tinst(KTWINJ1_C, MAPI)
                ki = p.st("pm2.61dan", [kib, kia], "( %s -> %s )" % (ce.H, KIC_))
                FBk = lambda k: "( %s \" { <. %s , (/) >. } ) = ( %s \" { <. %s , (/) >. } )" % (LZ1, k, LZ2, k)
                assert KIC_ == "( a = %s /\\ A. k e. %s %s )" % (A2, RPJ1, FBk("k"))
                aq = ce.st("simpld", [ki], "a = %s" % A2)
                fbq = ce.st("simprd", [ki], "A. k e. %s %s" % (RPJ1, FBk("k")))
                yv = fresh2(1, ce.H, LL2, HI, LZ1, LZ2, "x y z")[0]
                MB0 = dict(T1["MAP"], P=yv)

                def in_y(cy):
                    chy = che + [cy.H]
                    yB = cy.get("%s e. %s" % (yv, BA))
                    HB = tinst(KBR0ALL_H, MB0)
                    nb = set(leaves_of(HB))
                    fb = dict((k, frm(v, k, cn.H, chy)) for k, v in T1["fx"].items() if k in nb)
                    fb["%s e. %s" % (yv, BA)] = yB
                    kb = kasm.apply(p, cy, "kbr0all", HB, tinst(KBR0ALL_C, MB0), fb)
                    Y1 = "( 1st ` %s )" % yv
                    YQ = "%s = <. %s , (/) >." % (yv, Y1)
                    assert tinst(KBR0ALL_C, MB0) == "( %s e. %s /\\ %s )" % (Y1, RPJ1, YQ)
                    f1 = rsp_at(p, cy, "k", Y1, RPJ1, FBk, up(p, fbq, "A. k e. %s %s" % (RPJ1, FBk("k")), [ce.H, cy.H]), cy.st("simpld", [kb], "%s e. %s" % (Y1, RPJ1)))
                    YY = "( %s \" { %s } ) = ( %s \" { %s } )" % (LZ1, yv, LZ2, yv)
                    yy = cy.st("mpbird", [f1, cy.st("syl", [cy.st("simprd", [kb], YQ), p.st("!cong", [], "( %s -> ( %s <-> %s ) )" % (YQ, YY, FBk(Y1)))], "( %s <-> %s )" % (YY, FBk(Y1)))], YY)
                    yB2 = cy.st("mpbid", [yB, cy.st("syl", [up(p, aq, "a = %s" % A2, [ce.H, cy.H]), p.st("!cong", [], "( a = %s -> ( %s e. %s <-> %s e. %s ) )" % (A2, yv, BA, yv, BA2))],
                                                    "( %s e. %s <-> %s e. %s )" % (yv, BA, yv, BA2))], "%s e. %s" % (yv, BA2))
                    return cy.st("eqtr3d", [beta(cy, "g", "a", yv, yB, "z"), cy.st("eqtrd", [yy, beta(cy, G2, A2, yv, yB2, "z")], "( %s \" { %s } ) = ( %s ` %s )" % (LZ1, yv, G2, yv))],
                                 "( g ` %s ) = ( %s ` %s )" % (yv, G2, yv))
                aly = ral_intro(p, ce, "y", yv, BA, lambda y: "( g ` %s ) = ( %s ` %s )" % (y, G2, y), in_y)
                LM = "LamL y e. %s ( %s ` y )" % (BA, G2)
                le = ce.st("syl", [aly, p.st("lamleq", [], "( A. y e. %s ( g ` y ) = ( %s ` y ) -> %s = %s )" % (BA, G2, LL, LM))], "%s = %s" % (LL, LM))
                le2 = ce.st("syl", [aq, p.st("!cong", [], "( a = %s -> %s = %s )" % (A2, LM, LL2))], "%s = %s" % (LM, LL2))
                tt = ce.st("oveq12d", [aq, ce.st("eqtrd", [le, le2], "%s = %s" % (LL, LL2))], "%s = %s" % (T0, T1t))
                res = ce.st("eqtr4d", [vq, tt], "%s = %s" % (vv, T0))
                r1_ = p.st("ex", [res], "( %s -> ( %s = %s -> %s = %s ) )" % (cu.H, vv, T1t, vv, T0))
                r2_ = p.st("ex", [r1_], "( %s -> ( ( %s e. %s /\\ %s e. %s ) -> ( %s = %s -> %s = %s ) ) )" % (cw.H, A2, LBt, G2, WB, vv, T1t, vv, T0))
                r3_ = p.st("rexlimdvv", [r2_], "( %s -> ( %s -> %s = %s ) )" % (cw.H, EX2, vv, T0))
                rw = cw.st("mpd", [ex2, r3_], "%s = %s" % (vv, T0))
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
    c.st("syl2anc", [G0.sH1, cl, p.st("kmcoind", [], "( ( %s /\\ %s ) -> %s C_ %s )" % (G0.H1, CL, COt, HI))], KTWINJ_C)
    p.done()


if __name__ == "__main__":
    gen_ktwinj()
    open("k92n.msrc", "w").write("\n".join(kh.L) + "\n")
