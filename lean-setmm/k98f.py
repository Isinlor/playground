#!/usr/bin/env python3
"""v2 copy of Step 4d (k84, third part): kfvcw, the converted fields of a minor premise
valuation.  In ` HC ` the fields of a valuation ` e ` of the minor premise
` ( W1 ` J ) ` at Step 4c's model are converted by ` KTw ` at the auxiliary
fields ` X ` ( ` FVC ` ); when ` X ` is the set of the recursive fields whose
target former is auxiliary ( ` XCH ` , the condition of k92f's family
` GQ ` ), ` KTw ` maps an auxiliary field's domain into ` LW ` ( ` A2 ` ) and
` Q ` is the map ` KTw ` ( ` QDEF ` ), ` FVC ` is a valuation and agrees
below the field count with the conversion ` CVQ ` of the fields' values
` RBF ( e ) ` .  Writes k98f.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from karith import Arith
from k13b import D1, D2, D3, KPS, up, rw, eq_sub
from k13c import ral_intro, rsp_at
from k16a import DM
from k16c import xtsh_l
from k42c import fJ
from k92f import CVQ as CVG, GQb as GGb
from k95b import A2
import k97d
from k83e import FVp, RBF
del kh.L[:]

KTW = k92b.KTW

om = lambda x: "%s e. _om" % x
HH = "( %s +o G )" % fJ
W1J = "( W1 ` J )"
KSBT = "( KSb ` <. %s , %s >. )" % (HH, fJ)
LMAP = "( l1 e. _om |-> ( p0 e. LW |-> if ( l1 e. X , %s , p0 ) ) )" % KTW("p0")
IF2 = lambda x, i: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) ) , ( %s ` %s ) )" % (i, HH, LMAP, HH, i, x, i, x, i)
IL2 = lambda x: "( i0 e. _om |-> %s )" % IF2(x, "i0")
IF1 = lambda x, u, b: "if ( %s e. %s , ( %s ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (u, HH, IL2(x), u, b, u, HH)
CONV = lambda b: "( x1 e. %s |-> ( u0 e. _om |-> %s ) )" % (D2, IF1("x1", "u0", b))
FVC = lambda b, e: "( w e. _om |-> ( ( %s ` %s ) ` ( %s +o w ) ) )" % (CONV(b), e, KSBT)
HCJ1 = tinst(k97d.HCJ, {"W": "W1", "V": "V0"})
assert FVC("b", "e") in HCJ1
XTW = lambda a: "( ( KXt ` %s ) ` <. %s , <. s , <. %s , U >. >. >. )" % (W1J, HH, a)
assert ("A. e e. %s " % XTW("a")) in HCJ1
G0b = GGb("m")
assert G0b.startswith("if ( ")


def top_split(s):
    """the three parts of if ( A , B , C )"""
    t = s.split()
    assert t[0] == "if" and t[1] == "(" and t[-1] == ")"
    d, cut = 0, []
    for i in range(2, len(t) - 1):
        d += (t[i] in ("(", "<.", "{")) - (t[i] in (")", ">.", "}"))
        if t[i] == "," and d == 0:
            cut.append(i)
    assert len(cut) == 2
    return " ".join(t[2:cut[0]]), " ".join(t[cut[0] + 1:cut[1]]), " ".join(t[cut[1] + 1:-1])


COND = lambda m: top_split(GGb(m))[0]
GG1, GG2 = top_split(G0b)[1], top_split(G0b)[2]
assert GG1 == "( w' e. LW |-> ( Q ` w' ) )" and GG2 == "( _I |` LW )"
XCH = "A. m e. %s ( m e. X <-> %s )" % (fJ, COND("m"))
A2J = tinst(A2, {"E": W1J, "V": "V0"})
QDEF = "Q = ( j' e. _V |-> %s )" % KTW("j'")
KFVC_H = ((("s e. %s" % D1, "U e. %s" % D3), (om(fJ), om("G"))), ("%s e. KEx" % W1J, KPS(W1J, HH)), (A2J, XCH, QDEF))
assert "B" not in CVG(fJ, "B").replace("( B ` i )", "").split()
CVR = lambda e: tinst(CVG(fJ, "B"), {"B": RBF(e)})
FVCb = lambda b, e: "( %s e. %s /\\ A. o e. %s ( %s ` o ) = ( %s ` o ) )" % (FVC(b, e), D2, fJ, FVC(b, e), CVR(e))
KFVC_C = "A. b e. %s A. a e. %s A. e e. %s %s" % (D2, D2, XTW("a"), FVCb("b", "e"))


def gen_kfvcw():
    p = P("kfvcw", "v2: the fields of a minor premise valuation converted at the auxiliary fields form a valuation that agrees below the field count with the conversion of the fields' values by ` KTw ` 's family.")
    c = Ctx(p, KFVC_H)
    g = c.get
    used = set(c.H.split()) | set(KFVC_C.split())
    BV, AV, EV, OV, UV, LV_, WV = [[v for v in cands if v not in used][0] for cands in
                                  (("q0", "r1", "y0"), ("d1", "f1", "g1"), ("e0", "e1"), ("t0", "m0"), ("u1", "v1"), ("h0", "j1"), ("z0", "z1"))]
    sS, sU, fO, gO, wK, kpw = g("s e. %s" % D1), g("U e. %s" % D3), g(om(fJ)), g(om("G")), g("%s e. KEx" % W1J), g(KPS(W1J, HH))
    hO = c.st("syl2anc", [fO, gO, p.st("nnacl", [], "( ( %s e. _om /\\ G e. _om ) -> %s e. _om )" % (fJ, HH))], om(HH))
    ksb = c.st("syl2anc", [fO, gO, p.st("ksbadd", [], "( ( %s e. _om /\\ G e. _om ) -> %s = G )" % (fJ, KSBT))], "%s = G" % KSBT)

    def pb(c2):
        bD = c2.get("%s e. %s" % (BV, D2))

        def pa(c3):
            aD = c3.get("%s e. %s" % (AV, D2))

            def pe(c4):
                ch = [c.H, c2.H, c3.H, c4.H]
                L = lambda lab, st: up(p, lab, st, ch)
                b4, a4 = up(p, bD, "%s e. %s" % (BV, D2), [c2.H, c3.H, c4.H]), up(p, aD, "%s e. %s" % (AV, D2), [c3.H, c4.H])
                eX = c4.get("%s e. %s" % (EV, XTW(AV)))
                eD = c4.st("simpld", [xtsh_l(p, c4, W1J, L(wK, "%s e. KEx" % W1J), HH, L(hO, om(HH)), L(kpw, KPS(W1J, HH)), EV, eX, R=AV, Rl=a4, s_="s", t="U")], "%s e. %s" % (EV, D2))
                ef = c4.st("syl", [eD, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (EV, D2, EV))], "%s : _om --> LW" % EV)
                bf = c4.st("syl", [b4, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (BV, D2, BV))], "%s : _om --> LW" % BV)
                CV = CONV(BV)
                CVE = "( u0 e. _om |-> %s )" % IF1(EV, "u0", BV)
                cvx = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % CVE)
                cv = c4.st("syl", [eD, p.st("fvmpt", [p.st("!cong", [], "( x1 = %s -> ( u0 e. _om |-> %s ) = %s )" % (EV, IF1("x1", "u0", BV), CVE)), p.st("eqid", [], "%s = %s" % (CV, CV)), cvx],
                                            "( %s e. %s -> ( %s ` %s ) = %s )" % (EV, D2, CV, EV, CVE))], "( %s ` %s ) = %s" % (CV, EV, CVE))

                def pos(cc, chain, u, uO):
                    ifx = p.st("ifex", [p.st("fvex", [], "( %s ` %s ) e. _V" % (IL2(EV), u)), p.st("fvex", [], "( %s ` ( KSb ` <. %s , %s >. ) ) e. _V" % (BV, u, HH))], "%s e. _V" % IF1(EV, u, BV))
                    f1 = cc.st("fveq1d", [up(p, cv, "( %s ` %s ) = %s" % (CV, EV, CVE), chain)], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (CV, EV, u, CVE, u))
                    f2 = cc.st("syl", [uO, p.st("fvmpt", [p.st("!cong", [], "( u0 = %s -> %s = %s )" % (u, IF1(EV, "u0", BV), IF1(EV, u, BV))), p.st("eqid", [], "%s = %s" % (CVE, CVE)), ifx],
                                                 "( %s e. _om -> ( %s ` %s ) = %s )" % (u, CVE, u, IF1(EV, u, BV)))], "( %s ` %s ) = %s" % (CVE, u, IF1(EV, u, BV)))
                    return cc.st("eqtrd", [f1, f2], "( ( %s ` %s ) ` %s ) = %s" % (CV, EV, u, IF1(EV, u, BV)))

                def inh(cc, u, uO, uH):
                    LX = "( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) )" % (LMAP, HH, u, EV, u)
                    t1 = cc.st("iftrued", [uH], "%s = ( %s ` %s )" % (IF1(EV, u, BV), IL2(EV), u))
                    ifx = p.st("ifex", [p.st("fvex", [], "%s e. _V" % LX), p.st("fvex", [], "( %s ` %s ) e. _V" % (EV, u))], "%s e. _V" % IF2(EV, u))
                    t2 = cc.st("syl", [uO, p.st("fvmpt", [p.st("!cong", [], "( i0 = %s -> %s = %s )" % (u, IF2(EV, "i0"), IF2(EV, u))), p.st("eqid", [], "%s = %s" % (IL2(EV), IL2(EV))), ifx],
                                                 "( %s e. _om -> ( %s ` %s ) = %s )" % (u, IL2(EV), u, IF2(EV, u)))], "( %s ` %s ) = %s" % (IL2(EV), u, IF2(EV, u)))
                    t3 = cc.st("iftrued", [uH], "%s = %s" % (IF2(EV, u), LX))
                    return cc.st("eqtrd", [cc.st("eqtrd", [t1, t2], "%s = %s" % (IF1(EV, u, BV), IF2(EV, u))), t3], "%s = %s" % (IF1(EV, u, BV), LX))

                PM = lambda l_: "( p0 e. LW |-> if ( %s e. X , %s , p0 ) )" % (l_, KTW("p0"))
                IFX = lambda l_, y: "if ( %s e. X , %s , %s )" % (l_, KTW(y), y)

                def lmap(cc, l, lO, x, xL):
                    l1 = cc.st("syl", [lO, p.st("fvmpt", [p.st("!cong", [], "( l1 = %s -> %s = %s )" % (l, PM("l1"), PM(l))), p.st("eqid", [], "%s = %s" % (LMAP, LMAP)),
                                                          p.st("mptex", [p.st("lwex", [], "LW e. _V")], "%s e. _V" % PM(l))], "( %s e. _om -> ( %s ` %s ) = %s )" % (l, LMAP, l, PM(l)))],
                               "( %s ` %s ) = %s" % (LMAP, l, PM(l)))
                    l2 = cc.st("fveq1d", [l1], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (LMAP, l, x, PM(l), x))
                    ifx = p.st("ifex", [p.st("fvex", [], "%s e. _V" % KTW(x)), p.st("fvex", [], "%s e. _V" % x)], "%s e. _V" % IFX(l, x))
                    l3 = cc.st("syl", [xL, p.st("fvmpt", [p.st("!cong", [], "( p0 = %s -> if ( %s e. X , %s , p0 ) = %s )" % (x, l, KTW("p0"), IFX(l, x))), p.st("eqid", [], "%s = %s" % (PM(l), PM(l))), ifx],
                                                 "( %s e. LW -> ( %s ` %s ) = %s )" % (x, PM(l), x, IFX(l, x)))], "( %s ` %s ) = %s" % (PM(l), x, IFX(l, x)))
                    return cc.st("eqtrd", [l2, l3], "( ( %s ` %s ) ` %s ) = %s" % (LMAP, l, x, IFX(l, x)))
                # the converted valuation is a valuation
                c5 = Ctx(p, (c4.t, "w e. _om"))
                ch5 = ch + [c5.H]
                L5 = lambda lab, st: up(p, lab, st, ch5)
                wO = c5.get("w e. _om")
                U5 = "( %s +o w )" % KSBT
                ksO = c5.st("eqeltrd", [L5(ksb, "%s = G" % KSBT), L5(gO, om("G"))], om(KSBT))
                uO = c5.st("syl2anc", [ksO, wO, p.st("nnacl", [], "( ( %s e. _om /\\ w e. _om ) -> %s e. _om )" % (KSBT, U5))], om(U5))
                ps5 = pos(c5, [c4.H, c5.H], U5, uO)
                VU = "( ( %s ` %s ) ` %s )" % (CV, EV, U5)
                cA = Ctx(p, (c5.t, "%s e. %s" % (U5, HH)))
                chA = ch5 + [cA.H]
                LA = lambda lab, st: up(p, lab, st, chA)
                uH = cA.get("%s e. %s" % (U5, HH))
                uOA = up(p, uO, om(U5), [c5.H, cA.H])
                ih = inh(cA, U5, uOA, uH)
                l = "( KSb ` <. %s , suc %s >. )" % (HH, U5)
                KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (l, HH, HH, l, U5)
                kr = cA.st("syl2anc", [LA(hO, om(HH)), uH, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (HH, U5, HH, KR))], KR)
                lH = cA.st("simpld", [kr], "%s e. %s" % (l, HH))
                lO = cA.st("syl2anc", [lH, LA(hO, om(HH)), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (l, HH, HH, l))], om(l))
                X5 = "( %s ` %s )" % (EV, U5)
                xL = cA.st("ffvelcdmd", [up(p, ef, "%s : _om --> LW" % EV, [c4.H, c5.H, cA.H]), uOA], "%s e. LW" % X5)
                lm = lmap(cA, l, lO, X5, xL)
                cX = Ctx(p, (cA.t, "%s e. X" % l))
                chX = chA + [cX.H]
                LX_ = lambda lab, st: up(p, lab, st, chX)
                lX = cX.get("%s e. X" % l)
                it = cX.st("iftrued", [lX], "%s = %s" % (IFX(l, X5), KTW(X5)))
                SH = "( v e. _om |-> ( %s ` ( ( KSb ` <. %s , %s >. ) +o v ) ) )" % (EV, HH, l)
                KF = "( %s ` ( KSb ` <. %s , suc %s >. ) ) e. ( ( KI ` %s ) ` <. s , <. %s , U >. >. )" % (EV, HH, l, DM(W1J, l), SH)
                KFH = "( ( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. %s /\\ %s e. %s ) ) -> %s )" % (
                    D1, AV, D2, D3, W1J, HH, KPS(W1J, HH), EV, XTW(AV), l, HH, KF)
                kfh = cX.st("syl3anc", [cX.st("3jca", [LX_(sS, "s e. %s" % D1), up(p, a4, "%s e. %s" % (AV, D2), [c4.H, c5.H, cA.H, cX.H]), LX_(sU, "U e. %s" % D3)], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, AV, D2, D3)),
                                        cX.st("3jca", [LX_(wK, "%s e. KEx" % W1J), LX_(hO, om(HH)), LX_(kpw, KPS(W1J, HH))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (W1J, HH, KPS(W1J, HH))),
                                        cX.st("jca", [up(p, eX, "%s e. %s" % (EV, XTW(AV)), [c4.H, c5.H, cA.H, cX.H]), up(p, lH, "%s e. %s" % (l, HH), [cA.H, cX.H])], "( %s e. %s /\\ %s e. %s )" % (EV, XTW(AV), l, HH)),
                                        p.st("kxtfld", [], KFH)], KF)
                ku = cX.st("simprd", [up(p, kr, KR, [cA.H, cX.H])], "( KSb ` <. %s , suc %s >. ) = %s" % (HH, l, U5))
                KIc = lambda a_, X_: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (DM(W1J, l), a_, X_)
                kf2 = cX.st("eqeltrrd", [cX.st("fveq2d", [ku], "( %s ` ( KSb ` <. %s , suc %s >. ) ) = %s" % (EV, HH, l, X5)), kfh], "%s e. %s" % (X5, KIc(SH, "U")))
                xin = cX.st("elind", [kf2, up(p, xL, "%s e. LW" % X5, [cA.H, cX.H])], "%s e. ( %s i^i LW )" % (X5, KIc(SH, "U")))
                # the shifted valuation is a valuation
                KK0 = "( KSb ` <. %s , %s >. )" % (HH, l)
                kk = cX.st("simpld", [cX.st("syl2anc", [LX_(hO, om(HH)), up(p, lH, "%s e. %s" % (l, HH), [cA.H, cX.H]),
                                                      p.st("ksbkg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (HH, l, HH, KK0, l, KK0, HH))],
                                             "( %s e. _om /\\ ( %s +o %s ) = %s )" % (KK0, l, KK0, HH))], om(KK0))
                cV = Ctx(p, (cX.t, "v e. _om"))
                vv = cV.st("syl2anc", [up(p, kk, om(KK0), [cX.H, cV.H]), cV.get("v e. _om"), p.st("nnacl", [], "( ( %s e. _om /\\ v e. _om ) -> ( %s +o v ) e. _om )" % (KK0, KK0))], "( %s +o v ) e. _om" % KK0)
                vl = cV.st("ffvelcdmd", [up(p, ef, "%s : _om --> LW" % EV, [c4.H, c5.H, cA.H, cX.H, cV.H]), vv], "( %s ` ( %s +o v ) ) e. LW" % (EV, KK0))
                shf = p.st("fmpttd", [vl], "( %s -> %s : _om --> LW )" % (cX.H, SH))
                emS = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (SH, D2, SH))],
                           "( %s e. %s <-> %s : _om --> LW )" % (SH, D2, SH))
                shD = cX.st("mpbird", [shf, cX.st("a1i", [emS], "( %s e. %s <-> %s : _om --> LW )" % (SH, D2, SH))], "%s e. %s" % (SH, D2))
                # A2 at the auxiliary field
                A2x = lambda c_, a_, b_, x_: "( %s e. ( ( ( KI ` %s ) ` <. s , <. %s , U >. >. ) i^i LW ) -> %s e. ( ( ( KI ` %s ) ` <. s , <. %s , V0 >. >. ) i^i LW ) )" % (x_, DM(W1J, c_), a_, KTW(x_), DM(W1J, c_), b_)
                A2b = lambda c_, a_: lambda b_: "A. x e. ( ( ( KI ` %s ) ` <. s , <. %s , U >. >. ) i^i LW ) %s e. ( ( ( KI ` %s ) ` <. s , <. %s , V0 >. >. ) i^i LW )" % (DM(W1J, c_), a_, KTW("x"), DM(W1J, c_), b_)
                A2a = lambda c_: lambda a_: "A. b e. %s %s" % (D2, A2b(c_, a_)("b"))
                A2c = lambda c_: "A. a e. %s %s" % (D2, A2a(c_)("a"))
                assert A2J == "A. c e. X %s" % A2c("c")
                y1 = rsp_at(p, cX, "c", l, "X", A2c, LX_(g(A2J), A2J), lX)
                y2 = rsp_at(p, cX, "a", SH, D2, A2a(l), y1, shD)
                y3 = rsp_at(p, cX, "b", SH, D2, A2b(l, SH), y2, shD)
                y4 = rsp_at(p, cX, "x", X5, "( %s i^i LW )" % KIc(SH, "U"), lambda x_: "%s e. ( %s i^i LW )" % (KTW(x_), KIc(SH, "V0")), y3, xin)
                ktl = cX.st("elin2d", [y4], "%s e. LW" % KTW(X5))
                vX = cX.st("eqeltrd", [it, ktl], "%s e. LW" % IFX(l, X5))
                cN = Ctx(p, (cA.t, "-. %s e. X" % l))
                vN = cN.st("eqeltrd", [cN.st("iffalsed", [cN.get("-. %s e. X" % l)], "%s = %s" % (IFX(l, X5), X5)), up(p, xL, "%s e. LW" % X5, [cA.H, cN.H])], "%s e. LW" % IFX(l, X5))
                vI = p.st("pm2.61dan", [vX, vN], "( %s -> %s e. LW )" % (cA.H, IFX(l, X5)))
                eA = cA.st("eqtrd", [cA.st("eqtrd", [up(p, ps5, "%s = %s" % (VU, IF1(EV, U5, BV)), [c5.H, cA.H]), ih], "%s = ( ( %s ` %s ) ` %s )" % (VU, LMAP, l, X5)), lm], "%s = %s" % (VU, IFX(l, X5)))
                rA = cA.st("eqeltrd", [eA, vI], "%s e. LW" % VU)
                cB = Ctx(p, (c5.t, "-. %s e. %s" % (U5, HH)))
                chB = ch5 + [cB.H]
                nH = cB.get("-. %s e. %s" % (U5, HH))
                KSU = "( KSb ` <. %s , %s >. )" % (U5, HH)
                kgB = cB.st("simpld", [cB.st("syl3anc", [up(p, hO, om(HH), chB), up(p, uO, om(U5), [c5.H, cB.H]), nH,
                                                        p.st("ksbgeg", [], "( ( %s e. _om /\\ %s e. _om /\\ -. %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (HH, U5, U5, HH, KSU, HH, KSU, U5))],
                                               "( %s e. _om /\\ ( %s +o %s ) = %s )" % (KSU, HH, KSU, U5))], om(KSU))
                bl = cB.st("ffvelcdmd", [up(p, bf, "%s : _om --> LW" % BV, [c4.H, c5.H, cB.H]), kgB], "( %s ` %s ) e. LW" % (BV, KSU))
                eB = cB.st("eqtrd", [up(p, ps5, "%s = %s" % (VU, IF1(EV, U5, BV)), [c5.H, cB.H]), cB.st("iffalsed", [nH], "%s = ( %s ` %s )" % (IF1(EV, U5, BV), BV, KSU))], "%s = ( %s ` %s )" % (VU, BV, KSU))
                rB = cB.st("eqeltrd", [eB, bl], "%s e. LW" % VU)
                v5 = p.st("pm2.61dan", [rA, rB], "( %s -> %s e. LW )" % (c5.H, VU))
                FV_ = FVC(BV, EV)
                fm = p.st("fmpttd", [v5], "( %s -> %s : _om --> LW )" % (c4.H, FV_))
                emF = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (FV_, D2, FV_))],
                           "( %s e. %s <-> %s : _om --> LW )" % (FV_, D2, FV_))
                fvD = c4.st("mpbird", [fm, c4.st("a1i", [emF], "( %s e. %s <-> %s : _om --> LW )" % (FV_, D2, FV_))], "%s e. %s" % (FV_, D2))
                # agreement below the field count
                CVRe = CVR(EV)
                AGb = lambda o: "( %s ` %s ) = ( %s ` %s )" % (FV_, o, CVRe, o)

                def po(c6):
                    ch6 = ch + [c6.H]
                    L6 = lambda lab, st: up(p, lab, st, ch6)
                    oF = c6.get("%s e. %s" % (OV, fJ))
                    fO6, gO6, hO6 = L6(fO, om(fJ)), L6(gO, om("G")), L6(hO, om(HH))
                    oO = c6.st("syl2anc", [oF, fO6, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (OV, fJ, fJ, OV))], om(OV))
                    U6, G6 = "( %s +o %s )" % (KSBT, OV), "( G +o %s )" % OV
                    ug = c6.st("oveq1d", [L6(ksb, "%s = G" % KSBT)], "%s = %s" % (U6, G6))
                    gi = c6.st("mpbid", [oF, c6.st("syl3anc", [oO, fO6, gO6, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ G e. _om ) -> ( %s e. %s <-> %s e. ( G +o %s ) ) )" % (OV, fJ, OV, fJ, G6, fJ))],
                                                        "( %s e. %s <-> %s e. ( G +o %s ) )" % (OV, fJ, G6, fJ))], "%s e. ( G +o %s )" % (G6, fJ))
                    gc = c6.st("syl2anc", [gO6, fO6, p.st("nnacom", [], "( ( G e. _om /\\ %s e. _om ) -> ( G +o %s ) = %s )" % (fJ, fJ, HH))], "( G +o %s ) = %s" % (fJ, HH))
                    gH = c6.st("eleqtrd", [gi, gc], "%s e. %s" % (G6, HH))
                    uH6 = c6.st("eqeltrd", [ug, gH], "%s e. %s" % (U6, HH))
                    uO6 = c6.st("syl2anc", [uH6, hO6, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (U6, HH, HH, U6))], om(U6))
                    m = "( KSb ` <. %s , suc %s >. )" % (fJ, OV)
                    KR2 = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (m, fJ, fJ, m, OV)
                    mF = c6.st("simpld", [c6.st("syl2anc", [fO6, oF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (fJ, OV, fJ, KR2))], KR2)], "%s e. %s" % (m, fJ))
                    mO = c6.st("syl2anc", [mF, fO6, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (m, fJ, fJ, m))], om(m))
                    ki = c6.st("syl2anc", [fO6, oF, p.st("ksbinvg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( suc %s +o %s ) = %s )" % (fJ, OV, fJ, OV, m, fJ))], "( suc %s +o %s ) = %s" % (OV, m, fJ))
                    h1 = c6.st("oveq1d", [c6.st("eqcomd", [ki], "%s = ( suc %s +o %s )" % (fJ, OV, m))], "%s = ( ( suc %s +o %s ) +o G )" % (HH, OV, m))
                    ar = Arith(p, c6, {OV: oO, m: mO, "G": gO6})
                    SG = "suc %s" % G6
                    h2 = ar.eq("( ( suc %s +o %s ) +o G )" % (OV, m), "( %s +o %s )" % (SG, m))
                    h3 = c6.st("eqtrd", [h1, h2], "%s = ( %s +o %s )" % (HH, SG, m))
                    su = c6.st("suceqd", [ug], "suc %s = %s" % (U6, SG))
                    pq = c6.st("opeq12d", [h3, su], "<. %s , suc %s >. = <. ( %s +o %s ) , %s >." % (HH, U6, SG, m, SG))
                    sgO = c6.st("syl", [c6.st("syl2anc", [gO6, oO, p.st("nnacl", [], "( ( G e. _om /\\ %s e. _om ) -> %s e. _om )" % (OV, G6))], om(G6)), p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (G6, SG))], om(SG))
                    ka = c6.st("syl2anc", [sgO, mO, p.st("ksbadd", [], "( ( %s e. _om /\\ %s e. _om ) -> ( KSb ` <. ( %s +o %s ) , %s >. ) = %s )" % (SG, m, SG, m, SG, m))], "( KSb ` <. ( %s +o %s ) , %s >. ) = %s" % (SG, m, SG, m))
                    L6l = "( KSb ` <. %s , suc %s >. )" % (HH, U6)
                    lm6 = c6.st("eqtrd", [c6.st("fveq2d", [pq], "%s = ( KSb ` <. ( %s +o %s ) , %s >. )" % (L6l, SG, m, SG)), ka], "%s = %s" % (L6l, m))
                    X6 = "( %s ` %s )" % (EV, U6)
                    x6L = c6.st("ffvelcdmd", [up(p, ef, "%s : _om --> LW" % EV, [c4.H, c6.H]), uO6], "%s e. LW" % X6)
                    # FVC at the field
                    VU6 = "( ( %s ` %s ) ` %s )" % (CV, EV, U6)
                    fv1 = c6.st("syl", [oO, p.st("fvmpt", [p.st("!cong", [], "( w = %s -> ( ( %s ` %s ) ` ( %s +o w ) ) = %s )" % (OV, CV, EV, KSBT, VU6)), p.st("eqid", [], "%s = %s" % (FV_, FV_)), p.st("fvex", [], "%s e. _V" % VU6)],
                                                         "( %s e. _om -> ( %s ` %s ) = %s )" % (OV, FV_, OV, VU6))], "( %s ` %s ) = %s" % (FV_, OV, VU6))
                    p6 = pos(c6, [c4.H, c6.H], U6, uO6)
                    i6 = inh(c6, U6, uO6, uH6)
                    LX6 = "( ( %s ` %s ) ` %s )" % (LMAP, L6l, X6)
                    r6 = c6.st("fveq1d", [c6.st("fveq2d", [lm6], "( %s ` %s ) = ( %s ` %s )" % (LMAP, L6l, LMAP, m))], "%s = ( ( %s ` %s ) ` %s )" % (LX6, LMAP, m, X6))
                    lmm = lmap(c6, m, mO, X6, x6L)
                    fvc = c6.st("eqtrd", [c6.st("eqtrd", [c6.st("eqtrd", [c6.st("eqtrd", [fv1, p6], "( %s ` %s ) = %s" % (FV_, OV, IF1(EV, U6, BV))), i6], "( %s ` %s ) = %s" % (FV_, OV, LX6)), r6],
                                                  "( %s ` %s ) = ( ( %s ` %s ) ` %s )" % (FV_, OV, LMAP, m, X6)), lmm], "( %s ` %s ) = %s" % (FV_, OV, IFX(m, X6)))
                    # CVG at the field
                    GGt = "( k' e. _om |-> %s )" % GGb("k'")
                    CVI = lambda i_: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) ) , ( %s ` %s ) )" % (i_, fJ, GGt, fJ, i_, RBF(EV), i_, RBF(EV), i_)
                    assert CVRe == "( i e. _om |-> %s )" % CVI("i")
                    GM = "( ( %s ` %s ) ` ( %s ` %s ) )" % (GGt, m, RBF(EV), OV)
                    ifx = p.st("ifex", [p.st("fvex", [], "%s e. _V" % GM), p.st("fvex", [], "( %s ` %s ) e. _V" % (RBF(EV), OV))], "%s e. _V" % CVI(OV))
                    cg1 = c6.st("syl", [oO, p.st("fvmpt", [p.st("!cong", [], "( i = %s -> %s = %s )" % (OV, CVI("i"), CVI(OV))), p.st("eqid", [], "%s = %s" % (CVRe, CVRe)), ifx],
                                                         "( %s e. _om -> ( %s ` %s ) = %s )" % (OV, CVRe, OV, CVI(OV)))], "( %s ` %s ) = %s" % (CVRe, OV, CVI(OV)))
                    cg2 = c6.st("iftrued", [oF], "%s = %s" % (CVI(OV), GM))
                    RBI = lambda u_: "if ( %s e. %s , ( %s ` %s ) , ( ( _om X. { (/) } ) ` ( KSb ` <. %s , %s >. ) ) )" % (u_, fJ, FVp(EV), u_, u_, fJ)
                    assert RBF(EV) == "( u e. _om |-> %s )" % RBI("u")
                    ifr = p.st("ifex", [p.st("fvex", [], "( %s ` %s ) e. _V" % (FVp(EV), OV)), p.st("fvex", [], "( ( _om X. { (/) } ) ` ( KSb ` <. %s , %s >. ) ) e. _V" % (OV, fJ))], "%s e. _V" % RBI(OV))
                    rb1 = c6.st("syl", [oO, p.st("fvmpt", [p.st("!cong", [], "( u = %s -> %s = %s )" % (OV, RBI("u"), RBI(OV))), p.st("eqid", [], "%s = %s" % (RBF(EV), RBF(EV))), ifr],
                                                         "( %s e. _om -> ( %s ` %s ) = %s )" % (OV, RBF(EV), OV, RBI(OV)))], "( %s ` %s ) = %s" % (RBF(EV), OV, RBI(OV)))
                    rb2 = c6.st("iftrued", [oF], "%s = ( %s ` %s )" % (RBI(OV), FVp(EV), OV))
                    rb3 = c6.st("syl", [oO, p.st("fvmpt", [p.st("!cong", [], "( p1 = %s -> ( %s ` ( %s +o p1 ) ) = %s )" % (OV, EV, KSBT, X6)), p.st("eqid", [], "%s = %s" % (FVp(EV), FVp(EV))), p.st("fvex", [], "%s e. _V" % X6)],
                                                         "( %s e. _om -> ( %s ` %s ) = %s )" % (OV, FVp(EV), OV, X6))], "( %s ` %s ) = %s" % (FVp(EV), OV, X6))
                    rbx = c6.st("eqtrd", [c6.st("eqtrd", [rb1, rb2], "( %s ` %s ) = ( %s ` %s )" % (RBF(EV), OV, FVp(EV), OV)), rb3], "( %s ` %s ) = %s" % (RBF(EV), OV, X6))
                    GMX = "( ( %s ` %s ) ` %s )" % (GGt, m, X6)
                    gm1 = c6.st("fveq2d", [rbx], "%s = %s" % (GM, GMX))
                    cvg = c6.st("eqtrd", [c6.st("eqtrd", [cg1, cg2], "( %s ` %s ) = %s" % (CVRe, OV, GM)), gm1], "( %s ` %s ) = %s" % (CVRe, OV, GMX))
                    GBm = GGb(m)
                    gg = c6.st("syl", [mO, p.st("fvmpt", [p.st("!cong", [], "( k' = %s -> %s = %s )" % (m, GGb("k'"), GBm)), p.st("eqid", [], "%s = %s" % (GGt, GGt)),
                                                         p.st("ifex", [p.st("mptex", [p.st("lwex", [], "LW e. _V")], "%s e. _V" % GG1),
                                                                       p.st("ax-mp", [p.st("lwex", [], "LW e. _V"), p.st("resiexg", [], "( LW e. _V -> %s e. _V )" % GG2)], "%s e. _V" % GG2)], "%s e. _V" % GBm)],
                                                        "( %s e. _om -> ( %s ` %s ) = %s )" % (m, GGt, m, GBm))], "( %s ` %s ) = %s" % (GGt, m, GBm))
                    xc = rsp_at(p, c6, "m", m, fJ, lambda m_: "( %s e. X <-> %s )" % (m_, COND(m_)), L6(g(XCH), XCH), mF)
                    GMv = "( %s ` %s )" % (GBm, X6)
                    gm2 = c6.st("fveq1d", [gg], "%s = %s" % (GMX, GMv))
                    rhs0 = c6.st("eqtrd", [cvg, gm2], "( %s ` %s ) = %s" % (CVRe, OV, GMv))
                    cMX = Ctx(p, (c6.t, "%s e. X" % m))
                    chM = [c6.H, cMX.H]
                    mX = cMX.get("%s e. X" % m)
                    cnd = cMX.st("mpbid", [mX, up(p, xc, "( %s e. X <-> %s )" % (m, COND(m)), chM)], COND(m))
                    u1 = cMX.st("fveq1d", [cMX.st("iftrued", [cnd], "%s = %s" % (GBm, GG1))], "%s = ( %s ` %s )" % (GMv, GG1, X6))
                    u2a = cMX.st("syl", [up(p, x6L, "%s e. LW" % X6, chM), p.st("fvmpt", [p.st("!cong", [], "( w' = %s -> ( Q ` w' ) = ( Q ` %s ) )" % (X6, X6)), p.st("eqid", [], "%s = %s" % (GG1, GG1)), p.st("fvex", [], "( Q ` %s ) e. _V" % X6)],
                                                                       "( %s e. LW -> ( %s ` %s ) = ( Q ` %s ) )" % (X6, GG1, X6, X6))], "( %s ` %s ) = ( Q ` %s )" % (GG1, X6, X6))
                    QMAP = QDEF[len("Q = "):]
                    q1 = cMX.st("fveq1d", [cMX.get(QDEF)], "( Q ` %s ) = ( %s ` %s )" % (X6, QMAP, X6))
                    x6V = cMX.st("elexd", [up(p, x6L, "%s e. LW" % X6, chM)], "%s e. _V" % X6)
                    q2 = cMX.st("syl", [x6V, p.st("fvmpt", [p.st("!cong", [], "( j' = %s -> %s = %s )" % (X6, KTW("j'"), KTW(X6))), p.st("eqid", [], "%s = %s" % (QMAP, QMAP)), p.st("fvex", [], "%s e. _V" % KTW(X6))],
                                                       "( %s e. _V -> ( %s ` %s ) = %s )" % (X6, QMAP, X6, KTW(X6)))], "( %s ` %s ) = %s" % (QMAP, X6, KTW(X6)))
                    u2 = cMX.st("eqtrd", [u2a, cMX.st("eqtrd", [q1, q2], "( Q ` %s ) = %s" % (X6, KTW(X6)))], "( %s ` %s ) = %s" % (GG1, X6, KTW(X6)))
                    rX = cMX.st("eqtrd", [cMX.st("eqtrd", [up(p, rhs0, "( %s ` %s ) = %s" % (CVRe, OV, GMv), chM), u1], "( %s ` %s ) = ( %s ` %s )" % (CVRe, OV, GG1, X6)), u2], "( %s ` %s ) = %s" % (CVRe, OV, KTW(X6)))
                    lX = cMX.st("eqtrd", [up(p, fvc, "( %s ` %s ) = %s" % (FV_, OV, IFX(m, X6)), chM), cMX.st("iftrued", [mX], "%s = %s" % (IFX(m, X6), KTW(X6)))], "( %s ` %s ) = %s" % (FV_, OV, KTW(X6)))
                    yX = cMX.st("eqtr4d", [lX, rX], AGb(OV))
                    cMN = Ctx(p, (c6.t, "-. %s e. X" % m))
                    chN = [c6.H, cMN.H]
                    nX = cMN.get("-. %s e. X" % m)
                    ncnd = cMN.st("mtbid", [nX, up(p, xc, "( %s e. X <-> %s )" % (m, COND(m)), chN)], "-. %s" % COND(m))
                    w1 = cMN.st("fveq1d", [cMN.st("iffalsed", [ncnd], "%s = %s" % (GBm, GG2))], "%s = ( %s ` %s )" % (GMv, GG2, X6))
                    w2 = cMN.st("syl", [up(p, x6L, "%s e. LW" % X6, chN), p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (X6, GG2, X6, X6))], "( %s ` %s ) = %s" % (GG2, X6, X6))
                    rN = cMN.st("eqtrd", [cMN.st("eqtrd", [up(p, rhs0, "( %s ` %s ) = %s" % (CVRe, OV, GMv), chN), w1], "( %s ` %s ) = ( %s ` %s )" % (CVRe, OV, GG2, X6)), w2], "( %s ` %s ) = %s" % (CVRe, OV, X6))
                    lN = cMN.st("eqtrd", [up(p, fvc, "( %s ` %s ) = %s" % (FV_, OV, IFX(m, X6)), chN), cMN.st("iffalsed", [nX], "%s = %s" % (IFX(m, X6), X6))], "( %s ` %s ) = %s" % (FV_, OV, X6))
                    yN = cMN.st("eqtr4d", [lN, rN], AGb(OV))
                    return p.st("pm2.61dan", [yX, yN], "( %s -> %s )" % (c6.H, AGb(OV)))
                ag = ral_intro(p, c4, "o", OV, fJ, AGb, po)
                return c4.st("jca", [fvD, ag], FVCb(BV, EV))
            return ral_intro(p, c3, "e", EV, XTW(AV), lambda e: FVCb(BV, e), pe)
        return ral_intro(p, c2, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), FVCb(BV, "e")), pa)
    ral_intro(p, c, "b", BV, D2, lambda b: "A. a e. %s A. e e. %s %s" % (D2, XTW("a"), FVCb(b, "e")), pb)
    p.done()


if __name__ == "__main__":
    gen_kfvcw()
    open("k98f.msrc", "w").write("\n".join(kh.L) + "\n")
