#!/usr/bin/env python3
"""v3 copy of k96k (base ` Z ` , a hypothesis): kargagwp, the converted argument valuation of
a recursor applied as in a rule.  For a rule valuation ` w0 ` at the
restored constant values, the recursor valuation ` Q0 ` made of the
motives and minor premises read off ` w0 ` after the ` F ` fields and the
major premise ` P ` , converted by the restored recursor's converter
( ` CT ` ), agrees on the ` NS ` binders with the valuation made of the
same entries of the rule's converted valuation ` CNV ( w0 ) ` and the
converted major premise ` Q ` ( ` kctvalw ` , ` kcnvvalw ` , ` kcvsagw ` at
` Q0 ` by ` vtoclg ` ).  This is ` kapptr ` 's hypothesis ` HCT ` , for the
rule's left side and for each induction hypothesis.  Writes k106k.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from karith import Arith
from k13b import up, eq_sub
from k13c import rsp_at, ral_intro
from k63a import D2
from k72a import NS, NFM
from k41h import NF, Mm
from k105b import MCV
from k105e import B0, CT, GVL, GVq, CVSq, JCV, NCq
from k106g import F, NLr, GRL, CVSr, CNV
from k106h import KCTVAL_H, KCTVAL_C, KCNVVAL_H, KCNVVAL_C
from k106i import KCVSAG_H, KCVSAG_C, C1b, C2b
del kh.L[:]

KTW = k92b.KTW

om = lambda x: "%s e. _om" % x
PFg = lambda W: "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (W, F)
ZVg = lambda W, m: "( %s KCons %s )" % (PFg(W), m)
Q0 = ZVg("w0", "P")
PF0 = PFg("w0")
CN = CNV("w0")
PFU = PFg(CN)
ZU = ZVg(CN, "Q")
KARGAG_H = ((("w0 e. %s" % D2, "P e. LW", "Q e. LW"), (om(NF), om(Mm), om(F))), ("%s = Q" % JCV("P"), "%s e. %s" % (B0, D2)))
GOAL = lambda o: "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (CT, Q0, o, ZU, o)
KARGAG_C = "A. o e. %s %s" % (NS, GOAL("o"))
KS = lambda N, o: "( KSb ` <. %s , suc %s >. )" % (N, o)


def gen_kargagw():
    p = P("kargagwp", "The restored recursor's converted valuation of the arguments read off a rule valuation agrees with the arguments read off the rule's converted valuation, the major premise converted.")
    c = Ctx(p, KARGAG_H)
    g = c.get
    w0D, pL, qL, nfO, mmO, fO, jq = g("w0 e. %s" % D2), g("P e. LW"), g("Q e. LW"), g(om(NF)), g(om(Mm)), g(om(F)), g("%s = Q" % JCV("P"))
    A = Arith(p, c, {NF: nfO, Mm: mmO, F: fO})
    nfmO, nsO, nlO = A.mem(NFM), A.mem(NS), A.mem(NLr)
    pfD = c.st("syl2anc", [w0D, fO, p.st("kshncl", [], "( ( w0 e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, F, PF0, D2))], "%s e. %s" % (PF0, D2))
    q0D = c.st("syl2anc", [pfD, pL, p.st("kconscl", [], "( ( %s e. %s /\\ P e. LW ) -> %s e. %s )" % (PF0, D2, Q0, D2))], "%s e. %s" % (Q0, D2))
    pfV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % PF0)], "%s e. _V" % PF0)
    pV = c.st("elexd", [pL], "P e. _V")
    SHb = lambda u: "( %s ` suc %s ) = ( w0 ` ( %s +o %s ) )" % (Q0, u, F, u)

    def shp(c2):
        ch = [c.H, c2.H]
        gO = c2.get("g0 e. _om")
        k1 = c2.st("syl3anc", [up(p, pfV, "%s e. _V" % PF0, ch), up(p, pV, "P e. _V", ch), gO, p.st("kconsvs", [], "( ( %s e. _V /\\ P e. _V /\\ g0 e. _om ) -> ( %s ` suc g0 ) = ( %s ` g0 ) )" % (PF0, Q0, PF0))],
                   "( %s ` suc g0 ) = ( %s ` g0 )" % (Q0, PF0))
        k2 = c2.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (PF0, PF0)), p.st("!cong", [], "( w = g0 -> ( w0 ` ( %s +o w ) ) = ( w0 ` ( %s +o g0 ) ) )" % (F, F)), gO,
                               c2.st("a1i", [p.st("fvex", [], "( w0 ` ( %s +o g0 ) ) e. _V" % F)], "( w0 ` ( %s +o g0 ) ) e. _V" % F)], "( %s ` g0 ) = ( w0 ` ( %s +o g0 ) )" % (PF0, F))
        return c2.st("eqtrd", [k1, k2], SHb("g0"))
    SH = "A. u e. _om %s" % SHb("u")
    shl = ral_intro(p, c, "u", "g0", "_om", SHb, shp)
    # the converted recursor valuation's entries ( kctval at Q0 )
    mq = {"q0": Q0}
    HT, CTt = tinst(KCTVAL_H, mq), tinst(KCTVAL_C, mq)
    vt = p.st("vtoclg", [p.st("!cong", [], "( q0 = %s -> ( ( %s -> %s ) <-> ( %s -> %s ) ) )" % (Q0, tstr(KCTVAL_H), KCTVAL_C, tstr(HT), CTt)), p.st("kctvalwp", [], "( %s -> %s )" % (tstr(KCTVAL_H), KCTVAL_C))],
               "( %s e. _V -> ( %s -> %s ) )" % (Q0, tstr(HT), CTt))
    q0V = c.st("elexd", [q0D], "%s e. _V" % Q0)
    ctv = c.st("mpd", [kasm.build(p, c, HT, {"%s e. %s" % (Q0, D2): q0D}), c.st("syl", [q0V, vt], "( %s -> %s )" % (tstr(HT), CTt))], CTt)
    POSq = lambda o: "( ( %s ` %s ) ` %s ) = %s" % (CT, Q0, o, GVL(Q0, KS(NS, o), CVSq(Q0, KS(NS, o)), "( %s ` %s )" % (Q0, o)))
    POS1 = "A. o e. %s %s" % (NS, POSq("o"))
    CSD = "A. k e. suc %s %s e. %s" % (NS, CVSq(Q0, "k"), D2)
    assert CTt.startswith("( %s /\\ %s /\\ " % (POS1, CSD))
    pos1 = c.st("simp1d", [ctv], POS1)
    csd = c.st("simp2d", [ctv], CSD)
    # the rule's converted valuation's entries ( kcnvval )
    cnv = kasm.apply(p, c, "kcnvvalwp", KCNVVAL_H, KCNVVAL_C, {})
    POSr = lambda o: "( %s ` %s ) = %s" % (CN, o, GRL("w0", KS(NLr, o), CVSr("w0", KS(NLr, o)), "( w0 ` %s )" % o))
    POR = "A. o e. %s %s" % (NLr, POSr("o"))
    assert KCNVVAL_C.startswith("( %s /\\ " % POR)
    por = c.st("simp1d", [cnv], POR)
    # the converters agree ( kcvsag at Q0 )
    HV, CVt = tinst(KCVSAG_H, mq), tinst(KCVSAG_C, mq)
    vt2 = p.st("vtoclg", [p.st("!cong", [], "( q0 = %s -> ( ( %s -> %s ) <-> ( %s -> %s ) ) )" % (Q0, tstr(KCVSAG_H), KCVSAG_C, tstr(HV), CVt)), p.st("kcvsagwp", [], "( %s -> %s )" % (tstr(KCVSAG_H), KCVSAG_C))],
                "( %s e. _V -> ( %s -> %s ) )" % (Q0, tstr(HV), CVt))
    assert tinst(KCVSAG_H, mq)[0][2] == SH
    cva = c.st("mpd", [kasm.build(p, c, HV, {"%s e. %s" % (Q0, D2): q0D, SH: shl}), c.st("syl", [q0V, vt2], "( %s -> %s )" % (tstr(HV), CVt))], CVt)
    C1q = lambda b, a, y: tinst(C1b(b, a, y), mq)
    C2q = lambda k: tinst(C2b(k), mq)
    C1 = "A. b e. %s A. a e. %s A. y e. LW %s" % (NFM, D2, C1q("b", "a", "y"))
    C2 = "A. k e. suc %s %s" % (NFM, C2q("k"))
    assert CVt == "( %s /\\ %s )" % (C1, C2)
    c1, c2l = c.st("simpld", [cva], C1), c.st("simprd", [cva], C2)
    pfuV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % PFU)], "%s e. _V" % PFU)
    qV = c.st("elexd", [qL], "Q e. _V")

    def pr(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        hN = c2.get("h0 e. %s" % NS)
        hO = c2.st("syl2anc", [hN, L2(nsO, om(NS)), p.st("elnn", [], "( ( h0 e. %s /\\ %s e. _om ) -> h0 e. _om )" % (NS, NS))], "h0 e. _om")
        posa = rsp_at(p, c2, "o", "h0", NS, POSq, L2(pos1, POS1), hN)
        GVa = GVL(Q0, KS(NS, "h0"), CVSq(Q0, KS(NS, "h0")), "( %s ` h0 )" % Q0)
        # h0 = (/): the major premise
        c3 = Ctx(p, (c2.t, "h0 = (/)"))
        ch3 = ch2 + [c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        h0e = c3.get("h0 = (/)")
        k1, K1 = eq_sub(p, c3, h0e, "h0", "(/)", KS(NS, "h0"))
        k2, K2 = eq_sub(p, c3, c3.st("a1i", [p.st("eqcomi", [p.st("df-1o", [], "1o = suc (/)")], "suc (/) = 1o")], "suc (/) = 1o"), "suc (/)", "1o", K1)
        k3 = c3.st("syl", [L3(nfmO, om(NFM)), p.st("ksb1", [], "( %s e. _om -> %s = %s )" % (NFM, K2, NFM))], "%s = %s" % (K2, NFM))
        kse = c3.st("3eqtrd", [k1, k2, k3], "%s = %s" % (KS(NS, "h0"), NFM))
        g1, G1 = eq_sub(p, c3, kse, KS(NS, "h0"), NFM, GVa)
        y1, Y1 = eq_sub(p, c3, h0e, "h0", "(/)", G1)
        y0 = c3.st("syl2anc", [L3(pfV, "%s e. _V" % PF0), L3(pV, "P e. _V"), p.st("kconsv0", [], "( ( %s e. _V /\\ P e. _V ) -> ( %s ` (/) ) = P )" % (PF0, Q0))], "( %s ` (/) ) = P" % Q0)
        assert Y1 == GVL(Q0, NFM, CVSq(Q0, NFM), "( %s ` (/) )" % Q0)
        y2, Y2 = eq_sub(p, c3, y0, "( %s ` (/) )" % Q0, "P", Y1)
        assert Y2 == GVL(Q0, NFM, CVSq(Q0, NFM), "P")
        GV0 = GVq(Q0, NFM, CVSq(Q0, NFM), "P")
        A3 = Arith(p, c3, {NF: L3(nfO, om(NF)), Mm: L3(mmO, om(Mm))})
        nM = c3.st("mpi", [p.st("elirr", [], "-. %s e. %s" % (NFM, NFM)), c3.st("ssneld", [A3.le(NF, NFM)], "( -. %s e. %s -> -. %s e. %s )" % (NFM, NFM, NFM, NF))], "-. %s e. %s" % (NFM, NF))
        IN2 = "if ( %s = %s , %s , %s )" % (NFM, NFM, JCV("P"), NCq(Q0, NFM, CVSq(Q0, NFM), "P"))
        assert GV0 == "if ( %s e. %s , %s , %s )" % (NFM, NF, MCV(NFM, "P"), IN2)
        i1 = c3.st("syl", [nM, p.st("iffalse", [], "( -. %s e. %s -> %s = %s )" % (NFM, NF, GV0, IN2))], "%s = %s" % (GV0, IN2))
        i2 = c3.st("a1i", [p.st("ax-mp", [p.st("eqid", [], "%s = %s" % (NFM, NFM)), p.st("iftrue", [], "( %s = %s -> %s = %s )" % (NFM, NFM, IN2, JCV("P")))], "%s = %s" % (IN2, JCV("P")))], "%s = %s" % (IN2, JCV("P")))
        gvq = c3.st("eqtrd", [c3.st("eqtrd", [i1, i2], "%s = %s" % (GV0, JCV("P"))), L3(jq, "%s = Q" % JCV("P"))], "%s = Q" % GV0)
        gvL = c3.st("eqeltrd", [gvq, L3(qL, "Q e. LW")], "%s e. LW" % GV0)
        i3 = c3.st("syl", [gvL, p.st("iftrue", [], "( %s e. LW -> %s = %s )" % (GV0, Y2, GV0))], "%s = %s" % (Y2, GV0))
        lhs0 = c3.st("eqtrd", [c3.st("eqtrd", [c3.st("3eqtrd", [L3(posa, POSq("h0")), g1, y1], "( ( %s ` %s ) ` h0 ) = %s" % (CT, Q0, Y1)), y2], "( ( %s ` %s ) ` h0 ) = %s" % (CT, Q0, Y2)), i3],
                          "( ( %s ` %s ) ` h0 ) = %s" % (CT, Q0, GV0))
        lhs = c3.st("eqtrd", [lhs0, gvq], "( ( %s ` %s ) ` h0 ) = Q" % (CT, Q0))
        r1, R1 = eq_sub(p, c3, h0e, "h0", "(/)", "( %s ` h0 )" % ZU)
        r2 = c3.st("syl2anc", [L3(pfuV, "%s e. _V" % PFU), L3(qV, "Q e. _V"), p.st("kconsv0", [], "( ( %s e. _V /\\ Q e. _V ) -> ( %s ` (/) ) = Q )" % (PFU, ZU))], "( %s ` (/) ) = Q" % ZU)
        low = c3.st("eqtr4d", [lhs, c3.st("eqtrd", [r1, r2], "( %s ` h0 ) = Q" % ZU)], GOAL("h0"))
        # h0 = suc g0: a motive or a minor premise
        c4 = Ctx(p, (c2.t, "-. h0 = (/)"))
        ch4 = ch2 + [c4.H]
        hO4 = up(p, hO, "h0 e. _om", [c2.H, c4.H])
        hne = c4.st("sylibr", [c4.get("-. h0 = (/)"), p.st("df-ne", [], "( h0 =/= (/) <-> -. h0 = (/) )")], "h0 =/= (/)")
        ex = c4.st("syl2anc", [hO4, hne, p.st("nnsuc", [], "( ( h0 e. _om /\\ h0 =/= (/) ) -> E. g0 e. _om h0 = suc g0 )")], "E. g0 e. _om h0 = suc g0")
        C5a = (c4.t, "g0 e. _om")
        c5 = Ctx(p, (C5a, "h0 = suc g0"))
        ch5 = ch4 + [tstr(C5a), c5.H]
        L5 = lambda lab, st: up(p, lab, st, ch5)
        gO, hsg = c5.get("g0 e. _om"), c5.get("h0 = suc g0")
        nfm5, f5 = L5(nfmO, om(NFM)), L5(fO, om(F))
        sgN = c5.st("eqeltrrd", [hsg, c5.get("h0 e. %s" % NS)], "suc g0 e. %s" % NS)
        gN = c5.st("mpbird", [sgN, c5.st("syl", [c5.st("syl", [nfm5, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NFM, NFM))], "Ord %s" % NFM),
                                                 p.st("ordsucelsuc", [], "( Ord %s -> ( g0 e. %s <-> suc g0 e. %s ) )" % (NFM, NFM, NS))], "( g0 e. %s <-> suc g0 e. %s )" % (NFM, NS))], "g0 e. %s" % NFM)
        B = KS(NFM, "g0")
        br = c5.st("syl2anc", [nfm5, gN, p.st("ksbreg", [], "( ( %s e. _om /\\ g0 e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = g0 ) )" % (NFM, NFM, B, NFM, NFM, B))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = g0 )" % (B, NFM, NFM, B))
        bN = c5.st("simpld", [br], "%s e. %s" % (B, NFM))
        bO = c5.st("syl2anc", [bN, nfm5, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (B, NFM, NFM, B))], om(B))
        # the left side at suc g0
        s1, S1 = eq_sub(p, c5, hsg, "h0", "suc g0", GVa)
        assert S1 == GVL(Q0, KS(NS, "suc g0"), CVSq(Q0, KS(NS, "suc g0")), "( %s ` suc g0 )" % Q0)
        kss = c5.st("syl2anc", [nfm5, gN, p.st("ksbss", [], "( ( %s e. _om /\\ g0 e. %s ) -> %s = %s )" % (NFM, NFM, KS(NS, "suc g0"), B))], "%s = %s" % (KS(NS, "suc g0"), B))
        s2, S2 = eq_sub(p, c5, kss, KS(NS, "suc g0"), B, S1)
        Y = "( w0 ` ( %s +o g0 ) )" % F
        sh5 = rsp_at(p, c5, "u", "g0", "_om", SHb, L5(shl, SH), gO)
        s3, S3 = eq_sub(p, c5, sh5, "( %s ` suc g0 )" % Q0, Y, S2)
        assert S3 == GVL(Q0, B, CVSq(Q0, B), Y)
        AQ = CVSq(Q0, B)
        bS = c5.st("syl", [c5.st("syl", [bN, p.st("elelsuc", [], "( %s e. %s -> %s e. %s )" % (B, NFM, B, NS))], "%s e. %s" % (B, NS)), p.st("elelsuc", [], "( %s e. %s -> %s e. suc %s )" % (B, NS, B, NS))], "%s e. suc %s" % (B, NS))
        aqD = rsp_at(p, c5, "k", B, "suc %s" % NS, lambda k: "%s e. %s" % (CVSq(Q0, k), D2), L5(csd, CSD), bS)
        yL = c5.st("syl", [L5(w0D, "w0 e. %s" % D2), p.st("kfvlw", [], "( w0 e. %s -> %s e. LW )" % (D2, Y))], "%s e. LW" % Y)
        e1 = rsp_at(p, c5, "b", B, NFM, lambda b: "A. a e. %s A. y e. LW %s" % (D2, C1q(b, "a", "y")), L5(c1, C1), bN)
        e2 = rsp_at(p, c5, "a", AQ, D2, lambda a: "A. y e. LW %s" % C1q(B, a, "y"), e1, aqD)
        e3 = rsp_at(p, c5, "y", Y, "LW", lambda y: C1q(B, AQ, y), e2, yL)
        bsN = c5.st("syl", [bN, p.st("elelsuc", [], "( %s e. %s -> %s e. suc %s )" % (B, NFM, B, NFM))], "%s e. suc %s" % (B, NFM))
        e4 = rsp_at(p, c5, "k", B, "suc %s" % NFM, C2q, L5(c2l, C2), bsN)
        e5, E5 = eq_sub(p, c5, e4, AQ, CVSr("w0", B), GRL("w0", B, AQ, Y))
        lhs = c5.st("eqtrd", [c5.st("eqtrd", [c5.st("3eqtrd", [L5(posa, POSq("h0")), s1, s2], "( ( %s ` %s ) ` h0 ) = %s" % (CT, Q0, S2)), s3], "( ( %s ` %s ) ` h0 ) = %s" % (CT, Q0, S3)),
                                  c5.st("eqtrd", [e3, e5], "%s = %s" % (S3, E5))], "( ( %s ` %s ) ` h0 ) = %s" % (CT, Q0, E5))
        # the right side at suc g0
        z1, Z1 = eq_sub(p, c5, hsg, "h0", "suc g0", "( %s ` h0 )" % ZU)
        z2 = c5.st("syl3anc", [L5(pfuV, "%s e. _V" % PFU), L5(qV, "Q e. _V"), gO, p.st("kconsvs", [], "( ( %s e. _V /\\ Q e. _V /\\ g0 e. _om ) -> %s = ( %s ` g0 ) )" % (PFU, Z1, PFU))],
                   "%s = ( %s ` g0 )" % (Z1, PFU))
        CY = "( %s ` ( %s +o g0 ) )" % (CN, F)
        z3 = c5.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (PFU, PFU)), p.st("!cong", [], "( w = g0 -> ( %s ` ( %s +o w ) ) = %s )" % (CN, F, CY)), gO,
                               c5.st("a1i", [p.st("fvex", [], "%s e. _V" % CY)], "%s e. _V" % CY)], "( %s ` g0 ) = %s" % (PFU, CY))
        inv = c5.st("syl2anc", [nfm5, gN, p.st("ksbinvg", [], "( ( %s e. _om /\\ g0 e. %s ) -> ( suc g0 +o %s ) = %s )" % (NFM, NFM, B, NFM))], "( suc g0 +o %s ) = %s" % (B, NFM))
        A5 = Arith(p, c5, {"g0": gO, B: bO, F: f5})
        SFB = "( suc ( %s +o g0 ) +o %s )" % (F, B)
        n1 = c5.st("oveq1d", [c5.st("eqcomd", [inv], "%s = ( suc g0 +o %s )" % (NFM, B))], "%s = ( ( suc g0 +o %s ) +o %s )" % (NLr, B, F))
        n2 = c5.st("eqtrd", [n1, A5.eq("( ( suc g0 +o %s ) +o %s )" % (B, F), SFB)], "%s = %s" % (NLr, SFB))
        fgN = c5.st("eleqtrrd", [A5.lt("( %s +o g0 )" % F, SFB), n2], "( %s +o g0 ) e. %s" % (F, NLr))
        pr5 = rsp_at(p, c5, "o", "( %s +o g0 )" % F, NLr, POSr, L5(por, POR), fgN)
        B2 = KS(NLr, "( %s +o g0 )" % F)
        m1, M1 = eq_sub(p, c5, n2, NLr, SFB, B2)
        m2 = c5.st("syl2anc", [A5.mem("suc ( %s +o g0 )" % F), bO, p.st("ksbadd", [], "( ( suc ( %s +o g0 ) e. _om /\\ %s e. _om ) -> %s = %s )" % (F, B, M1, B))], "%s = %s" % (M1, B))
        b2e = c5.st("eqtrd", [m1, m2], "%s = %s" % (B2, B))
        GR2 = GRL("w0", B2, CVSr("w0", B2), Y)
        q1, Q1 = eq_sub(p, c5, b2e, B2, B, GR2)
        assert Q1 == E5
        rhs = c5.st("eqtrd", [c5.st("3eqtrd", [z1, z2, z3], "( %s ` h0 ) = %s" % (ZU, CY)), c5.st("eqtrd", [pr5, q1], "%s = %s" % (CY, Q1))], "( %s ` h0 ) = %s" % (ZU, E5))
        hi = c5.st("eqtr4d", [lhs, rhs], GOAL("h0"))
        rl = p.st("rexlimdva", [p.st("ex", [hi], "( %s -> ( h0 = suc g0 -> %s ) )" % (tstr(C5a), GOAL("h0")))], "( %s -> ( E. g0 e. _om h0 = suc g0 -> %s ) )" % (c4.H, GOAL("h0")))
        high = c4.st("mpd", [ex, rl], GOAL("h0"))
        return p.st("pm2.61dan", [low, high], "( %s -> %s )" % (c2.H, GOAL("h0")))
    ral_intro(p, c, "o", "h0", NS, GOAL, pr)
    p.done()


if __name__ == "__main__":
    gen_kargagw()
    open("k106k.msrc", "w").write("\n".join(kh.L) + "\n")
