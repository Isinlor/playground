#!/usr/bin/env python3
"""Step 4d (k79, eighteenth part): kfldkt, the fields of a rule's converted
valuation ` CNV ( w0 ) ` convert back by ` KTo ` : an auxiliary field (its
index in ` X ` , a recursive field ` ( A +o r ) ` whose target is auxiliary)
holds the inverse conversion of ` w0 ` 's field, which ` KTo ` sends back
(the former family's ` HJ ` at the target, with the field's typing at ` V `
from ` kfldv ` , ` km0v ` ), and the other fields are kept ( ` kcnvval ` ,
` FCV ` ).  This is ` krhstr ` 's ` FLD ` .  Writes k79r.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from karith import Arith
from k13b import KPS, up, rw, eq_sub
from k13c import rsp_at, ral_intro
from k16a import DM, BD
from k24a import KXT
from k63a import D1, D2, D3
from k64a import KTO
from k72a import NFM
from k77b import NLr, GRq, GRL, CVSr, CNV, NCr, FCV, FTr
from k41h import NF, Mm, Fs
from k74a import KRECTY_H, MCV, B0
from k77d import KCNVVAL_H, KCNVVAL_C
from k79g import KFLDV_H, KFLDV_C, SGs
from k79i import KM0V_H, KM0V_C
from k79a import M0
from k79j import FAM, FAMb, KRt, PFH, PFb, FTe, XNe, LLe, BNe, TDe, TGKe, CSTe, IAe, VSe, extract
del kh.L[:]

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
CN = CNV("w0")
XTw = KXT("E", NLr, "s", B0, "V")
KS = lambda o: "( KSb ` <. %s , suc %s >. )" % (fJ, o)
FLDb = lambda o: "( ( %s e. X -> %s = ( w0 ` %s ) ) /\\ ( -. %s e. X -> ( %s ` %s ) = ( w0 ` %s ) ) )" % (KS(o), KTO("( %s ` %s )" % (CN, o)), o, KS(o), CN, o, o)
FLD = "A. o e. %s %s" % (fJ, FLDb("o"))
KFLDCV_H = ((("s e. %s" % D1, "S = %s" % SGs, "U e. %s" % D3), ("V e. %s" % D3, om(NF), om(Mm)), (om(fJ), "X C_ %s" % fJ, "A. k e. X -. k e. A")),
            (("A e. _om", "G e. _om", "( A +o G ) = %s" % fJ), ("E e. KEx", KPS("E", NLr), "w0 e. %s" % XTw), (FAM, PFH)))
KFLDCV_C = FLD


def gen_kfldkt():
    p = P("kfldkt", "The fields of a rule's converted valuation convert back by ` KTo ` to the rule valuation's fields.")
    c = Ctx(p, KFLDCV_H)
    g = c.get
    sS, vD, nfO, mmO, fO, eK, kpE, wX = g("s e. %s" % D1), g("V e. %s" % D3), g(om(NF)), g(om(Mm)), g(om(fJ)), g("E e. KEx"), g(KPS("E", NLr)), g("w0 e. %s" % XTw)
    aO, gO = g("A e. _om"), g("G e. _om")
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO})
    nlO, nfmO = A.mem(NLr), A.mem(NFM)
    b0D = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (B0, D2))], "%s e. %s" % (B0, D2))
    CTX = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, B0, D2, D3)
    EK3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPS("E", NLr))
    SHR = "( w0 e. %s /\\ A. v e. _om ( w0 ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NLr, B0)
    shr = c.st("syl21anc", [c.st("3jca", [sS, b0D, vD], CTX), c.st("3jca", [eK, nlO, kpE], EK3), wX, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ w0 e. %s ) -> %s )" % (CTX, EK3, XTw, SHR))], SHR)
    w0D = c.st("simpld", [shr], "w0 e. %s" % D2)
    cnv = kasm.apply(p, c, "kcnvval", KCNVVAL_H, KCNVVAL_C, {"w0 e. %s" % D2: w0D})
    KSr = lambda o: "( KSb ` <. %s , suc %s >. )" % (NLr, o)
    POSr = lambda o: "( %s ` %s ) = %s" % (CN, o, GRL("w0", KSr(o), CVSr("w0", KSr(o)), "( w0 ` %s )" % o))
    POR = "A. o e. %s %s" % (NLr, POSr("o"))
    por = c.st("simp1d", [cnv], POR)
    fsub = c.st("syl2anc", [fO, nfmO, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (fJ, NFM, fJ, NLr))], "%s C_ %s" % (fJ, NLr))

    def pf(c2):
        ch = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch)
        aF = c2.get("h0 e. %s" % fJ)
        fO2, nf2, mm2 = L2(fO, om(fJ)), L2(nfO, om(NF)), L2(mmO, om(Mm))
        FI = KS("h0")
        kr = c2.st("syl2anc", [fO2, aF, p.st("ksbreg", [], "( ( %s e. _om /\\ h0 e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = h0 ) )" % (fJ, fJ, FI, fJ, fJ, FI))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = h0 )" % (FI, fJ, fJ, FI))
        fiF, fia = c2.st("simpld", [kr], "%s e. %s" % (FI, fJ)), c2.st("simprd", [kr], "( KSb ` <. %s , suc %s >. ) = h0" % (fJ, FI))
        fiO = c2.st("syl2anc", [fiF, fO2, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (FI, fJ, fJ, FI))], om(FI))
        aO2 = c2.st("syl2anc", [aF, fO2, p.st("elnn", [], "( ( h0 e. %s /\\ %s e. _om ) -> h0 e. _om )" % (fJ, fJ))], "h0 e. _om")
        aN = c2.st("sseldd", [L2(fsub, "%s C_ %s" % (fJ, NLr)), aF], "h0 e. %s" % NLr)
        pr = rsp_at(p, c2, "o", "h0", NLr, POSr, L2(por, POR), aN)
        inv = c2.st("syl2anc", [fO2, aF, p.st("ksbinvg", [], "( ( %s e. _om /\\ h0 e. %s ) -> ( suc h0 +o %s ) = %s )" % (fJ, fJ, FI, fJ))], "( suc h0 +o %s ) = %s" % (FI, fJ))
        A2 = Arith(p, c2, {NF: nf2, Mm: mm2, "h0": aO2, FI: fiO})
        BB = "( %s +o %s )" % (NFM, FI)
        SB = "( suc h0 +o %s )" % BB
        n1 = c2.st("oveq2d", [c2.st("eqcomd", [inv], "%s = ( suc h0 +o %s )" % (fJ, FI))], "%s = ( %s +o ( suc h0 +o %s ) )" % (NLr, NFM, FI))
        n2 = c2.st("eqtrd", [n1, A2.eq("( %s +o ( suc h0 +o %s ) )" % (NFM, FI), SB)], "%s = %s" % (NLr, SB))
        b1, B1 = eq_sub(p, c2, n2, NLr, SB, KSr("h0"))
        b2 = c2.st("syl2anc", [A2.mem("suc h0"), A2.mem(BB), p.st("ksbadd", [], "( ( suc h0 e. _om /\\ %s e. _om ) -> %s = %s )" % (BB, B1, BB))], "%s = %s" % (B1, BB))
        Y = "( w0 ` h0 )"
        q1, Q1 = eq_sub(p, c2, c2.st("eqtrd", [b1, b2], "%s = %s" % (KSr("h0"), BB)), KSr("h0"), BB, GRL("w0", KSr("h0"), CVSr("w0", KSr("h0")), Y))
        AQ = CVSr("w0", BB)
        GQ = GRq("w0", BB, AQ, Y)
        assert Q1 == "if ( %s e. LW , %s , (/) )" % (GQ, GQ)
        nNF = c2.st("mpi", [p.st("elirr", [], "-. %s e. %s" % (BB, BB)), c2.st("ssneld", [A2.le(NF, BB)], "( -. %s e. %s -> -. %s e. %s )" % (BB, BB, BB, NF))], "-. %s e. %s" % (BB, NF))
        nNM = c2.st("mpi", [p.st("elirr", [], "-. %s e. %s" % (BB, BB)), c2.st("ssneld", [A2.le(NFM, BB)], "( -. %s e. %s -> -. %s e. %s )" % (BB, BB, BB, NFM))], "-. %s e. %s" % (BB, NFM))
        IN2 = "if ( %s e. %s , %s , %s )" % (BB, NFM, NCr("w0", BB, AQ, Y), FCV(BB, Y))
        i1 = c2.st("syl", [nNF, p.st("iffalse", [], "( -. %s e. %s -> %s = %s )" % (BB, NF, GQ, IN2))], "%s = %s" % (GQ, IN2))
        i2 = c2.st("syl", [nNM, p.st("iffalse", [], "( -. %s e. %s -> %s = %s )" % (BB, NFM, IN2, FCV(BB, Y)))], "%s = %s" % (IN2, FCV(BB, Y)))
        ft = c2.st("syl2anc", [L2(nfmO, om(NFM)), fiO, p.st("ksbadd", [], "( ( %s e. _om /\\ %s e. _om ) -> %s = %s )" % (NFM, FI, FTr(BB), FI))], "%s = %s" % (FTr(BB), FI))
        f1, F1 = eq_sub(p, c2, ft, FTr(BB), FI, FCV(BB, Y))
        R = "( KSb ` <. %s , A >. )" % FI
        TGK = TGKe(R)
        LY = "( ( L' ` %s ) ` %s )" % (TGK, Y)
        G1 = "if ( %s e. X , %s , %s )" % (FI, LY, Y)
        assert F1 == G1, (F1[:300], G1[:300])
        gq = c2.st("3eqtrd", [i1, i2, f1], "%s = %s" % (GQ, G1))
        yL = c2.st("syl", [L2(w0D, "w0 e. %s" % D2), p.st("kfvlw", [], "( w0 e. %s -> %s e. LW )" % (D2, Y))], "%s e. LW" % Y)
        CA = "( %s ` h0 )" % CN
        # not auxiliary: kept
        c4 = Ctx(p, (c2.t, "-. %s e. X" % FI))
        L4 = lambda lab, st: up(p, lab, st, [c2.H, c4.H])
        nx = c4.get("-. %s e. X" % FI)
        g4 = c4.st("eqtrd", [L4(gq, "%s = %s" % (GQ, G1)), c4.st("syl", [nx, p.st("iffalse", [], "( -. %s e. X -> %s = %s )" % (FI, G1, Y))], "%s = %s" % (G1, Y))], "%s = %s" % (GQ, Y))
        it4 = c4.st("syl", [c4.st("eqeltrd", [g4, L4(yL, "%s e. LW" % Y)], "%s e. LW" % GQ), p.st("iftrue", [], "( %s e. LW -> %s = %s )" % (GQ, Q1, GQ))], "%s = %s" % (Q1, GQ))
        e4 = c4.st("eqtrd", [c4.st("3eqtrd", [L4(pr, POSr("h0")), L4(q1, "%s = %s" % (GRL("w0", KSr("h0"), CVSr("w0", KSr("h0")), Y), Q1)), it4], "%s = %s" % (CA, GQ)), g4], "%s = %s" % (CA, Y))
        r4 = c4.st("jca", [c4.st("pm2.21d", [nx], "( %s e. X -> %s = %s )" % (FI, KTO(CA), Y)), c4.st("a1d", [e4], "( -. %s e. X -> %s = %s )" % (FI, CA, Y))], FLDb("h0"))
        # auxiliary: h0 recursive field whose target is auxiliary, converted back by KTo
        c3 = Ctx(p, (c2.t, "%s e. X" % FI))
        ch3 = ch + [c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        xi = c3.get("%s e. X" % FI)
        nA = rsp_at(p, c3, "k", FI, "X", lambda k: "-. %s e. A" % k, c3.get("A. k e. X -. k e. A"), xi)
        ge = c3.st("syl3anc", [c3.get("A e. _om"), L3(fiO, om(FI)), nA, p.st("ksbgeg", [], "( ( A e. _om /\\ %s e. _om /\\ -. %s e. A ) -> ( %s e. _om /\\ ( A +o %s ) = %s ) )" % (FI, FI, R, R, FI))],
                   "( %s e. _om /\\ ( A +o %s ) = %s )" % (R, R, FI))
        rO, arf = c3.st("simpld", [ge], om(R)), c3.st("simprd", [ge], "( A +o %s ) = %s" % (R, FI))
        arF = c3.st("eqeltrd", [arf, L3(fiF, "%s e. %s" % (FI, fJ))], "%s e. %s" % (IAe(R), fJ))
        rG = c3.st("mpbird", [c3.st("eleqtrrd", [arF, c3.get("( A +o G ) = %s" % fJ)], "%s e. ( A +o G )" % IAe(R)),
                              c3.st("syl3anc", [rO, c3.get("G e. _om"), c3.get("A e. _om"), p.st("nnaord", [], "( ( %s e. _om /\\ G e. _om /\\ A e. _om ) -> ( %s e. G <-> %s e. ( A +o G ) ) )" % (R, R, IAe(R)))],
                                      "( %s e. G <-> %s e. ( A +o G ) )" % (R, IAe(R)))], "%s e. G" % R)
        pfr = rsp_at(p, c3, "e", R, "G", PFb, c3.get(PFH), rG)
        ft3 = c3.st("simp1d", [pfr], FTe(R))
        xl3 = c3.st("simp2d", [pfr], "( %s /\\ %s )" % (XNe(R), LLe(R)))
        bt3 = c3.st("simp3d", [pfr], "( %s /\\ %s )" % (BNe(R), TDe(R)))
        xn3, ll3 = c3.st("simpld", [xl3], XNe(R)), c3.st("simprd", [xl3], LLe(R))
        bn3, td3 = c3.st("simpld", [bt3], BNe(R)), c3.st("simprd", [bt3], TDe(R))
        xr, _ = rw(p, c3, xi, "%s e. X" % FI, c3.st("eqcomd", [arf], "%s = %s" % (FI, IAe(R))), FI, IAe(R))
        nT = c3.st("mpbid", [xr, xn3], "-. %s e. N" % TGK)
        # the field's value at V
        mv = {"I": IAe(R), "K": R}
        kfv = kasm.apply(p, c3, "kfldv", tinst(KFLDV_H, mv), tinst(KFLDV_C, mv), {"w0 e. %s" % XTw: c3.get("w0 e. %s" % XTw), "%s = %s" % (DM("E", "( %s +o %s )" % (NFM, IAe(R))), CSTe(R)): c3.st("simp2d", [ft3], "%s = %s" % (DM("E", "( %s +o %s )" % (NFM, IAe(R))), CSTe(R))),
                                                                               "%s e. %s" % (IAe(R), fJ): arF})
        vV = kasm.apply(p, c3, "km0v", tinst(KM0V_H, {"W": "w0", "X": "V", "I": IAe(R)}), tinst(KM0V_C, {"W": "w0", "X": "V", "I": IAe(R)}), {"w0 e. %s" % D2: L3(w0D, "w0 e. %s" % D2), "%s e. %s" % (IAe(R), fJ): arF})
        M0A = tinst(M0, {"E": IAe(R)})
        PV = "( ( KI ` %s ) ` <. s , <. w0 , V >. >. )" % M0A
        k1 = c3.st("eqeltrrd", [vV, kfv], "( w0 ` %s ) e. %s" % (KS(IAe(R)), VSe(R, "V")))
        k2, K2 = rw(p, c3, k1, "( w0 ` %s ) e. %s" % (KS(IAe(R)), VSe(R, "V")), arf, IAe(R), FI)
        k3, K3 = rw(p, c3, k2, K2, L3(fia, "( KSb ` <. %s , suc %s >. ) = h0" % (fJ, FI)), KS(FI), "h0")
        assert K3 == "%s e. %s" % (Y, VSe(R, "V"))
        l1 = c3.st("mpd", [nT, ll3], "A. y' e. %s ( ( L' ` %s ) ` y' ) e. %s" % (VSe(R, "V"), TGK, VSe(R, "U")))
        l2 = rsp_at(p, c3, "y'", Y, VSe(R, "V"), lambda y: "( ( L' ` %s ) ` %s ) e. %s" % (TGK, y, VSe(R, "U")), l1, k3)
        lyL = c3.st("elin2d", [l2], "%s e. LW" % LY)
        g3 = c3.st("eqtrd", [L3(gq, "%s = %s" % (GQ, G1)), c3.st("syl", [xi, p.st("iftrue", [], "( %s e. X -> %s = %s )" % (FI, G1, LY))], "%s = %s" % (G1, LY))], "%s = %s" % (GQ, LY))
        it3 = c3.st("syl", [c3.st("eqeltrd", [g3, lyL], "%s e. LW" % GQ), p.st("iftrue", [], "( %s e. LW -> %s = %s )" % (GQ, Q1, GQ))], "%s = %s" % (Q1, GQ))
        e3 = c3.st("eqtrd", [c3.st("3eqtrd", [L3(pr, POSr("h0")), L3(q1, "%s = %s" % (GRL("w0", KSr("h0"), CVSr("w0", KSr("h0")), Y), Q1)), it3], "%s = %s" % (CA, GQ)), g3], "%s = %s" % (CA, LY))
        # KTo sends the inverse conversion back ( HJ at the target )
        fam = rsp_at(p, c3, "t1", TGK, "dom ( 1st ` D )", FAMb, c3.get(FAM), td3)
        kri = c3.st("simpld", [fam], tstr(KRt(TGK)))
        MF = {"E": TGK, "G": "( ( U ` ( R ` %s ) ) ` s )" % TGK, "L": "( L' ` %s )" % TGK}
        HJl = tinst(leaves(KRECTY_H)[15], MF)
        hj = extract(c3, kri, KRt(TGK), HJl)
        NM = "( 1st ` ( ( 1st ` D ) ` %s ) )" % TGK
        VSN = "( ( ( V ` %s ) ` S ) i^i LW )" % NM
        USN = "( ( ( U ` %s ) ` S ) i^i LW )" % NM
        HJB = lambda y: "( ( ( L' ` %s ) ` %s ) e. %s /\\ %s = %s )" % (TGK, y, USN, KTO("( ( L' ` %s ) ` %s )" % (TGK, y)), y)
        assert HJl == "( -. %s e. N -> A. y' e. %s %s )" % (TGK, VSN, HJB("y'"))
        h1 = c3.st("mpd", [nT, hj], "A. y' e. %s %s" % (VSN, HJB("y'")))
        yN, _ = rw(p, c3, k3, K3, bn3, "( B ` %s )" % R, NM)
        h2 = rsp_at(p, c3, "y'", Y, VSN, HJB, h1, yN)
        kt = c3.st("simprd", [h2], "%s = %s" % (KTO(LY), Y))
        kta = c3.st("eqtrd", [c3.st("fveq2d", [c3.st("opeq2d", [c3.st("opeq2d", [c3.st("opeq2d", [c3.st("opeq2d", [c3.st("opeq2d", [c3.st("opeq2d", [e3], "<. M , %s >. = <. M , %s >." % (CA, LY))],
                                                                                                                        "<. N , <. M , %s >. >. = <. N , <. M , %s >. >." % (CA, LY))],
                                                                                                         "<. Z , <. N , <. M , %s >. >. >. = <. Z , <. N , <. M , %s >. >. >." % (CA, LY))],
                                                                                         "<. T , <. Z , <. N , <. M , %s >. >. >. >. = <. T , <. Z , <. N , <. M , %s >. >. >. >." % (CA, LY))],
                                                                         "<. S , <. T , <. Z , <. N , <. M , %s >. >. >. >. >. = <. S , <. T , <. Z , <. N , <. M , %s >. >. >. >. >." % (CA, LY))],
                                                         "<. D , <. S , <. T , <. Z , <. N , <. M , %s >. >. >. >. >. >. = <. D , <. S , <. T , <. Z , <. N , <. M , %s >. >. >. >. >. >." % (CA, LY))],
                                       "%s = %s" % (KTO(CA), KTO(LY))), kt], "%s = %s" % (KTO(CA), Y))
        r3 = c3.st("jca", [c3.st("a1d", [kta], "( %s e. X -> %s = %s )" % (FI, KTO(CA), Y)), c3.st("pm2.21d", [c3.st("notnotd", [xi], "-. -. %s e. X" % FI)], "( -. %s e. X -> %s = %s )" % (FI, CA, Y))], FLDb("h0"))
        return p.st("pm2.61dan", [r3, r4], "( %s -> %s )" % (c2.H, FLDb("h0")))
    ral_intro(p, c, "o", "h0", fJ, FLDb, pf)
    p.done()


if __name__ == "__main__":
    gen_kfldkt()
    open("k79r.msrc", "w").write("\n".join(kh.L) + "\n")
