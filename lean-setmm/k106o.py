#!/usr/bin/env python3
"""v3 copy of k96o (base ` Z ` , a hypothesis): kfldjqwp, the entry of a rule's converted
valuation ` CNV ( w0 ) ` at the variable of the recursive field
` ( A +o K ) ` is the field's value converted by ` ( L' ` TGK ) ` when the
field's target ` TGK ` is an auxiliary former and kept when it is an
original one ( ` kcnvvalw ` at the field's binder, ` FCV ` ; the field is
auxiliary exactly when its target is).  With ` kfldv ` this is ` kihtrw ` 's
` JQ ` .  Writes k106o.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx
import kasm
from karith import Arith
from k13b import up, eq_sub
from k13c import rsp_at
from k63a import D2
from k72a import NFM
from k41h import NF, Mm, Fs
from k105b import MCV
from k105e import B0
from k106g import NLr, GRq, GRL, CVSr, CNV, NCr, FCV, FTr, TGF
from k106h import KCNVVAL_H, KCNVVAL_C
del kh.L[:]

KTW = k92b.KTW

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
I = "( A +o K1 )"
KS1 = "( KSb ` <. %s , suc %s >. )" % (fJ, I)
Y = "( w0 ` %s )" % KS1
TGK = "( KTg ` <. D , ( B ` K1 ) >. )"
LY = "( ( L' ` %s ) ` %s )" % (TGK, Y)
KFLDJQ_H = ((("w0 e. %s" % D2, om(NF), om(Mm)), (om(fJ), "A e. _om", "K1 e. _om"), "%s e. %s" % (B0, D2)), ("%s e. %s" % (I, fJ), "( %s e. X <-> -. %s e. N )" % (I, TGK), "( -. %s e. N -> %s e. LW )" % (TGK, LY)))
CN = CNV("w0")
KFLDJQ_C = "if ( %s e. N , %s , %s ) = ( %s ` %s )" % (TGK, Y, LY, CN, KS1)


def gen_kfldjqw():
    p = P("kfldjqwp", "The entry of a rule's converted valuation at a recursive field's variable is the field's value converted when its target is auxiliary and kept otherwise.")
    c = Ctx(p, KFLDJQ_H)
    g = c.get
    w0D, nfO, mmO, fO, aO, kO = g("w0 e. %s" % D2), g(om(NF)), g(om(Mm)), g(om(fJ)), g("A e. _om"), g("K1 e. _om")
    iF, xn, ll = g("%s e. %s" % (I, fJ)), g(KFLDJQ_H[1][1]), g(KFLDJQ_H[1][2])
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO, "A": aO, "K1": kO})
    nlO, nfmO, iO = A.mem(NLr), A.mem(NFM), A.mem(I)
    cnv = kasm.apply(p, c, "kcnvvalwp", KCNVVAL_H, KCNVVAL_C, {})
    KSr = lambda o: "( KSb ` <. %s , suc %s >. )" % (NLr, o)
    POSr = lambda o: "( %s ` %s ) = %s" % (CN, o, GRL("w0", KSr(o), CVSr("w0", KSr(o)), "( w0 ` %s )" % o))
    POR = "A. o e. %s %s" % (NLr, POSr("o"))
    por = c.st("simp1d", [cnv], POR)
    kr = c.st("syl2anc", [fO, iF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fJ, I, fJ, KS1, fJ, fJ, KS1, I))],
              "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (KS1, fJ, fJ, KS1, I))
    ksF = c.st("simpld", [kr], "%s e. %s" % (KS1, fJ))
    ksO = c.st("syl2anc", [ksF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KS1, fJ, fJ, KS1))], om(KS1))
    fsub = c.st("syl2anc", [fO, nfmO, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (fJ, NFM, fJ, NLr))], "%s C_ %s" % (fJ, NLr))
    ksN = c.st("sseldd", [fsub, ksF], "%s e. %s" % (KS1, NLr))
    pos = rsp_at(p, c, "o", KS1, NLr, POSr, por, ksN)
    # the binder of the field's variable
    BB = "( %s +o %s )" % (NFM, I)
    inv = c.st("syl2anc", [fO, iF, p.st("ksbinvg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( suc %s +o %s ) = %s )" % (fJ, I, fJ, I, KS1, fJ))], "( suc %s +o %s ) = %s" % (I, KS1, fJ))
    A2 = Arith(p, c, {NF: nfO, Mm: mmO, "A": aO, "K1": kO, KS1: ksO})
    SB = "( suc %s +o %s )" % (KS1, BB)
    n1 = c.st("oveq2d", [c.st("eqcomd", [inv], "%s = ( suc %s +o %s )" % (fJ, I, KS1))], "%s = ( %s +o ( suc %s +o %s ) )" % (NLr, NFM, I, KS1))
    n2 = c.st("eqtrd", [n1, A2.eq("( %s +o ( suc %s +o %s ) )" % (NFM, I, KS1), SB)], "%s = %s" % (NLr, SB))
    m1, M1 = eq_sub(p, c, n2, NLr, SB, KSr(KS1))
    m2 = c.st("syl2anc", [A2.mem("suc %s" % KS1), A2.mem(BB), p.st("ksbadd", [], "( ( suc %s e. _om /\\ %s e. _om ) -> %s = %s )" % (KS1, BB, M1, BB))], "%s = %s" % (M1, BB))
    be = c.st("eqtrd", [m1, m2], "%s = %s" % (KSr(KS1), BB))
    G0 = GRL("w0", KSr(KS1), CVSr("w0", KSr(KS1)), Y)
    q1, Q1 = eq_sub(p, c, be, KSr(KS1), BB, G0)
    AQ = CVSr("w0", BB)
    GQ = GRq("w0", BB, AQ, Y)
    assert Q1 == GRL("w0", BB, AQ, Y) == "if ( %s e. LW , %s , (/) )" % (GQ, GQ)
    nNF = c.st("mpi", [p.st("elirr", [], "-. %s e. %s" % (BB, BB)), c.st("ssneld", [A2.le(NF, BB)], "( -. %s e. %s -> -. %s e. %s )" % (BB, BB, BB, NF))], "-. %s e. %s" % (BB, NF))
    nNM = c.st("mpi", [p.st("elirr", [], "-. %s e. %s" % (BB, BB)), c.st("ssneld", [A2.le(NFM, BB)], "( -. %s e. %s -> -. %s e. %s )" % (BB, BB, BB, NFM))], "-. %s e. %s" % (BB, NFM))
    IN2 = "if ( %s e. %s , %s , %s )" % (BB, NFM, NCr("w0", BB, AQ, Y), FCV(BB, Y))
    assert GQ == "if ( %s e. %s , %s , %s )" % (BB, NF, MCV(BB, Y), IN2)
    i1 = c.st("syl", [nNF, p.st("iffalse", [], "( -. %s e. %s -> %s = %s )" % (BB, NF, GQ, IN2))], "%s = %s" % (GQ, IN2))
    i2 = c.st("syl", [nNM, p.st("iffalse", [], "( -. %s e. %s -> %s = %s )" % (BB, NFM, IN2, FCV(BB, Y)))], "%s = %s" % (IN2, FCV(BB, Y)))
    ft = c.st("syl2anc", [nfmO, iO, p.st("ksbadd", [], "( ( %s e. _om /\\ %s e. _om ) -> %s = %s )" % (NFM, I, FTr(BB), I))], "%s = %s" % (FTr(BB), I))
    f1, F1 = eq_sub(p, c, ft, FTr(BB), I, FCV(BB, Y))
    ka = c.st("syl2anc", [aO, kO, p.st("ksbadd", [], "( ( A e. _om /\\ K1 e. _om ) -> ( KSb ` <. %s , A >. ) = K1 )" % I)], "( KSb ` <. %s , A >. ) = K1" % I)
    f2, F2 = eq_sub(p, c, ka, "( KSb ` <. %s , A >. )" % I, "K1", F1)
    G1 = "if ( %s e. X , %s , %s )" % (I, LY, Y)
    assert F2 == G1, (F2[:200], G1[:200])
    gq = c.st("eqtrd", [c.st("eqtrd", [i1, i2], "%s = %s" % (GQ, FCV(BB, Y))), c.st("eqtrd", [f1, f2], "%s = %s" % (FCV(BB, Y), G1))], "%s = %s" % (GQ, G1))
    yL = c.st("syl", [w0D, p.st("kfvlw", [], "( w0 e. %s -> %s e. LW )" % (D2, Y))], "%s e. LW" % Y)
    LHS = "if ( %s e. N , %s , %s )" % (TGK, Y, LY)
    # target original: the value is kept
    c3 = Ctx(p, (c.t, "%s e. N" % TGK))
    L3 = lambda lab, st: up(p, lab, st, [c.H, c3.H])
    tN = c3.get("%s e. N" % TGK)
    nX = c3.st("mtbird", [c3.st("notnotd", [tN], "-. -. %s e. N" % TGK), L3(xn, KFLDJQ_H[1][1])], "-. %s e. X" % I)
    g3 = c3.st("syl", [nX, p.st("iffalse", [], "( -. %s e. X -> %s = %s )" % (I, G1, Y))], "%s = %s" % (G1, Y))
    gy3 = c3.st("eqtrd", [L3(gq, "%s = %s" % (GQ, G1)), g3], "%s = %s" % (GQ, Y))
    gl3 = c3.st("eqeltrd", [gy3, L3(yL, "%s e. LW" % Y)], "%s e. LW" % GQ)
    r3 = c3.st("eqtrd", [c3.st("syl", [gl3, p.st("iftrue", [], "( %s e. LW -> %s = %s )" % (GQ, Q1, GQ))], "%s = %s" % (Q1, GQ)), gy3], "%s = %s" % (Q1, Y))
    l3 = c3.st("syl", [tN, p.st("iftrue", [], "( %s e. N -> %s = %s )" % (TGK, LHS, Y))], "%s = %s" % (LHS, Y))
    e3 = c3.st("eqtr4d", [l3, r3], "%s = %s" % (LHS, Q1))
    # target auxiliary: converted
    c4 = Ctx(p, (c.t, "-. %s e. N" % TGK))
    L4 = lambda lab, st: up(p, lab, st, [c.H, c4.H])
    nT = c4.get("-. %s e. N" % TGK)
    iX = c4.st("mpbird", [nT, L4(xn, KFLDJQ_H[1][1])], "%s e. X" % I)
    g4 = c4.st("syl", [iX, p.st("iftrue", [], "( %s e. X -> %s = %s )" % (I, G1, LY))], "%s = %s" % (G1, LY))
    gy4 = c4.st("eqtrd", [L4(gq, "%s = %s" % (GQ, G1)), g4], "%s = %s" % (GQ, LY))
    ly4 = c4.st("mpd", [nT, L4(ll, KFLDJQ_H[1][2])], "%s e. LW" % LY)
    gl4 = c4.st("eqeltrd", [gy4, ly4], "%s e. LW" % GQ)
    r4 = c4.st("eqtrd", [c4.st("syl", [gl4, p.st("iftrue", [], "( %s e. LW -> %s = %s )" % (GQ, Q1, GQ))], "%s = %s" % (Q1, GQ)), gy4], "%s = %s" % (Q1, LY))
    l4 = c4.st("syl", [nT, p.st("iffalse", [], "( -. %s e. N -> %s = %s )" % (TGK, LHS, LY))], "%s = %s" % (LHS, LY))
    e4 = c4.st("eqtr4d", [l4, r4], "%s = %s" % (LHS, Q1))
    e = p.st("pm2.61dan", [e3, e4], "( %s -> %s = %s )" % (c.H, LHS, Q1))
    c.st("eqtr4d", [e, c.st("eqtrd", [pos, q1], "( %s ` %s ) = %s" % (CN, KS1, Q1))], KFLDJQ_C)
    p.done()


if __name__ == "__main__":
    gen_kfldjqw()
    open("k106o.msrc", "w").write("\n".join(kh.L) + "\n")
