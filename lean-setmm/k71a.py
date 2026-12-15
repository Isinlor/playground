#!/usr/bin/env python3
"""Step 4d (k71, first part): kcuconv, transporting an element of a product
along a conversion of valuations.  If ` G ` lies in the product over the
first ` N ` binders of ` F ` (at ` Q ` , constant values ` U ` ) and a map
` C ` sends every valuation reached through the first ` N ` binders of ` E `
(at ` R ` , constant values ` T ` ) to one reached through ` F ` 's, where the
codomains take the same value, then the iterated lambda over ` E ` 's binders
of ` G ` applied to the converted valuation lies in ` E ` 's product
(` kcutyp ` with ` krcapp ` , ` krcself ` ).  The restored recursors, their
motives and minor premises are such transports of Step 4c's.  Writes
k71a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, KPS, up
from k13c import rsp_at, ral_intro
from k15d import fd_of
from k24a import KXT
from k16a import BD
from k69b import xtsh_l
del kh.L[:]

FD = "( LW ^m %s )" % D2
KIs = lambda e, r, t: "( ( KI ` %s ) ` <. S , <. %s , %s >. >. )" % (e, r, t)
VB = "v0"
CV = lambda v: "( C ` %s )" % v
AW = lambda v: "( KAw ` <. G , <. N , %s >. >. )" % CV(v)
BODYv = lambda v: "if ( %s e. LW , %s , (/) )" % (AW(v), AW(v))
BODY = "( %s e. %s |-> %s )" % (VB, D2, BODYv(VB))
CHb = lambda v: "( %s e. %s /\\ %s = %s )" % (CV(v), KXT("F", "N", "S", "Q", "U"), KIs(BD("F", "N"), CV(v), "U"), KIs(BD("E", "N"), v, "T"))
CB = "w0"
CH = "A. %s e. %s %s" % (CB, KXT("E", "N", "S", "R", "T"), CHb(CB))
KCUCONV_H = ((("N e. _om", "S e. %s" % D1), ("T e. %s" % D3, "U e. %s" % D3)), (("E e. KEx", KPS("E", "N")), ("F e. KEx", KPS("F", "N"))),
           (("R e. %s" % D2, "Q e. %s" % D2), ("G e. %s" % KIs("F", "Q", "U"), CH)))
KCU = "( ( KCu ` E ) ` <. N , <. %s , <. S , <. R , T >. >. >. >. )" % BODY
KCUCONV_C = "%s e. %s" % (KCU, KIs("E", "R", "T"))


def gen_kcuconv():
    p = P("kcuconv", "Transport along a conversion of valuations: an element of one product applied to the converted valuations of another telescope, whose codomain takes the same values, gives an element of that telescope's product.")
    c = Ctx(p, KCUCONV_H)
    g = c.get
    nO, sS, sT, sU = g("N e. _om"), g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3)
    eK, kpe, fK, kpf = g("E e. KEx"), g(KPS("E", "N")), g("F e. KEx"), g(KPS("F", "N"))
    rD, qD, gF, ch = g("R e. %s" % D2), g("Q e. %s" % D2), g("G e. %s" % KIs("F", "Q", "U")), g(CH)
    # the body is a function from valuations to LW
    cx = Ctx(p, (c.t, "%s e. %s" % (VB, D2)))
    cy = Ctx(p, (cx.t, "%s e. LW" % AW(VB)))
    ifl = p.st("ifclda", [cy.get("%s e. LW" % AW(VB)), p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ -. %s e. LW ) -> (/) e. LW )" % (cx.H, AW(VB)))],
               "( %s -> %s e. LW )" % (cx.H, BODYv(VB)))
    bD = fd_of(p, c, BODY, VB, BODYv(VB), ifl)
    # the body at a reached valuation
    BF = BD("F", "N")
    RCF = "( ( KRc ` F ) ` <. N , %s >. )" % BF
    rcf = c.st("syl3anc", [fK, nO, kpf, p.st("krcself", [], "( ( F e. KEx /\\ N e. _om /\\ %s ) -> %s = F )" % (KPS("F", "N"), RCF))], "%s = F" % RCF)
    kie = c.st("syl", [rcf, p.st("!cong", [], "( %s = F -> %s = %s )" % (RCF, KIs(RCF, "Q", "U"), KIs("F", "Q", "U")))], "%s = %s" % (KIs(RCF, "Q", "U"), KIs("F", "Q", "U")))
    fF = c.st("eleqtrrd", [gF, kie], "G e. %s" % KIs(RCF, "Q", "U"))
    bfK = c.st("syl3anc", [fK, nO, kpf, p.st("kbdex", [], "( ( F e. KEx /\\ N e. _om /\\ %s ) -> %s e. KEx )" % (KPS("F", "N"), BF))], "%s e. KEx" % BF)
    bfL = c.st("sseldd", [c.st("a1i", [p.st("kexss", [], "KEx C_ LW")], "KEx C_ LW"), bfK], "%s e. LW" % BF)
    RCA = lambda e, r: "( %s -> A. q e. %s A. z e. %s ( KAw ` <. z , <. N , q >. >. ) e. %s )" % (
        KPS(e, "N"), KXT(e, "N", "S", r, "U"), KIs("( ( KRc ` %s ) ` <. N , %s >. )" % (e, BF), r, "U"), KIs(BF, "q", "U"))
    ka = c.st("sylc", [nO, c.st("jca", [c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), bfL], "( ( S e. %s /\\ U e. %s ) /\\ %s e. LW )" % (D1, D3, BF)),
                       p.st("krcapp", [], "( N e. _om -> ( ( ( S e. %s /\\ U e. %s ) /\\ %s e. LW ) -> A. e e. KEx A. r e. %s %s ) )" % (D1, D3, BF, D2, RCA("e", "r")))],
               "A. e e. KEx A. r e. %s %s" % (D2, RCA("e", "r")))
    kr = c.st("sylc", [c.st("jca", [fK, qD], "( F e. KEx /\\ Q e. %s )" % D2), ka,
                       p.st("rspc2v", [p.st("!cong", [], "( e = F -> ( %s <-> %s ) )" % (RCA("e", "r"), RCA("F", "r"))), p.st("!cong", [], "( r = Q -> ( %s <-> %s ) )" % (RCA("F", "r"), RCA("F", "Q")))],
                            "( ( F e. KEx /\\ Q e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (D2, D2, RCA("e", "r"), RCA("F", "Q")))], RCA("F", "Q"))
    AQ = "A. q e. %s A. z e. %s ( KAw ` <. z , <. N , q >. >. ) e. %s" % (KXT("F", "N", "S", "Q", "U"), KIs("( ( KRc ` F ) ` <. N , %s >. )" % BF, "Q", "U"), KIs(BF, "q", "U"))
    aq = c.st("mpd", [kpf, kr], AQ)
    qv = "q0"
    assert qv not in set(c.H.split())
    KB = lambda q: "( %s ` %s ) e. %s" % (BODY, q, KIs(BD("E", "N"), q, "T"))

    def pq(cq):
        L = lambda lab, st: up(p, lab, st, [c.H, cq.H])
        qX = cq.get("%s e. %s" % (qv, KXT("E", "N", "S", "R", "T")))
        chq = rsp_at(p, cq, CB, qv, KXT("E", "N", "S", "R", "T"), CHb, L(ch, CH), qX)
        cX = cq.st("simpld", [chq], "%s e. %s" % (CV(qv), KXT("F", "N", "S", "Q", "U")))
        ceq = cq.st("simprd", [chq], "%s = %s" % (KIs(BF, CV(qv), "U"), KIs(BD("E", "N"), qv, "T")))
        AZ = lambda q: "A. z e. %s ( KAw ` <. z , <. N , %s >. >. ) e. %s" % (KIs("( ( KRc ` F ) ` <. N , %s >. )" % BF, "Q", "U"), q, KIs(BF, q, "U"))
        az = rsp_at(p, cq, "q", CV(qv), KXT("F", "N", "S", "Q", "U"), AZ, L(aq, AQ), cX)
        AZG = lambda z: "( KAw ` <. %s , <. N , %s >. >. ) e. %s" % (z, CV(qv), KIs(BF, CV(qv), "U"))
        ag = rsp_at(p, cq, "z", "G", KIs("( ( KRc ` F ) ` <. N , %s >. )" % BF, "Q", "U"), AZG, az, L(fF, "G e. %s" % KIs("( ( KRc ` F ) ` <. N , %s >. )" % BF, "Q", "U")))
        aE = cq.st("eleqtrd", [ag, ceq], "%s e. %s" % (AW(qv), KIs(BD("E", "N"), qv, "T")))
        # in LW
        cD = cq.st("simpld", [xtsh_l(p, cq, "F", L(fK, "F e. KEx"), "Q", L(qD, "Q e. %s" % D2), "N", L(nO, "N e. _om"), L(kpf, KPS("F", "N")), "S", L(sS, "S e. %s" % D1), "U", L(sU, "U e. %s" % D3), CV(qv), cX)],
                       "%s e. %s" % (CV(qv), D2))
        kl = cq.st("syl2anc", [L(bfK, "%s e. KEx" % BF), cq.st("3jca", [L(sS, "S e. %s" % D1), cD, L(sU, "U e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, CV(qv), D2, D3)),
                               p.st("kilw", [], "( ( %s e. KEx /\\ ( S e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s e. LW )" % (BF, D1, CV(qv), D2, D3, KIs(BF, CV(qv), "U")))], "%s e. LW" % KIs(BF, CV(qv), "U"))
        aL = cq.st("syl2anc", [kl, ag, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (KIs(BF, CV(qv), "U"), AW(qv), KIs(BF, CV(qv), "U"), AW(qv)))], "%s e. LW" % AW(qv))
        qD2 = cq.st("simpld", [xtsh_l(p, cq, "E", L(eK, "E e. KEx"), "R", L(rD, "R e. %s" % D2), "N", L(nO, "N e. _om"), L(kpe, KPS("E", "N")), "S", L(sS, "S e. %s" % D1), "T", L(sT, "T e. %s" % D3), qv, qX)],
                    "%s e. %s" % (qv, D2))
        fv = cq.st("syl2anc", [qD2, cq.st("a1i", [p.st("ifex", [p.st("fvex", [], "%s e. _V" % AW(qv)), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % BODYv(qv))], "%s e. _V" % BODYv(qv)),
                               p.st("fvmptg", [p.st("!cong", [], "( %s = %s -> %s = %s )" % (VB, qv, BODYv(VB), BODYv(qv))), p.st("eqid", [], "%s = %s" % (BODY, BODY))],
                                    "( ( %s e. %s /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (qv, D2, BODYv(qv), BODY, qv, BODYv(qv)))], "( %s ` %s ) = %s" % (BODY, qv, BODYv(qv)))
        f2 = cq.st("eqtrd", [fv, cq.st("iftrued", [aL], "%s = %s" % (BODYv(qv), AW(qv)))], "( %s ` %s ) = %s" % (BODY, qv, AW(qv)))
        return cq.st("eqeltrd", [f2, aE], KB(qv))
    allq = ral_intro(p, c, "q", qv, KXT("E", "N", "S", "R", "T"), KB, pq)
    KCB = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> ( ( KCu ` %s ) ` <. N , <. %s , <. S , <. %s , T >. >. >. >. ) e. %s )" % (
        KPS(e, "N"), KXT(e, "N", "S", r, "T"), BODY, KIs(BD(e, "N"), "q", "T"), e, BODY, r, KIs(e, r, "T"))
    k = p.st("kcutyp", [], "( N e. _om -> ( ( ( S e. %s /\\ T e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (D1, D3, BODY, FD, D2, KCB("e", "r")))
    allr = c.st("sylc", [nO, c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), bD], "( ( S e. %s /\\ T e. %s ) /\\ %s e. %s )" % (D1, D3, BODY, FD)), k],
                "A. e e. KEx A. r e. %s %s" % (D2, KCB("e", "r")))
    r2 = c.st("sylc", [c.st("jca", [eK, rD], "( E e. KEx /\\ R e. %s )" % D2), allr,
                       p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (KCB("e", "r"), KCB("E", "r"))), p.st("!cong", [], "( r = R -> ( %s <-> %s ) )" % (KCB("E", "r"), KCB("E", "R")))],
                            "( ( E e. KEx /\\ R e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (D2, D2, KCB("e", "r"), KCB("E", "R")))], KCB("E", "R"))
    c.st("mpd", [c.st("jca", [kpe, allq], "( %s /\\ A. q e. %s %s )" % (KPS("E", "N"), KXT("E", "N", "S", "R", "T"), KB("q"))), r2], KCUCONV_C)
    p.done()


if __name__ == "__main__":
    gen_kcuconv()
    open("k71a.msrc", "w").write("\n".join(kh.L) + "\n")
