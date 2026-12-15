#!/usr/bin/env python3
"""v2 copy of Step 4d (k79, sixteenth part): kmoteqw, the converted motive of former
` I ` in the converted prefix valuation before minor premise ` J `
(entry ` J +o KSb <. NF , suc I >. ` of ` CVSr ( w0 , ( NF +o J ) ) ` ) is
the converted motive of ` I ` in the rule's converted valuation (entry
` F +o ( Mm +o KSb <. NF , suc I >. ) ` of ` CNV ( w0 ) ` ): both are the
conversion of the same entry of ` w0 ` at the binder ` I ` and the same
converted prefix ( ` kcvsentw ` , ` kcnvvalw ` ).  The motive in the minor
premise's induction hypothesis domains.  Writes k96t.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from karith import Arith
from k13b import eq_sub
from k13c import rsp_at
from k63a import D2
from k72a import NFM
from k41h import NF, Mm, Fs
from k96f import NLr, GRL, CVSr, CNV
from k96g import KCNVVAL_H, KCNVVAL_C
from k96r import KCVSENT_H, KCVSENT_C, PFk
del kh.L[:]

KTW = k92b.KTW

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
KI_ = "( KSb ` <. %s , suc I >. )" % NF
NJ = "( %s +o J )" % NF
OJ_ = "( J +o %s )" % KI_
OR = "( %s +o ( %s +o %s ) )" % (fJ, Mm, KI_)
CN = CNV("w0")
KMOTEQ_H = (KCNVVAL_H, ("I e. %s" % NF, "J e. %s" % Mm))
KMOTEQ_C = "( %s ` %s ) = ( %s ` %s )" % (CVSr("w0", NJ), OJ_, CN, OR)


def gen_kmoteqw():
    p = P("kmoteqw", "The converted motive of a former before a minor premise is the converted motive in the rule's converted valuation.")
    c = Ctx(p, KMOTEQ_H)
    g = c.get
    w0D, nfO, mmO, fO, iN, jM = g("w0 e. %s" % D2), g(om(NF)), g(om(Mm)), g(om(fJ)), g("I e. %s" % NF), g("J e. %s" % Mm)
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO})
    nlO = A.mem(NLr)
    jO = c.st("syl2anc", [jM, mmO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    kr = c.st("syl2anc", [nfO, iN, p.st("ksbreg", [], "( ( %s e. _om /\\ I e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = I ) )" % (NF, NF, KI_, NF, NF, KI_))],
              "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = I )" % (KI_, NF, NF, KI_))
    kN = c.st("simpld", [kr], "%s e. %s" % (KI_, NF))
    kO = c.st("syl2anc", [kN, nfO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KI_, NF, NF, KI_))], om(KI_))
    iO = c.st("syl2anc", [iN, nfO, p.st("elnn", [], "( ( I e. %s /\\ %s e. _om ) -> I e. _om )" % (NF, NF))], "I e. _om")
    inv = c.st("syl2anc", [nfO, iN, p.st("ksbinvg", [], "( ( %s e. _om /\\ I e. %s ) -> ( suc I +o %s ) = %s )" % (NF, NF, KI_, NF))], "( suc I +o %s ) = %s" % (KI_, NF))
    A2 = Arith(p, c, {"I": iO, KI_: kO, "J": jO, Mm: mmO, fJ: fO})
    # the left side: kcvsent at ( NF +o J ) and ( J +o k )
    njN = c.st("mpbid", [jM, c.st("syl3anc", [jO, mmO, nfO, p.st("nnaord", [], "( ( J e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( J e. %s <-> %s e. %s ) )" % (Mm, NF, Mm, NJ, NFM))],
                                  "( J e. %s <-> %s e. %s )" % (Mm, NJ, NFM))], "%s e. %s" % (NJ, NFM))
    nfmS = c.st("syl2anc", [A.mem(NFM), fO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (NFM, fJ, NFM, NLr))], "%s C_ %s" % (NFM, NLr))
    njL = c.st("sseldd", [nfmS, njN], "%s e. %s" % (NJ, NLr))
    njS = c.st("syl", [njL, p.st("elelsuc", [], "( %s e. %s -> %s e. suc %s )" % (NJ, NLr, NJ, NLr))], "%s e. suc %s" % (NJ, NLr))
    ojJ = c.st("mpbid", [kN, c.st("syl3anc", [kO, nfO, jO, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ J e. _om ) -> ( %s e. %s <-> %s e. ( J +o %s ) ) )" % (KI_, NF, KI_, NF, OJ_, NF))],
                                  "( %s e. %s <-> %s e. ( J +o %s ) )" % (KI_, NF, OJ_, NF))], "%s e. ( J +o %s )" % (OJ_, NF))
    ojN = c.st("eleqtrd", [ojJ, c.st("syl2anc", [jO, nfO, p.st("nnacom", [], "( ( J e. _om /\\ %s e. _om ) -> ( J +o %s ) = %s )" % (NF, NF, NJ))], "( J +o %s ) = %s" % (NF, NJ))], "%s e. %s" % (OJ_, NJ))
    ms = {"K1": NJ, "O": OJ_}
    cs = kasm.apply(p, c, "kcvsentw", tinst(KCVSENT_H, ms), tinst(KCVSENT_C, ms), {"%s e. suc %s" % (NJ, NLr): njS, "%s e. %s" % (OJ_, NJ): ojN})
    B1 = "( KSb ` <. %s , suc %s >. )" % (NJ, OJ_)
    Y1 = "( %s ` %s )" % (PFk(NJ), OJ_)
    assert tinst(KCVSENT_C, ms) == "( %s ` %s ) = %s" % (CVSr("w0", NJ), OJ_, GRL("w0", B1, CVSr("w0", B1), Y1))
    SO = "( suc %s +o I )" % OJ_
    n1 = c.st("oveq1d", [c.st("eqcomd", [inv], "%s = ( suc I +o %s )" % (NF, KI_))], "%s = ( ( suc I +o %s ) +o J )" % (NJ, KI_))
    n2 = c.st("eqtrd", [n1, A2.eq("( ( suc I +o %s ) +o J )" % KI_, SO)], "%s = %s" % (NJ, SO))
    b1a, B1a = eq_sub(p, c, n2, NJ, SO, B1)
    b1b = c.st("syl2anc", [A2.mem("suc %s" % OJ_), iO, p.st("ksbadd", [], "( ( suc %s e. _om /\\ I e. _om ) -> %s = I )" % (OJ_, B1a))], "%s = I" % B1a)
    b1e = c.st("eqtrd", [b1a, b1b], "%s = I" % B1)
    # the entry read off w0
    XS = "( KSb ` <. %s , %s >. )" % (NLr, NJ)
    xk = c.st("syl2anc", [nlO, njL, p.st("ksbkg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (NLr, NJ, NLr, XS, NJ, XS, NLr))], "( %s e. _om /\\ ( %s +o %s ) = %s )" % (XS, NJ, XS, NLr))
    xO, xe = c.st("simpld", [xk], om(XS)), c.st("simprd", [xk], "( %s +o %s ) = %s" % (NJ, XS, NLr))
    A3 = Arith(p, c, {NF: nfO, "J": jO, XS: xO, Mm: mmO, fJ: fO, KI_: kO})
    c1 = c.st("eqtrd", [A3.eq("( %s +o ( J +o %s ) )" % (NF, XS), "( %s +o %s )" % (NJ, XS)), xe], "( %s +o ( J +o %s ) ) = %s" % (NF, XS, NLr))
    c2 = c.st("eqtr4d", [c1, A3.eq("( %s +o ( %s +o %s ) )" % (NF, Mm, fJ), NLr)], "( %s +o ( J +o %s ) ) = ( %s +o ( %s +o %s ) )" % (NF, XS, NF, Mm, fJ))
    can = c.st("mpbid", [c2, c.st("syl3anc", [nfO, A3.mem("( J +o %s )" % XS), A3.mem("( %s +o %s )" % (Mm, fJ)),
                                              p.st("nnacan", [], "( ( %s e. _om /\\ ( J +o %s ) e. _om /\\ ( %s +o %s ) e. _om ) -> ( ( %s +o ( J +o %s ) ) = ( %s +o ( %s +o %s ) ) <-> ( J +o %s ) = ( %s +o %s ) ) )" % (
                                                  NF, XS, Mm, fJ, NF, XS, NF, Mm, fJ, XS, Mm, fJ))], "( ( %s +o ( J +o %s ) ) = ( %s +o ( %s +o %s ) ) <-> ( J +o %s ) = ( %s +o %s ) )" % (NF, XS, NF, Mm, fJ, XS, Mm, fJ))],
                 "( J +o %s ) = ( %s +o %s )" % (XS, Mm, fJ))
    d1 = c.st("eqtrd", [A3.eq("( %s +o %s )" % (XS, OJ_), "( ( J +o %s ) +o %s )" % (XS, KI_)), c.st("oveq1d", [can], "( ( J +o %s ) +o %s ) = ( ( %s +o %s ) +o %s )" % (XS, KI_, Mm, fJ, KI_))],
              "( %s +o %s ) = ( ( %s +o %s ) +o %s )" % (XS, OJ_, Mm, fJ, KI_))
    d2 = c.st("eqtrd", [d1, A3.eq("( ( %s +o %s ) +o %s )" % (Mm, fJ, KI_), OR)], "( %s +o %s ) = %s" % (XS, OJ_, OR))
    Y1v = "( w0 ` ( %s +o %s ) )" % (XS, OJ_)
    y1 = c.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (PFk(NJ), PFk(NJ))), p.st("!cong", [], "( v = %s -> ( w0 ` ( %s +o v ) ) = %s )" % (OJ_, XS, Y1v)), A3.mem(OJ_),
                          c.st("a1i", [p.st("fvex", [], "%s e. _V" % Y1v)], "%s e. _V" % Y1v)], "%s = %s" % (Y1, Y1v))
    YO = "( w0 ` %s )" % OR
    ye = c.st("eqtrd", [y1, c.st("fveq2d", [d2], "%s = %s" % (Y1v, YO))], "%s = %s" % (Y1, YO))
    l1, L1 = eq_sub(p, c, b1e, B1, "I", GRL("w0", B1, CVSr("w0", B1), Y1))
    l2, L2 = eq_sub(p, c, ye, Y1, YO, L1)
    assert L2 == GRL("w0", "I", CVSr("w0", "I"), YO)
    lhs = c.st("3eqtrd", [cs, l1, l2], "( %s ` %s ) = %s" % (CVSr("w0", NJ), OJ_, L2))
    # the right side: kcnvval at F +o ( Mm +o k )
    cnv = kasm.apply(p, c, "kcnvvalw", KCNVVAL_H, KCNVVAL_C, {})
    KSr = lambda o: "( KSb ` <. %s , suc %s >. )" % (NLr, o)
    POSr = lambda o: "( %s ` %s ) = %s" % (CN, o, GRL("w0", KSr(o), CVSr("w0", KSr(o)), "( w0 ` %s )" % o))
    POR = "A. o e. %s %s" % (NLr, POSr("o"))
    por = c.st("simp1d", [cnv], POR)
    SR = "( suc %s +o I )" % OR
    r1 = c.st("eqtrd", [A3.eq(NLr, "( ( %s +o %s ) +o %s )" % (NF, Mm, fJ)), c.st("oveq1d", [c.st("oveq1d", [c.st("eqcomd", [inv], "%s = ( suc I +o %s )" % (NF, KI_))],
                                                                                                         "( %s +o %s ) = ( ( suc I +o %s ) +o %s )" % (NF, Mm, KI_, Mm))],
                                                                                          "( ( %s +o %s ) +o %s ) = ( ( ( suc I +o %s ) +o %s ) +o %s )" % (NF, Mm, fJ, KI_, Mm, fJ))],
              "%s = ( ( ( suc I +o %s ) +o %s ) +o %s )" % (NLr, KI_, Mm, fJ))
    r2 = c.st("eqtrd", [r1, A2.eq("( ( ( suc I +o %s ) +o %s ) +o %s )" % (KI_, Mm, fJ), SR)], "%s = %s" % (NLr, SR))
    orN = c.st("eleqtrrd", [A2.lt(OR, SR), r2], "%s e. %s" % (OR, NLr))
    pr = rsp_at(p, c, "o", OR, NLr, POSr, por, orN)
    s1, S1 = eq_sub(p, c, r2, NLr, SR, KSr(OR))
    s2 = c.st("syl2anc", [A2.mem("suc %s" % OR), iO, p.st("ksbadd", [], "( ( suc %s e. _om /\\ I e. _om ) -> %s = I )" % (OR, S1))], "%s = I" % S1)
    m1, M1 = eq_sub(p, c, c.st("eqtrd", [s1, s2], "%s = I" % KSr(OR)), KSr(OR), "I", GRL("w0", KSr(OR), CVSr("w0", KSr(OR)), YO))
    assert M1 == L2
    rhs = c.st("eqtrd", [pr, m1], "( %s ` %s ) = %s" % (CN, OR, M1))
    c.st("eqtr4d", [lhs, rhs], KMOTEQ_C)
    p.done()


if __name__ == "__main__":
    gen_kmoteqw()
    open("k96t.msrc", "w").write("\n".join(kh.L) + "\n")
