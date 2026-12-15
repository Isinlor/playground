#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), eleventh part:
` kiotst ` : the right side of rule ` J ` tests a field for an induction
hypothesis as the minor premise does (both test the field's domain lifted
over the motive and some minor premises, ` knmdl ` ); ` kdlfj ` : the
domain of field ` K ` among the rule's binders, and the binder count, the
binders and the body of the right side's induction hypothesis of field
` K ` ( ` kbdinsl ` , ` kdmlk ` , ` kbkg ` ).  Writes k30k.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, KPS, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM, LIFT, INSL
from k16b import Pp, Mm, Cs, Fs, USp, KLO
from k16d import kps_le_n, elnn_l
from k17a import NJc
import k17a
from k27h import NOREC, NS
from k24a import KSB
import k30i
from k30i import NMQ, TR
from k30j import NPIn, BKG as BKGt, BDG as BDGt
from kasm import tsub

fJ = Fs("J")
CJ = Cs("J")
IB = BD(INSL(CJ, USp), Pp)
LFJ = k17a.LFJ
assert LFJ == LIFT(IB, "suc %s" % Mm, "(/)")
KIOTST_H = (("%s e. KEx" % CJ, "%s e. _om" % Pp, "%s e. _om" % fJ), (KPS(CJ, NJc), "%s e. _om" % Mm, "J e. _om"))
KIOTST_C = NMQ(fJ)


def ib_facts(p, c, cK, sP, sF, kpC):
    """( H -> IB e. KEx ) , ( H -> KPS ( IB , fJ ) ) , ( H -> IB = INSL ( BD ( CJ , Pp ) , USp ) )"""
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    nj = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, fJ, NJc))], "%s e. _om" % NJc)
    IC = INSL(CJ, USp)
    KI1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (IC, KPS(IC, NJc), NJc, DM(IC, "k"), INSL(DM(CJ, "k"), USp), BD(IC, NJc), INSL(BD(CJ, NJc), USp))
    ki1 = c.st("syl2anc", [c.st("3jca", [cK, nj, kpC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, NJc, KPS(CJ, NJc))), us,
                           p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (CJ, NJc, KPS(CJ, NJc), USp, KLO, KI1))], KI1)
    icK, kpIC = c.st("simp1d", [ki1], "%s e. KEx" % IC), c.st("simp2d", [ki1], KPS(IC, NJc))
    kpIB = c.st("syl2anc", [c.st("jca", [icK, kpIC], "( %s e. KEx /\\ %s )" % (IC, KPS(IC, NJc))), c.st("jca", [sP, sF], "( %s e. _om /\\ %s e. _om )" % (Pp, fJ)),
                            p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (IC, KPS(IC, NJc), Pp, fJ, KPS(IB, fJ)))], KPS(IB, fJ))
    ss = c.st("syl2anc", [sP, sF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, NJc))], "%s C_ %s" % (Pp, NJc))
    kpP = kps_le_n(p, c, IC, Pp, NJc, None, None, ss, kpIC)
    ibK = c.st("syl3anc", [icK, sP, kpP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (IC, Pp, KPS(IC, Pp), IB))], "%s e. KEx" % IB)
    kpcP = kps_le_n(p, c, CJ, Pp, NJc, None, None, ss, kpC)
    BCP = BD(CJ, Pp)
    bcp = c.st("syl2anc", [c.st("3jca", [cK, sP, kpcP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, Pp, KPS(CJ, Pp))), us,
                           p.st("kbdinsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s = %s )" % (CJ, Pp, KPS(CJ, Pp), USp, KLO, IB, INSL(BCP, USp)))],
               "%s = %s" % (IB, INSL(BCP, USp)))
    bK = c.st("syl3anc", [cK, sP, kpcP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CJ, Pp, KPS(CJ, Pp), BCP))], "%s e. KEx" % BCP)
    kpb = c.st("syl2anc", [c.st("jca", [cK, kpC], "( %s e. KEx /\\ %s )" % (CJ, KPS(CJ, NJc))), c.st("jca", [sP, sF], "( %s e. _om /\\ %s e. _om )" % (Pp, fJ)),
                           p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (CJ, KPS(CJ, NJc), Pp, fJ, KPS(BCP, fJ)))], KPS(BCP, fJ))
    return dict(us=us, ibK=ibK, kpIB=kpIB, bcp=bcp, bK=bK, kpb=kpb)


def gen_kiotst():
    p = P("kiotst", "The right side of rule ` J ` and the minor premise of constructor ` J ` test the same fields for an induction hypothesis.")
    c = Ctx(p, KIOTST_H)
    g = c.get
    cK, sP, sF, kpC, sM, sJ = g("%s e. KEx" % CJ), g("%s e. _om" % Pp), g("%s e. _om" % fJ), g(KPS(CJ, NJc)), g("%s e. _om" % Mm), g("J e. _om")
    f = ib_facts(p, c, cK, sP, sF, kpC)
    ibK, kpIB = f["ibK"], f["kpIB"]
    nsP = c.st("a1i", [p.st("mpbir", [p.st("difss", [], "%s C_ _om" % NS), p.st("elpw2", [p.st("omex", [], "_om e. _V")], "( %s e. ~P _om <-> %s C_ _om )" % (NS, NS))], "%s e. ~P _om" % NS)], "%s e. ~P _om" % NS)
    sMs = c.st("syl", [sM, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Mm, Mm))], "suc %s e. _om" % Mm)
    sJs = c.st("syl", [sJ, p.st("peano2", [], "( J e. _om -> suc J e. _om )")], "suc J e. _om")

    def nmd(Cv, Cl):
        LC = LIFT(IB, Cv, "(/)")
        B = lambda k: "( ( KNm ` %s ) ` %s ) = ( ( KNm ` %s ) ` %s )" % (DM(LC, k), NS, DM(IB, k), NS)
        lab = c.st("syl2anc", [c.st("3jca", [ibK, sF, kpIB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (IB, fJ, KPS(IB, fJ))), c.st("jca", [Cl, nsP], "( %s e. _om /\\ %s e. ~P _om )" % (Cv, NS)),
                               p.st("knmdl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. _om /\\ %s e. ~P _om ) ) -> A. k e. %s %s )" % (IB, fJ, KPS(IB, fJ), Cv, NS, fJ, B("k")))],
                    "A. k e. %s %s" % (fJ, B("k")))
        return lab, B
    nR, BR_ = nmd("suc %s" % Mm, sMs)
    nL, BL_ = nmd("suc J", sJs)

    def pt(c2):
        ch = [c.H, c2.H]
        tF = c2.get("t e. %s" % fJ)
        a = rsp_at(p, c2, "k", "t", fJ, BR_, up(p, nR, "A. k e. %s %s" % (fJ, BR_("k")), ch), tF)
        b = rsp_at(p, c2, "k", "t", fJ, BL_, up(p, nL, "A. k e. %s %s" % (fJ, BL_("k")), ch), tF)
        LR = "( ( KNm ` %s ) ` %s )" % (DM(LIFT(IB, "suc %s" % Mm, "(/)"), "t"), NS)
        LL_ = "( ( KNm ` %s ) ` %s )" % (DM(LIFT(IB, "suc J", "(/)"), "t"), NS)
        e = c2.st("eqtr4d", [a, b], "%s = %s" % (LR, LL_))
        r = c2.st("eqeq1d", [e], "( %s = 1o <-> %s = 1o )" % (LR, LL_))
        assert "%s = 1o" % LR == TR("t") and "%s = 1o" % LL_ == NOREC("J", "t"), (TR("t")[:80], NOREC("J", "t")[:80])
        return r
    ral_intro(p, c, "t", "t", fJ, lambda t: "( %s <-> %s )" % (TR(t), NOREC("J", t)), pt)
    p.done()


if __name__ == "__main__":
    gen_kiotst()
    open("k30k.msrc", "w").write("\n".join(kh.L) + "\n")
