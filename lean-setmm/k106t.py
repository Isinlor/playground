#!/usr/bin/env python3
"""v3 copy of k96r (base ` Z ` , a hypothesis): kcvsentwp, the entries of a rule's
converted prefix valuations: entry ` O ` of ` CVSr ( w0 , K ) ` (the
conversion of the first ` K ` binders of the rule valuation ` w0 ` , rebased
onto ` B0 ` ) is the conversion of the corresponding entry of ` w0 ` at its
binder ` KSb <. K , suc O >. ` and the converted prefix there (k77d's
converter facts: ` kcvseq ` at ` K ` , then the rebasing, the conversion and
the converter's values).  Writes k106t.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx
from k13b import up
from k63a import D2
from k105e import B0
from k106g import NLr, FRq, GRL, GRq, CVSr, Gr, CVr
from k106h import Kit, KCNVVAL_H, nl_nl
del kh.L[:]

KTW = k92b.KTW

om = lambda x: "%s e. _om" % x
PFk = lambda k: "( v e. _om |-> ( w0 ` ( ( KSb ` <. %s , %s >. ) +o v ) ) )" % (NLr, k)
KB = "( KSb ` <. K1 , suc O >. )"
KCVSENT_H = (KCNVVAL_H, ("K1 e. suc %s" % NLr, "O e. K1"))
KCVSENT_C = "( %s ` O ) = %s" % (CVSr("w0", "K1"), GRL("w0", KB, CVSr("w0", KB), "( %s ` O )" % PFk("K1")))


def gen_kcvsentw():
    p = P("kcvsentwp", "The entries of a rule's converted prefix valuation: each is the conversion of the rule valuation's entry at its binder and the converted prefix there.")
    c = Ctx(p, KCVSENT_H)
    g = c.get
    nl = nl_nl(p, c)
    kit = Kit(p, c, "w0", g("w0 e. %s" % D2), NLr, nl, FRq("w0"), lambda b, a, y: GRL("w0", b, a, y), lambda b, a, y: GRq("w0", b, a, y), lambda k: CVSr("w0", k), Gr("w0"),
              lambda K, z: CVr("w0", K, z), g("%s e. %s" % (B0, D2)))
    assert kit.PFk("K1") == PFk("K1")
    kS, oK = g("K1 e. suc %s" % NLr), g("O e. K1")
    kO = c.st("syl2anc", [kS, c.st("syl", [nl, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (NLr, NLr))], "suc %s e. _om" % NLr),
                          p.st("elnn", [], "( ( K1 e. suc %s /\\ suc %s e. _om ) -> K1 e. _om )" % (NLr, NLr))], "K1 e. _om")
    oO = kit.elnn(c, "O", oK, "K1", kO)
    ks = kit.ksat(c, [c.H], "K1", kS)
    WR = kit.WR("K1")
    e1 = c.st("fveq1d", [c.st("eqcomd", [c.st("simp1d", [ks], "%s = %s" % (WR, CVSr("w0", "K1")))], "%s = %s" % (CVSr("w0", "K1"), WR))], "( %s ` O ) = ( %s ` O )" % (CVSr("w0", "K1"), WR))
    CVK = CVr("w0", "K1", PFk("K1"))
    e2 = kit.rbat(c, CVK, "K1", B0, "O", oK, oO)
    e3 = kit.cvat(c, "K1", kO, PFk("K1"), "O", oK)
    kr = c.st("syl2anc", [kO, oK, p.st("ksbreg", [], "( ( K1 e. _om /\\ O e. K1 ) -> ( %s e. K1 /\\ ( KSb ` <. K1 , suc %s >. ) = O ) )" % (KB, KB))], "( %s e. K1 /\\ ( KSb ` <. K1 , suc %s >. ) = O )" % (KB, KB))
    bK = c.st("simpld", [kr], "%s e. K1" % KB)
    bO = kit.elnn(c, KB, bK, "K1", kO)
    kss = c.st("mpbird", [kS, c.st("syl2anc", [c.st("syl", [kO, p.st("nnon", [], "( K1 e. _om -> K1 e. On )")], "K1 e. On"),
                                                 c.st("syl", [nl, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (NLr, NLr))], "%s e. On" % NLr),
                                                 p.st("onsssuc", [], "( ( K1 e. On /\\ %s e. On ) -> ( K1 C_ %s <-> K1 e. suc %s ) )" % (NLr, NLr, NLr))], "( K1 C_ %s <-> K1 e. suc %s )" % (NLr, NLr))], "K1 C_ %s" % NLr)
    bN = c.st("sseldd", [kss, bK], "%s e. %s" % (KB, NLr))
    Y = "( %s ` O )" % PFk("K1")
    KS = "( KSb ` <. %s , K1 >. )" % NLr
    WY = "( w0 ` ( %s +o O ) )" % KS
    yv = c.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (PFk("K1"), PFk("K1"))), p.st("!cong", [], "( v = O -> ( w0 ` ( %s +o v ) ) = %s )" % (KS, WY)), oO,
                          c.st("a1i", [p.st("fvex", [], "%s e. _V" % WY)], "%s e. _V" % WY)], "%s = %s" % (Y, WY))
    wl = c.st("syl", [g("w0 e. %s" % D2), p.st("kfvlw", [], "( w0 e. %s -> %s e. LW )" % (D2, WY))], "%s e. LW" % WY)
    yL = c.st("eqeltrd", [yv, wl], "%s e. LW" % Y)
    e4 = kit.gw_at(c, KB, bO, Y, yL)
    bS = c.st("syl", [bN, p.st("elelsuc", [], "( %s e. %s -> %s e. suc %s )" % (KB, NLr, KB, NLr))], "%s e. suc %s" % (KB, NLr))
    aD = c.st("simp3d", [kit.ksat(c, [c.H], KB, bS)], "%s e. %s" % (CVSr("w0", KB), D2))
    e5 = kit.ff_at(c, [c.H], KB, bN, CVSr("w0", KB), aD, Y, yL)
    T1 = "( ( %s ` %s ) ` %s )" % (Gr("w0"), KB, Y)
    c.st("eqtrd", [c.st("3eqtrd", [e1, e2, e3], "( %s ` O ) = %s" % (CVSr("w0", "K1"), T1)), c.st("eqtrd", [e4, e5], "%s = %s" % (T1, GRL("w0", KB, CVSr("w0", KB), Y)))], KCVSENT_C)
    p.done()


if __name__ == "__main__":
    gen_kcvsentw()
    open("k106t.msrc", "w").write("\n".join(kh.L) + "\n")
