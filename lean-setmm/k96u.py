#!/usr/bin/env python3
"""v2 copy of Step 4d (k79, seventeenth part): kncvw, the entry of a rule's converted
valuation at the minor premise of constructor ` J ` is k73a's converted
minor premise ` NCV ` (with k74b's bound variables) over the minor
premise's telescope ` ( W ` J ) ` , at the converted prefix
` CVSr ( w0 , ( NF +o J ) ) ` and the original prefix, applied to the
minor premise's value ( ` kcnvvalw ` at ` FK ` , ` NCr ` , the converter
` Y' ` as k74b's ` YT ` , ` kculwc ` for the guard).  This is ` krhstrw ` 's
` NCVH ` .  Writes k96u.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from karith import Arith
from k13b import KPS, up, eq_sub
from k13c import rsp_at
from k15d import fd_of
from k63a import D1, D2, D3
from k72a import NFM
from k41h import NF, Mm, Fs
from k44i import FK
from k95b import NCV, BODYJ
from k96a import MCV
from k96b import YT, NCVz, REN
from k96f import NLr, GRq, GRL, CVSr, CNV, NCr, PFr, FCV
from k96g import KCNVVAL_H, KCNVVAL_C
from k13c import AW
del kh.L[:]

KTW = k92b.KTW

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
CN = CNV("w0")
NJ = "( %s +o J )" % NF
QJ = CVSr("w0", NJ)
BJ = PFr("w0", NJ)
YF = "( w0 ` %s )" % FK
FR = "( %s +o G )" % fJ
WJ = "( W ` J )"
MJ = dict(REN, E=WJ, H=FR, X="X", A=QJ, B=BJ, Y=YF)
NCVJ = tinst(NCV, MJ)
BODYJr = tinst(BODYJ, MJ)
FD = "( LW ^m %s )" % D2
KNCV_H = ((KCNVVAL_H, ("J e. %s" % Mm, "G e. _om", "s e. %s" % D1), ("U e. %s" % D3, "Y' = %s" % YT)),
          (("( H' ` J ) = %s" % FR, "( X' ` J ) = X"), ("%s e. KEx" % WJ, KPS(WJ, FR))))
KNCV_C = "( %s ` %s ) = %s" % (CN, FK, NCVJ)


def gen_kncvw():
    p = P("kncvw", "The entry of a rule's converted valuation at a minor premise is the converted minor premise at the converted prefix.")
    c = Ctx(p, KNCV_H)
    g = c.get
    w0D, nfO, mmO, fO, jM, gO, sS, uD = g("w0 e. %s" % D2), g(om(NF)), g(om(Mm)), g(om(fJ)), g("J e. %s" % Mm), g("G e. _om"), g("s e. %s" % D1), g("U e. %s" % D3)
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO})
    nlO, nfmO = A.mem(NLr), A.mem(NFM)
    jO = c.st("syl2anc", [jM, mmO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    KM = "( KSb ` <. %s , suc J >. )" % Mm
    assert FK == "( %s +o %s )" % (fJ, KM)
    kr = c.st("syl2anc", [mmO, jM, p.st("ksbreg", [], "( ( %s e. _om /\\ J e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = J ) )" % (Mm, Mm, KM, Mm, Mm, KM))],
              "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = J )" % (KM, Mm, Mm, KM))
    kmO = c.st("syl2anc", [c.st("simpld", [kr], "%s e. %s" % (KM, Mm)), mmO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KM, Mm, Mm, KM))], om(KM))
    inv = c.st("syl2anc", [mmO, jM, p.st("ksbinvg", [], "( ( %s e. _om /\\ J e. %s ) -> ( suc J +o %s ) = %s )" % (Mm, Mm, KM, Mm))], "( suc J +o %s ) = %s" % (KM, Mm))
    A2 = Arith(p, c, {NF: nfO, "J": jO, KM: kmO, fJ: fO})
    SF = "( suc %s +o %s )" % (FK, NJ)
    n1 = c.st("eqtrd", [A.eq(NLr, "( %s +o ( %s +o %s ) )" % (NF, Mm, fJ)), c.st("oveq2d", [c.st("oveq1d", [c.st("eqcomd", [inv], "%s = ( suc J +o %s )" % (Mm, KM))], "( %s +o %s ) = ( ( suc J +o %s ) +o %s )" % (Mm, fJ, KM, fJ))],
                                                                                  "( %s +o ( %s +o %s ) ) = ( %s +o ( ( suc J +o %s ) +o %s ) )" % (NF, Mm, fJ, NF, KM, fJ))],
              "%s = ( %s +o ( ( suc J +o %s ) +o %s ) )" % (NLr, NF, KM, fJ))
    n2 = c.st("eqtrd", [n1, A2.eq("( %s +o ( ( suc J +o %s ) +o %s ) )" % (NF, KM, fJ), SF)], "%s = %s" % (NLr, SF))
    fkN = c.st("eleqtrrd", [A2.lt(FK, SF), n2], "%s e. %s" % (FK, NLr))
    # kcnvval at FK
    cnv = kasm.apply(p, c, "kcnvvalw", KCNVVAL_H, KCNVVAL_C, {})
    KSr = lambda o: "( KSb ` <. %s , suc %s >. )" % (NLr, o)
    POSr = lambda o: "( %s ` %s ) = %s" % (CN, o, GRL("w0", KSr(o), CVSr("w0", KSr(o)), "( w0 ` %s )" % o))
    POR = "A. o e. %s %s" % (NLr, POSr("o"))
    CSD = "A. k e. suc %s %s e. %s" % (NLr, CVSr("w0", "k"), D2)
    por, csd = c.st("simp1d", [cnv], POR), c.st("simp2d", [cnv], CSD)
    pr = rsp_at(p, c, "o", FK, NLr, POSr, por, fkN)
    b1, B1 = eq_sub(p, c, n2, NLr, SF, KSr(FK))
    b2 = c.st("syl2anc", [A2.mem("suc %s" % FK), A2.mem(NJ), p.st("ksbadd", [], "( ( suc %s e. _om /\\ %s e. _om ) -> %s = %s )" % (FK, NJ, B1, NJ))], "%s = %s" % (B1, NJ))
    be = c.st("eqtrd", [b1, b2], "%s = %s" % (KSr(FK), NJ))
    G0 = GRL("w0", KSr(FK), CVSr("w0", KSr(FK)), YF)
    q1, Q1 = eq_sub(p, c, be, KSr(FK), NJ, G0)
    GQ = GRq("w0", NJ, QJ, YF)
    assert Q1 == "if ( %s e. LW , %s , (/) )" % (GQ, GQ)
    nNF = c.st("mpi", [p.st("elirr", [], "-. %s e. %s" % (NJ, NJ)), c.st("ssneld", [A2.le(NF, NJ)], "( -. %s e. %s -> -. %s e. %s )" % (NJ, NJ, NJ, NF))], "-. %s e. %s" % (NJ, NF))
    njM = c.st("mpbid", [jM, c.st("syl3anc", [jO, mmO, nfO, p.st("nnaord", [], "( ( J e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( J e. %s <-> %s e. %s ) )" % (Mm, NF, Mm, NJ, NFM))],
                                  "( J e. %s <-> %s e. %s )" % (Mm, NJ, NFM))], "%s e. %s" % (NJ, NFM))
    NC0 = NCr("w0", NJ, QJ, YF)
    IN2 = "if ( %s e. %s , %s , %s )" % (NJ, NFM, NC0, FCV(NJ, YF))
    assert GQ == "if ( %s e. %s , %s , %s )" % (NJ, NF, MCV(NJ, YF), IN2)
    i1 = c.st("syl", [nNF, p.st("iffalse", [], "( -. %s e. %s -> %s = %s )" % (NJ, NF, GQ, IN2))], "%s = %s" % (GQ, IN2))
    i2 = c.st("syl", [njM, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (NJ, NFM, IN2, NC0))], "%s = %s" % (IN2, NC0))
    kj = c.st("syl2anc", [nfO, jO, p.st("ksbadd", [], "( ( %s e. _om /\\ J e. _om ) -> ( KSb ` <. %s , %s >. ) = J )" % (NF, NJ, NF))], "( KSb ` <. %s , %s >. ) = J" % (NJ, NF))
    n3, N3 = eq_sub(p, c, kj, "( KSb ` <. %s , %s >. )" % (NJ, NF), "J", NC0)
    R3 = "<. %s , %s >." % (BJ, YF)
    R2 = "<. %s , %s >." % (QJ, R3)
    ZZ = "<. J , %s >." % R2
    assert N3 == "( Y' ` %s )" % ZZ
    gq = c.st("3eqtrd", [i1, i2, n3], "%s = %s" % (GQ, N3))
    # the converter YT at the pair
    yt1 = c.st("fveq1d", [g("Y' = %s" % YT)], "%s = ( %s ` %s )" % (N3, YT, ZZ))
    NZ = tinst(NCVz, {"z1": ZZ})
    zzV = c.st("a1i", [p.st("opex", [], "%s e. _V" % ZZ)], "%s e. _V" % ZZ)
    nzV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % NZ)], "%s e. _V" % NZ)
    yt2 = c.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (YT, YT)), p.st("!cong", [], "( z1 = %s -> %s = %s )" % (ZZ, NCVz, NZ)), zzV, nzV], "( %s ` %s ) = %s" % (YT, ZZ, NZ))
    jV = c.st("elexd", [jM], "J e. _V")
    r2V = c.st("a1i", [p.st("opex", [], "%s e. _V" % R2)], "%s e. _V" % R2)
    r3V = c.st("a1i", [p.st("opex", [], "%s e. _V" % R3)], "%s e. _V" % R3)
    qjV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % QJ)], "%s e. _V" % QJ)
    bjV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % BJ)], "%s e. _V" % BJ)
    yfV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % YF)], "%s e. _V" % YF)

    def proj(which, A_, al, B_, bl):
        lab = "op1stg" if which == 1 else "op2ndg"
        res = A_ if which == 1 else B_
        nm = "1st" if which == 1 else "2nd"
        return c.st("syl2anc", [al, bl, p.st(lab, [], "( ( %s e. _V /\\ %s e. _V ) -> ( %s ` <. %s , %s >. ) = %s )" % (A_, B_, nm, A_, B_, res))], "( %s ` <. %s , %s >. ) = %s" % (nm, A_, B_, res))
    steps = [(proj(2, "J", jV, R2, r2V), "( 2nd ` %s )" % ZZ, R2), (proj(1, "J", jV, R2, r2V), "( 1st ` %s )" % ZZ, "J"),
             (proj(2, QJ, qjV, R3, r3V), "( 2nd ` %s )" % R2, R3), (proj(1, QJ, qjV, R3, r3V), "( 1st ` %s )" % R2, QJ),
             (proj(2, BJ, bjV, YF, yfV), "( 2nd ` %s )" % R3, YF), (proj(1, BJ, bjV, YF, yfV), "( 1st ` %s )" % R3, BJ)]
    cur, curs = None, NZ
    for lab, old, new_ in steps:
        e, E = eq_sub(p, c, lab, old, new_, curs)
        cur = e if cur is None else c.st("eqtrd", [cur, e], "%s = %s" % (NZ, E))
        curs = E
    hj, HJ = eq_sub(p, c, g("( H' ` J ) = %s" % FR), "( H' ` J )", FR, curs)
    xj, XJ = eq_sub(p, c, g("( X' ` J ) = X"), "( X' ` J )", "X", HJ)
    assert XJ == NCVJ, (XJ[:300], NCVJ[:300])
    nzj = c.st("eqtrd", [c.st("eqtrd", [cur, hj], "%s = %s" % (NZ, HJ)), xj], "%s = %s" % (NZ, NCVJ))
    gqv = c.st("eqtrd", [c.st("3eqtrd", [gq, yt1, yt2], "%s = %s" % (GQ, NZ)), nzj], "%s = %s" % (GQ, NCVJ))
    # the guard: the converted minor premise lies in LW ( kculwc )
    BV = BODYJr[len("( x0 e. %s |-> " % D2):-2]
    assert BODYJr == "( x0 e. %s |-> %s )" % (D2, BV)
    AWv = BV[len("if ( "):BV.index(" e. LW , ")]
    assert BV == "if ( %s e. LW , %s , (/) )" % (AWv, AWv)
    c0 = Ctx(p, "s e. %s" % D1)
    cx = Ctx(p, (c0.t, "x0 e. %s" % D2))
    cy = Ctx(p, (cx.t, "%s e. LW" % AWv))
    ifl = p.st("ifclda", [cy.get("%s e. LW" % AWv), p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ -. %s e. LW ) -> (/) e. LW )" % (cx.H, AWv))], "( %s -> %s e. LW )" % (cx.H, BV))
    bfd = c.st("syl", [sS, fd_of(p, c0, BODYJr, "x0", BV, ifl)], "%s e. %s" % (BODYJr, FD))
    nfmS = c.st("syl2anc", [nfmO, fO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (NFM, fJ, NFM, NLr))], "%s C_ %s" % (NFM, NLr))
    njS = c.st("syl", [c.st("sseldd", [nfmS, njM], "%s e. %s" % (NJ, NLr)), p.st("elelsuc", [], "( %s e. %s -> %s e. suc %s )" % (NJ, NLr, NJ, NLr))], "%s e. suc %s" % (NJ, NLr))
    qjD = rsp_at(p, c, "k", NJ, "suc %s" % NLr, lambda k: "%s e. %s" % (CVSr("w0", k), D2), csd, njS)
    frO = Arith(p, c, {fJ: fO, "G": gO}).mem(FR)
    CUH = "( %s e. _om /\\ ( ( ( s e. %s /\\ U e. %s ) /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. %s ) ) /\\ %s )" % (FR, D1, D3, BODYJr, FD, WJ, QJ, D2, KPS(WJ, FR))
    assert NCVJ == "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , U >. >. >. >. )" % (WJ, FR, BODYJr, QJ)
    MID = "( ( ( s e. %s /\\ U e. %s ) /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. %s ) )" % (D1, D3, BODYJr, FD, WJ, QJ, D2)
    mid = c.st("jca", [c.st("jca", [c.st("jca", [sS, uD], "( s e. %s /\\ U e. %s )" % (D1, D3)), bfd], "( ( s e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, BODYJr, FD)),
                       c.st("jca", [g("%s e. KEx" % WJ), qjD], "( %s e. KEx /\\ %s e. %s )" % (WJ, QJ, D2))], MID)
    cuh = c.st("3jca", [frO, mid, g(KPS(WJ, FR))], CUH)
    nL = c.st("syl", [cuh, p.st("kculwc", [], "( %s -> %s e. LW )" % (CUH, NCVJ))], "%s e. LW" % NCVJ)
    gL = c.st("eqeltrd", [gqv, nL], "%s e. LW" % GQ)
    it = c.st("syl", [gL, p.st("iftrue", [], "( %s e. LW -> %s = %s )" % (GQ, Q1, GQ))], "%s = %s" % (Q1, GQ))
    c.st("eqtrd", [c.st("3eqtrd", [pr, q1, it], "( %s ` %s ) = %s" % (CN, FK, GQ)), gqv], KNCV_C)
    p.done()


if __name__ == "__main__":
    gen_kncvw()
    open("k96u.msrc", "w").write("\n".join(kh.L) + "\n")
