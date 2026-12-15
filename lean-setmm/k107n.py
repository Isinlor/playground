#!/usr/bin/env python3
"""v3 (k107, fourteenth part): kaxup, k80f's ` kaxu ` with the block's
parameters: the value at Step 4c's model ` U ` of a former ` E ` without
indices, applied ( ` KAw ` ) to a valuation ` Z ` reached through the
former type's ` P ` parameter binders, is the set of coherent trees at ` Z `
whose root is ` E ` with no index values.  ` U ` gives the former its
canonical value ` KMvi ` , whose value at ` S ` is ` KCu ` over the former's
` P +o Q ` binders ( ` Q = (/) ` ) of the former's body; ` kcuapp ` applies it
at ` Z ` , and the body at ` Z ` has ` Z ` as its parameters' part.  Writes
k107n.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from k13b import D1, D2, D3, KPS
from k13c import CU, AW
from k15b import R0
from k16c import XTl
from k16d import kcuapp_inst, CUl
from k24a import ROOT
from k40a import MCO as CO, MRX as RX, MCY, MPAR
from k40f import KFIBFD_H
from k41h import Ie, Qe
from k42c import Pp
from k42d import PRs
from k80f import E, FIE, NNE, AE, VIBE, CUSE, UIE
del kh.L[:]

COz = CO("D", "S", "T", "Z")
REC0Z = lambda e: "{ t e. %s | %s = <. %s , (/) >. }" % (COz, RX("D", "S", "T", "Z", ROOT("t")), e)
AXAU = lambda e: AW("( ( U ` %s ) ` S )" % Ie(e), Pp, "Z")
ZXE = "Z e. %s" % XTl(AE, Pp, R0, "S", "T")
KAXUP_H = (KFIBFD_H, (("E e. dom ( 1st ` D )", UIE), ("%s = (/)" % Qe(E), "%s e. _om" % Pp, ZXE), ("-. %s" % PRs, "%s e. KEx" % AE, KPS(AE, NNE))))
KAXUP_C = "%s = %s" % (AXAU(E), REC0Z(E))


def gen_kaxup():
    p = P("kaxup", "v3: the value at Step 4c's model ` U ` of a former without indices, applied to a valuation of its parameters, is the set of coherent trees at that valuation whose root is the former with no index values.")
    c = Ctx(p, KAXUP_H)
    g = c.get
    sS, sT, sD = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V")
    eD, uie, vqe, pO, zX = g("E e. dom ( 1st ` D )"), g(UIE), g("%s = (/)" % Qe(E)), g("%s e. _om" % Pp), g(ZXE)
    npr, aX, kpn = g("-. %s" % PRs), g("%s e. KEx" % AE), g(KPS(AE, NNE))
    tV = c.st("elexd", [sT], "T e. _V")
    eV = c.st("elexd", [eD], "E e. _V")
    vs = c.st("syl3anc", [sS, sD, c.st("jca", [tV, eV], "( T e. _V /\\ E e. _V )"),
                          p.st("kmvibs", [], "( ( S e. %s /\\ D e. _V /\\ ( T e. _V /\\ E e. _V ) ) -> ( %s ` S ) = %s )" % (D1, VIBE, CUSE))],
              "( %s ` S ) = %s" % (VIBE, CUSE))
    UES = "( ( U ` %s ) ` S )" % Ie(E)
    uis = c.st("eqtrd", [c.st("fveq1d", [uie], "%s = ( %s ` S )" % (UES, VIBE)), vs], "%s = %s" % (UES, CUSE))
    # P +o Q is P
    nnp = c.st("eqtrd", [c.st("oveq2d", [vqe], "%s = ( %s +o (/) )" % (NNE, Pp)), c.st("syl", [pO, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (Pp, Pp, Pp))], "( %s +o (/) ) = %s" % (Pp, Pp))],
               "%s = %s" % (NNE, Pp))
    CUP = CU(AE, Pp, FIE, R0)
    assert CUSE.replace(NNE, Pp) == CUP and CUP == CUl(AE, Pp, FIE, R0, "S", "T")
    cup = c.st("syl", [nnp, p.st("!cong", [], "( %s = %s -> %s = %s )" % (NNE, Pp, CUSE, CUP))], "%s = %s" % (CUSE, CUP))
    kpp = c.st("syl", [nnp, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (NNE, Pp, KPS(AE, NNE), KPS(AE, Pp)))], "( %s <-> %s )" % (KPS(AE, NNE), KPS(AE, Pp)))
    kps = c.st("mpbid", [kpn, kpp], KPS(AE, Pp))
    ue = c.st("eqtrd", [uis, cup], "%s = %s" % (UES, CUP))
    aw0 = c.st("fveq2d", [c.st("opeq1d", [ue], "<. %s , <. %s , Z >. >. = <. %s , <. %s , Z >. >." % (UES, Pp, CUP, Pp))], "%s = %s" % (AXAU(E), AW(CUP, Pp, "Z")))
    # kcuapp at Z
    fiD = kasm.apply(p, c, "kmfibfd", KFIBFD_H, "%s e. ( LW ^m ( LW ^m _om ) )" % FIE, {})
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    kca = kcuapp_inst(p, c, AE, aX, Pp, pO, FIE, fiD, R0, r0, kps, "Z", zX, "S", sS, "T", sT)
    # Z is a valuation
    CTX = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)
    EKP = "( %s e. KEx /\\ %s e. _om /\\ %s )" % (AE, Pp, KPS(AE, Pp))
    SHP = "( Z e. %s /\\ A. v e. _om ( Z ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, Pp, R0)
    zsh = c.st("syl21anc", [c.st("3jca", [sS, r0, sT], CTX), c.st("3jca", [aX, pO, kps], EKP), zX,
                            p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ Z e. %s ) -> %s )" % (CTX, EKP, XTl(AE, Pp, R0, "S", "T"), SHP))], SHP)
    zD = c.st("simpld", [zsh], "Z e. %s" % D2)
    # the body at Z
    MCYz = lambda z: MCY("D", "S", "T", z, E)
    IFz = lambda z: "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRs, MCYz(z), MCYz(z))
    assert FIE == "( z e. %s |-> %s )" % (D2, IFz("z"))
    ifV = p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % MCYz("Z")),
                        p.st("rabex", [p.st("fvex", [], "%s e. _V" % CO("D", "S", "T", MPAR("D", "Z", E)))], "%s e. _V" % MCYz("Z"))], "%s e. _V" % IFz("Z"))
    fv = c.st("syl", [zD, p.st("fvmpt", [p.st("!cong", [], "( z = Z -> %s = %s )" % (IFz("z"), IFz("Z"))), p.st("eqid", [], "%s = %s" % (FIE, FIE)), ifV],
                               "( Z e. %s -> ( %s ` Z ) = %s )" % (D2, FIE, IFz("Z")))], "( %s ` Z ) = %s" % (FIE, IFz("Z")))
    fv2 = c.st("eqtrd", [fv, c.st("iffalsed", [npr], "%s = %s" % (IFz("Z"), MCYz("Z")))], "( %s ` Z ) = %s" % (FIE, MCYz("Z")))
    # no index values: the parameters' part is Z
    PAR0 = MPAR("D", "Z", E)
    PAR1 = "( w e. _om |-> ( Z ` ( (/) +o w ) ) )"
    PAR2 = "( w e. _om |-> ( Z ` w ) )"
    assert PAR0 == "( w e. _om |-> ( Z ` ( %s +o w ) ) )" % Qe(E)
    pa1 = c.st("syl", [vqe, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (Qe(E), PAR0, PAR1))], "%s = %s" % (PAR0, PAR1))
    pa2 = p.st("mpteq2ia", [p.st("fveq2d", [p.st("nna0r", [], "( w e. _om -> ( (/) +o w ) = w )")], "( w e. _om -> ( Z ` ( (/) +o w ) ) = ( Z ` w ) )")], "%s = %s" % (PAR1, PAR2))
    zfn = c.st("ffnd", [c.st("syl", [zD, p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW")], "Z Fn _om")
    pa3 = c.st("sylib", [zfn, p.st("dffn5", [], "( Z Fn _om <-> Z = %s )" % PAR2)], "Z = %s" % PAR2)
    par = c.st("eqtr4d", [c.st("eqtrd", [pa1, c.st("a1i", [pa2], "%s = %s" % (PAR1, PAR2))], "%s = %s" % (PAR0, PAR2)), pa3], "%s = Z" % PAR0)
    MC0 = MCYz("Z")
    MC1 = MC0.replace(PAR0, "Z")
    m1 = c.st("syl", [par, p.st("!cong", [], "( %s = Z -> %s = %s )" % (PAR0, MC0, MC1))], "%s = %s" % (MC0, MC1))
    IX = "( i e. %s |-> ( Z ` i ) )" % Qe(E)
    IX0 = "( i e. (/) |-> ( Z ` i ) )"
    assert MC1.count(IX) == 1 and MC1.replace(IX, "").count(Qe(E)) == 0
    MC2 = MC1.replace(IX, IX0)
    m2 = c.st("syl", [vqe, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (Qe(E), MC1, MC2))], "%s = %s" % (MC1, MC2))
    MC3 = MC2.replace(IX0, "(/)")
    assert MC3 == REC0Z(E), MC3[:300]
    m3 = c.st("a1i", [p.st("ax-mp", [p.st("mpt0", [], "%s = (/)" % IX0), p.st("!cong", [], "( %s = (/) -> %s = %s )" % (IX0, MC2, MC3))], "%s = %s" % (MC2, MC3))], "%s = %s" % (MC2, MC3))
    cur = c.st("eqtrd", [aw0, kca], "%s = ( %s ` Z )" % (AXAU(E), FIE))
    for lab, rhs in ((fv2, MC0), (m1, MC1), (m2, MC2), (m3, MC3)):
        cur = c.st("eqtrd", [cur, lab], "%s = %s" % (AXAU(E), rhs))
    assert "%s = %s" % (AXAU(E), MC3) == KAXUP_C
    p.done()


if __name__ == "__main__":
    gen_kaxup()
    open("k107n.msrc", "w").write("\n".join(kh.L) + "\n")
