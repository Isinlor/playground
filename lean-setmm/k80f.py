#!/usr/bin/env python3
"""Step 4d (k80, sixth part): kaxu, the value at Step 4c's model ` U ` of a
former ` E ` of a block without parameters whose former has no indices
(v1): ` U ` gives the former the canonical value ` KMvi ` (` kmindexarg `),
whose value at ` S ` is ` KCu ` over no binders (` kmvibs `, ` kcu0 `) of
the former's body at the empty valuation, the coherent trees whose root is
` E ` with no index values (as in k68b's ` krecdom `).  Writes k80f.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from k13b import D1, D2, D3, trep
from k13c import cu0, CU
from k15b import R0
from k24a import ROOT
from k40a import MCO as CO, MRX as RX, MCY, MPAR
from k40f import KFIBFD_H
from k41h import Ie, Ae, Qe
import k42c
from k42c import Pp
from k42d import PRs
del kh.L[:]

E = "E"
TG = k42c.TGK_
tr = lambda x: trep(x, TG, E)
FIE = tr(k42c.FI)
NNE = tr(k42c.NN)
AE = tr(k42c.Aa)
VIBE = tr(k42c.VIB("D", "T"))
assert AE == Ae(E) and NNE == "( %s +o %s )" % (Pp, Qe(E)) and VIBE == "( KMvi ` <. D , <. T , E >. >. )"
CUSE = CU(AE, NNE, FIE, R0)
COr = CO("D", "S", "T", R0)
REC0R = lambda e: "{ t e. %s | %s = <. %s , (/) >. }" % (COr, RX("D", "S", "T", R0, ROOT("t")), e)
UIE = "( U ` %s ) = %s" % (Ie(E), VIBE)
KAXU_H = (KFIBFD_H, (("E e. dom ( 1st ` D )", UIE), ("%s = (/)" % Pp, "%s = (/)" % Qe(E)), ("-. %s" % PRs, "%s e. KEx" % AE)))
KAXU_C = "( ( U ` %s ) ` S ) = %s" % (Ie(E), REC0R(E))


def gen_kaxu():
    p = P("kaxu", "v1: the value at Step 4c's model ` U ` of a former of a block without parameters, the former having no indices, is the set of coherent trees whose root is that former with no index values.")
    c = Ctx(p, KAXU_H)
    g = c.get
    sS, sT, sD = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V")
    eD, uie, vnp, vqe = g("E e. dom ( 1st ` D )"), g(UIE), g("%s = (/)" % Pp), g("%s = (/)" % Qe(E))
    npr, aX = g("-. %s" % PRs), g("%s e. KEx" % AE)
    tV = c.st("elexd", [sT], "T e. _V")
    eV = c.st("elexd", [eD], "E e. _V")
    vs = c.st("syl3anc", [sS, sD, c.st("jca", [tV, eV], "( T e. _V /\\ E e. _V )"),
                          p.st("kmvibs", [], "( ( S e. %s /\\ D e. _V /\\ ( T e. _V /\\ E e. _V ) ) -> ( %s ` S ) = %s )" % (D1, VIBE, CUSE))],
              "( %s ` S ) = %s" % (VIBE, CUSE))
    UES = "( ( U ` %s ) ` S )" % Ie(E)
    uis = c.st("eqtrd", [c.st("fveq1d", [uie], "%s = ( %s ` S )" % (UES, VIBE)), vs], "%s = %s" % (UES, CUSE))
    a00 = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("nna0", [], "( (/) e. _om -> ( (/) +o (/) ) = (/) )")], "( (/) +o (/) ) = (/)")
    nn0 = c.st("eqtrd", [c.st("oveq12d", [vnp, vqe], "%s = ( (/) +o (/) )" % NNE), c.st("a1i", [a00], "( (/) +o (/) ) = (/)")], "%s = (/)" % NNE)
    CU0 = CU(AE, "(/)", FIE, R0)
    assert CUSE.replace(NNE, "(/)") == CU0
    cuz = c.st("syl", [nn0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (NNE, CUSE, CU0))], "%s = %s" % (CUSE, CU0))
    fiD = kasm.apply(p, c, "kmfibfd", KFIBFD_H, "%s e. ( LW ^m ( LW ^m _om ) )" % FIE, {})
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    cuf = cu0(p, c, AE, aX, FIE, R0, r0, fiD)
    # the body at the base
    MCYz = lambda z: MCY("D", "S", "T", z, E)
    IFz = lambda z: "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRs, MCYz(z), MCYz(z))
    assert FIE == "( z e. %s |-> %s )" % (D2, IFz("z"))
    ifV = p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % MCYz(R0)),
                        p.st("rabex", [p.st("fvex", [], "%s e. _V" % CO("D", "S", "T", MPAR("D", R0, E)))], "%s e. _V" % MCYz(R0))], "%s e. _V" % IFz(R0))
    fv = c.st("syl", [r0, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> %s = %s )" % (R0, IFz("z"), IFz(R0))), p.st("eqid", [], "%s = %s" % (FIE, FIE)), ifV],
                               "( %s e. %s -> ( %s ` %s ) = %s )" % (R0, D2, FIE, R0, IFz(R0)))], "( %s ` %s ) = %s" % (FIE, R0, IFz(R0)))
    fv2 = c.st("eqtrd", [fv, c.st("iffalsed", [npr], "%s = %s" % (IFz(R0), MCYz(R0)))], "( %s ` %s ) = %s" % (FIE, R0, MCYz(R0)))
    # no parameters, no index values
    PAR0 = MPAR("D", R0, E)
    PAR1 = "( w e. _om |-> ( %s ` ( (/) +o w ) ) )" % R0
    PAR2 = "( w e. _om |-> ( %s ` w ) )" % R0
    assert PAR0 == "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (R0, Qe(E))
    pa1 = c.st("syl", [vqe, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (Qe(E), PAR0, PAR1))], "%s = %s" % (PAR0, PAR1))
    pa2 = p.st("mpteq2ia", [p.st("fveq2d", [p.st("nna0r", [], "( w e. _om -> ( (/) +o w ) = w )")], "( w e. _om -> ( %s ` ( (/) +o w ) ) = ( %s ` w ) )" % (R0, R0))], "%s = %s" % (PAR1, PAR2))
    rfn = p.st("ax-mp", [p.st("ax-mp", [p.st("kr0", [], "%s e. %s" % (R0, D2)), p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (R0, D2, R0))], "%s : _om --> LW" % R0),
                         p.st("ffn", [], "( %s : _om --> LW -> %s Fn _om )" % (R0, R0))], "%s Fn _om" % R0)
    pa3 = p.st("mpbi", [rfn, p.st("dffn5", [], "( %s Fn _om <-> %s = %s )" % (R0, R0, PAR2))], "%s = %s" % (R0, PAR2))
    par = c.st("eqtr4d", [c.st("eqtrd", [pa1, c.st("a1i", [pa2], "%s = %s" % (PAR1, PAR2))], "%s = %s" % (PAR0, PAR2)), c.st("a1i", [pa3], "%s = %s" % (R0, PAR2))], "%s = %s" % (PAR0, R0))
    MC0 = MCYz(R0)
    MC1 = MC0.replace(PAR0, R0)
    m1 = c.st("syl", [par, p.st("!cong", [], "( %s = %s -> %s = %s )" % (PAR0, R0, MC0, MC1))], "%s = %s" % (MC0, MC1))
    IX = "( i e. %s |-> ( %s ` i ) )" % (Qe(E), R0)
    IX0 = "( i e. (/) |-> ( %s ` i ) )" % R0
    assert MC1.count(IX) == 1 and MC1.replace(IX, "").count(Qe(E)) == 0
    MC2 = MC1.replace(IX, IX0)
    m2 = c.st("syl", [vqe, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (Qe(E), MC1, MC2))], "%s = %s" % (MC1, MC2))
    MC3 = MC2.replace(IX0, "(/)")
    assert MC3 == REC0R(E), MC3[:300]
    m3 = c.st("a1i", [p.st("ax-mp", [p.st("mpt0", [], "%s = (/)" % IX0), p.st("!cong", [], "( %s = (/) -> %s = %s )" % (IX0, MC2, MC3))], "%s = %s" % (MC2, MC3))], "%s = %s" % (MC2, MC3))
    cur = uis
    for lab, rhs in ((cuz, CU0), (cuf, "( %s ` %s )" % (FIE, R0)), (fv2, MC0), (m1, MC1), (m2, MC2), (m3, MC3)):
        cur = c.st("eqtrd", [cur, lab], "%s = %s" % (UES, rhs))
    assert "%s = %s" % (UES, MC3) == KAXU_C
    p.done()


if __name__ == "__main__":
    gen_kaxu()
    open("k80f.msrc", "w").write("\n".join(kh.L) + "\n")
