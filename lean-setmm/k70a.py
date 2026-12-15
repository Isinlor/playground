#!/usr/bin/env python3
"""Step 4d (k70, first part): facts about Step 4c's constructors for the
original constructors of a nested block (v1).  kmvcbfc: the body of a
constructor's value lies, at every valuation of its binders, in the value of
the constructor's result type there (the step of ` kmvcbtyp ` before
` kcutyp ` , extracted from k43g's generator).  kcodom: when the block has no
parameters and the constructor's former no indices, the result type's value
at any valuation is the set of coherent trees of the former with no index
values (as k68b's ` krecdom ` for a recursive field).  Writes k70a.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, KPS, up, trep
from k13c import rsp_at
from k15b import R0
from k15d import KIg
from k24a import KXT, ROOT
from k40a import MCO as CO, MRX as RX, MCY, MPAR, MVI
from k40f import KSPF_H, KSPF_C, KFIBFD_H
import k43g
from k43g import KVCB_H, FCx, XTC, OJ, Aa, Qq, NN, I_, Gj, FI, CLAo, UIVo, TYJb, owner_facts
from k42m import Bj, SPJ, IC
from k42c import Pp, CJ, fJ, Mm
from k40f import PF
from k42d import PRs
del kh.L[:]

KMVCBFC_C = "A. q e. %s ( %s ` q ) e. %s" % (XTC, FCx, KIg(Bj, "q", "U"))
VNP = "%s = (/)" % Pp
VNIo = "%s = (/)" % Qq
CO0 = CO("D", "S", "T", R0)
REC0 = "{ t e. %s | %s = <. %s , (/) >. }" % (CO0, RX("D", "S", "T", R0, ROOT("t")), OJ)
KCODOM_H = (KVCB_H, ((VNP, VNIo), ("-. %s" % PRs, "H e. %s" % D2)))
KCODOM_C = "%s = %s" % (KIg(Bj, "H", "U"), REC0)


def _src():
    src = inspect.getsource(k43g.gen_kmvcbtyp)
    src = src.replace("def gen_kmvcbtyp():", "def gen_kmvcbfc():", 1)
    old = 'p = P("kmvcbtyp", "The value of a constructor of a mutual block with recursive fields lies in the value of its type.")'
    assert src.count(old) == 1
    src = src.replace(old, 'p = P("kmvcbfc", "The body of the value of a constructor of a mutual block lies, at every valuation of its binders, in the value of its result type there.")', 1)
    e = '    hyp = ral_intro(p, c, "q", "z", XTC, lambda q: "( %s ` %s ) e. %s" % (FCx, q, KIg(Bj, q, "U")), pz)\n'
    assert src.count(e) == 1
    i = src.index(e) + len(e)
    return src[:i] + "    p.done()\n"


def gen_kmvcbfc():
    ns = dict(vars(k43g))
    ns.update(P=P)
    exec(_src(), ns)
    ns["gen_kmvcbfc"]()


def gen_kcodom():
    p = P("kcodom", "v1: when a mutual block has no parameters and a constructor's former no indices, the value of the constructor's result type at any valuation is the set of coherent trees of the former with no index values.")
    c = Ctx(p, KCODOM_H)
    g = c.get
    sS, sT, sU, sD = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V")
    vnp, vni, npr, hD = g(VNP), g(VNIo), g("-. %s" % PRs), g("H e. %s" % D2)
    of = owner_facts(p, c)
    sA, sQ, kpa = of["%s e. KEx" % Aa], of["%s e. _om" % Qq], of[KPS(Aa, NN)]
    sP = g("%s e. _om" % Pp)
    cK, kpc = g("%s e. KEx" % CJ), g(KPS(CJ, PF))
    from k40c import G3, g3_at
    fO = g3_at(p, c, "J", g("J e. %s" % Mm), g(G3))[0]
    nPF = c.st("syl2anc", [sP, fO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, fJ, PF))], "%s e. _om" % PF)
    nNN = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    nn0 = c.st("eqtrd", [c.st("oveq12d", [vnp, vni], "%s = ( (/) +o (/) )" % NN), c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("nna0", [], "( (/) e. _om -> ( (/) +o (/) ) = (/) )")], "( (/) +o (/) ) = (/)")], "( (/) +o (/) ) = (/)")],
               "%s = (/)" % NN)
    bjK = c.st("syl3anc", [cK, nPF, kpc, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CJ, PF, KPS(CJ, PF), Bj))], "%s e. KEx" % Bj)
    spj = g(SPJ)
    SPH = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, Bj)
    sph = c.st("simplld", [spj], SPH)
    spn = c.st("simplrd", [spj], "( %s KSp %s ) = %s" % (Bj, NN, IC))
    gV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % Gj)], "%s e. _V" % Gj)
    fiD = kasm.apply(p, c, "kmfibfd", tinst(KFIBFD_H, {"E": OJ}), "%s e. %s" % (FI, "( LW ^m ( LW ^m _om ) )"), {"%s e. _om" % Qq: sQ})
    CUS = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (Aa, NN, FI, R0)
    tV = c.st("elexd", [sT], "T e. _V")
    ojV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % OJ)], "%s e. _V" % OJ)
    vs = c.st("syl3anc", [sS, sD, c.st("jca", [tV, ojV], "( T e. _V /\\ %s e. _V )" % OJ),
                          p.st("kmvibs", [], "( ( S e. %s /\\ D e. _V /\\ ( T e. _V /\\ %s e. _V ) ) -> ( %s ` S ) = %s )" % (D1, OJ, MVI("D", "T", OJ), CUS))], "( %s ` S ) = %s" % (MVI("D", "T", OJ), CUS))
    uis = c.st("eqtrd", [c.st("fveq1d", [of[UIVo]], "( ( U ` %s ) ` S ) = ( %s ` S )" % (I_, MVI("D", "T", OJ))), vs], "( ( U ` %s ) ` S ) = %s" % (I_, CUS))
    # the empty families
    SHG = "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( %s ` k ) )" % (NN, NN, NN, Bj, Gj)
    GKX = "A. k e. %s ( %s ` k ) e. KEx" % (NN, Gj)
    NMG = "A. k e. %s ( ( KNm ` ( %s ` k ) ) ` Y ) = 1o" % (NN, Gj)
    TYB = TYJb("H", "k")
    empt = {}
    for st in (SHG, GKX, NMG, TYB):
        body0 = st.replace(NN, "(/)")
        assert body0.startswith("A. ") and body0.split()[3] == "(/)"
        bi = c.st("syl", [nn0, p.st("!cong", [], "( %s = (/) -> ( %s <-> %s ) )" % (NN, st, body0))], "( %s <-> %s )" % (st, body0))
        empt[st] = c.st("mpbird", [c.st("a1i", [p.st("ral0", [], body0)], body0), bi], st)
    FD_ = "( LW ^m ( LW ^m _om ) )"
    M5 = {"A": Aa, "N": NN, "F": FI, "R": "H", "G": Gj, "B": Bj, "E": OJ}
    facts = {"H e. %s" % D2: hD, "%s e. _V" % Gj: gV, "%s e. %s" % (FI, FD_): fiD, "( ( U ` %s ) ` S ) = %s" % (I_, CUS): uis, "%s e. _om" % NN: nNN, "%s e. KEx" % Bj: bjK,
             SPH: sph, "( %s KSp %s ) = %s" % (Bj, NN, IC): spn, SHG: empt[SHG], GKX: empt[GKX], NMG: empt[NMG], TYB: empt[TYB], CLAo: of[CLAo], "%s e. KEx" % Aa: sA, KPS(Aa, NN): kpa}
    Hs = tinst(KSPF_H, M5)
    miss = kasm.missing(c, Hs, facts)
    assert not miss, [m_[:200] for m_ in miss]
    KSPC = tsub(KSPF_C, M5)
    WH = tsub(k43g.Z0J, M5)
    assert KSPC == "( %s e. %s /\\ %s = ( %s ` %s ) )" % (WH, KXT(Aa, NN, "S", R0, "T"), KIg(Bj, "H", "U"), FI, WH), KSPC[:300]
    sf = kasm.apply(p, c, "kmspfi", Hs, KSPC, facts)
    # no arguments: the argument valuation is the base
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    wX = c.st("simpld", [sf], "%s e. %s" % (WH, KXT(Aa, NN, "S", R0, "T")))
    X0 = KXT(Aa, "(/)", "S", R0, "T")
    WX = "%s e. %s" % (WH, KXT(Aa, NN, "S", R0, "T"))
    WH0 = WH.replace(NN, "(/)")
    assert WX.replace(NN, "(/)") == "%s e. %s" % (WH0, X0)
    wX0 = c.st("mpbid", [wX, c.st("syl", [nn0, p.st("!cong", [], "( %s = (/) -> ( %s <-> %s e. %s ) )" % (NN, WX, WH0, X0))], "( %s <-> %s e. %s )" % (WX, WH0, X0))], "%s e. %s" % (WH0, X0))
    x0 = c.st("syl2anc", [c.st("3jca", [sS, r0, sT], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)), sA,
                          p.st("kxt0r", [], "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ %s e. KEx ) -> %s = { %s } )" % (D1, R0, D2, D3, Aa, X0, R0))], "%s = { %s }" % (X0, R0))
    w00 = c.st("syl", [c.st("eleqtrd", [wX0, x0], "%s e. { %s }" % (WH0, R0)), p.st("elsni", [], "( %s e. { %s } -> %s = %s )" % (WH0, R0, WH0, R0))], "%s = %s" % (WH0, R0))
    wh = c.st("syl", [nn0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (NN, WH, WH0))], "%s = %s" % (WH, WH0))
    w0 = c.st("eqtrd", [wh, w00], "%s = %s" % (WH, R0))
    # the former's body at the base
    MCYz = lambda z: MCY("D", "S", "T", z, OJ)
    IFz = lambda z: "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRs, MCYz(z), MCYz(z))
    assert FI == "( z e. %s |-> %s )" % (D2, IFz("z"))
    ifV = p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % MCYz(R0)),
                        p.st("rabex", [p.st("fvex", [], "%s e. _V" % CO("D", "S", "T", MPAR("D", R0, OJ)))], "%s e. _V" % MCYz(R0))], "%s e. _V" % IFz(R0))
    fv = c.st("syl", [r0, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> %s = %s )" % (R0, IFz("z"), IFz(R0))), p.st("eqid", [], "%s = %s" % (FI, FI)), ifV],
                               "( %s e. %s -> ( %s ` %s ) = %s )" % (R0, D2, FI, R0, IFz(R0)))], "( %s ` %s ) = %s" % (FI, R0, IFz(R0)))
    fv2 = c.st("eqtrd", [fv, c.st("iffalsed", [npr], "%s = %s" % (IFz(R0), MCYz(R0)))], "( %s ` %s ) = %s" % (FI, R0, MCYz(R0)))
    PAR0 = MPAR("D", R0, OJ)
    PAR1 = "( w e. _om |-> ( %s ` ( (/) +o w ) ) )" % R0
    PAR2 = "( w e. _om |-> ( %s ` w ) )" % R0
    assert PAR0 == "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (R0, Qq)
    pa1 = c.st("syl", [vni, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (Qq, PAR0, PAR1))], "%s = %s" % (PAR0, PAR1))
    pa2 = p.st("mpteq2ia", [p.st("fveq2d", [p.st("nna0r", [], "( w e. _om -> ( (/) +o w ) = w )")], "( w e. _om -> ( %s ` ( (/) +o w ) ) = ( %s ` w ) )" % (R0, R0))], "%s = %s" % (PAR1, PAR2))
    rfn = p.st("ax-mp", [p.st("ax-mp", [p.st("kr0", [], "%s e. %s" % (R0, D2)), p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (R0, D2, R0))], "%s : _om --> LW" % R0),
                         p.st("ffn", [], "( %s : _om --> LW -> %s Fn _om )" % (R0, R0))], "%s Fn _om" % R0)
    pa3 = p.st("mpbi", [rfn, p.st("dffn5", [], "( %s Fn _om <-> %s = %s )" % (R0, R0, PAR2))], "%s = %s" % (R0, PAR2))
    par = c.st("eqtr4d", [c.st("eqtrd", [pa1, c.st("a1i", [pa2], "%s = %s" % (PAR1, PAR2))], "%s = %s" % (PAR0, PAR2)), c.st("a1i", [pa3], "%s = %s" % (R0, PAR2))], "%s = %s" % (PAR0, R0))
    MC0 = MCYz(R0)
    MC1 = trep(MC0, PAR0, R0)
    m1 = c.st("syl", [par, p.st("!cong", [], "( %s = %s -> %s = %s )" % (PAR0, R0, MC0, MC1))], "%s = %s" % (MC0, MC1))
    IX = "( i e. %s |-> ( %s ` i ) )" % (Qq, R0)
    IX0 = "( i e. (/) |-> ( %s ` i ) )" % R0
    assert MC1.count(IX) == 1 and MC1.replace(IX, "").count(Qq) == 0
    MC2 = MC1.replace(IX, IX0)
    m2 = c.st("syl", [vni, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (Qq, MC1, MC2))], "%s = %s" % (MC1, MC2))
    MC3 = MC2.replace(IX0, "(/)")
    assert MC3 == REC0, MC3[:300]
    m3 = c.st("a1i", [p.st("ax-mp", [p.st("mpt0", [], "%s = (/)" % IX0), p.st("!cong", [], "( %s = (/) -> %s = %s )" % (IX0, MC2, MC3))], "%s = %s" % (MC2, MC3))], "%s = %s" % (MC2, MC3))
    k2 = c.st("eqtrd", [c.st("simprd", [sf], "%s = ( %s ` %s )" % (KIg(Bj, "H", "U"), FI, WH)), c.st("fveq2d", [w0], "( %s ` %s ) = ( %s ` %s )" % (FI, WH, FI, R0))], "%s = ( %s ` %s )" % (KIg(Bj, "H", "U"), FI, R0))
    k3 = c.st("eqtrd", [k2, fv2], "%s = %s" % (KIg(Bj, "H", "U"), MC0))
    c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [k3, m1], "%s = %s" % (KIg(Bj, "H", "U"), MC1)), m2], "%s = %s" % (KIg(Bj, "H", "U"), MC2)), m3], KCODOM_C)
    p.done()


if __name__ == "__main__":
    gen_kmvcbfc()
    gen_kcodom()
    open("k70a.msrc", "w").write("\n".join(kh.L) + "\n")
