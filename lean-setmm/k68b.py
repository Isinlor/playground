#!/usr/bin/env python3
"""Step 4d (k68, second part): krecdom, the domain of a recursive field at
` U ` (v1: the block has no parameters, the field's target former has no
indices, the field has no binders).  The field's type is the target former's
constant, whose value at ` U ` is the former's body at the empty valuation
(` kmspfi ` with no arguments), the coherent trees whose root is the target
former with no index values.  Writes k68b.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, KPS, up
from k13c import rsp_at
from k15b import R0
from k15d import KIg
from k24a import KXT, ROOT
from k40a import MCO as CO, MRX as RX, MCY, MPAR, MFI, MVI, DM, MRP as RP
from k40c import G3R
from k40f import KSPF_H, KSPF_C, KFIBFD_H
from k42h import SPKb, TYKb, GK, BK, dmK, NYK, TGk, Ak, Qk, Ik, NNk, ICk, CLAk, UIVk, target_facts
from k42c import Pp, Mm, CJ, fJ, BJ, RPJ, FI, M3, Wq, TGK_, Aa, Qq, NN, I_, IC, VIB
from k42d import KZL_CTX, HZ2, HSM, PRs
from k64a import V1
del kh.L[:]

COt = CO("D", "S", "T", "Z")
VNP = "%s = (/)" % Pp
VNIK = "%s = (/)" % Qq
REC0 = lambda E: "{ t e. %s | %s = <. %s , (/) >. }" % (COt, RX("D", "S", "T", "Z", ROOT("t")), E)
KRECDOM_H = ((KZL_CTX[0], (HZ2[0][0], HZ2[0][1], HZ2[1][1]), HSM[2]), ((V1, VNP, VNIK), ("K e. %s" % RPJ, "H e. %s" % D2), "-. %s" % PRs))
KRECDOM_C = "%s = %s" % (KIg(dmK("K"), "H", "U"), REC0(TGK_))


def gen_krecdom():
    p = P("krecdom", "v1: the domain of a recursive field without binders at ` U ` , when the block has no parameters and the target former no indices, is the set of coherent trees of the target former.")
    c = Ctx(p, KRECDOM_H)
    g = c.get
    sS, sT, sU, sD, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("J e. %s" % Mm)
    kR, hD, vnp, vnik, npr = g("K e. %s" % RPJ), g("H e. %s" % D2), g(VNP), g(VNIK), g("-. %s" % PRs)
    tV = c.st("elexd", [sT], "T e. _V")
    tf = target_facts(p, c, "K", kR)
    sP = g("%s e. _om" % Pp)
    sQ = tf["%s e. _om" % Qq]
    nNN = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    # the field: no binders, so its body is its type
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM("D", o, k), "( KNy ` %s )" % DM("D", o, k), KPS(DM("D", o, k), "( KNy ` %s )" % DM("D", o, k), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (RP("D", o), G3Rb(o, "k")), g(G3R), jM)
    gK = rsp_at(p, c, "k", "K", RPJ, lambda k: G3Rb("J", k), gJ, kR)
    assert dmK("K") == DM("D", "J", "K") and NYK("K") == "( KNy ` %s )" % DM("D", "J", "K")
    dK = c.st("simp1d", [gK], "%s e. KEx" % dmK("K"))
    ny0 = rsp_at(p, c, "k", "K", RPJ, lambda k: "%s = (/)" % NYK(k), g(V1), kR)
    B1 = BK("K")
    assert B1 == "( ( KBd ` %s ) ` %s )" % (dmK("K"), NYK("K"))
    B10 = "( ( KBd ` %s ) ` (/) )" % dmK("K")
    b1 = c.st("eqtrd", [c.st("fveq2d", [ny0], "%s = %s" % (B1, B10)), c.st("syl", [dK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (dmK("K"), B10, dmK("K")))], "%s = %s" % (B10, dmK("K")))],
               "%s = %s" % (B1, dmK("K")))
    bK = c.st("eqeltrd", [b1, dK], "%s e. KEx" % B1)
    # no arguments
    nn0 = c.st("eqtrd", [c.st("oveq12d", [vnp, vnik], "%s = ( (/) +o (/) )" % NN), c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("nna0", [], "( (/) e. _om -> ( (/) +o (/) ) = (/) )")], "( (/) +o (/) ) = (/)")], "( (/) +o (/) ) = (/)")],
                "%s = (/)" % NN)
    sp1 = rsp_at(p, c, "k", "K", RPJ, lambda k: SPKb(k), g(HSM[2][0]), kR)
    SPH = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, B1)
    sph = c.st("simplld", [sp1], SPH)
    spn = c.st("simplrd", [sp1], "( %s KSp %s ) = %s" % (B1, NN, IC))
    G1 = GK("K")
    gV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % G1)], "%s e. _V" % G1)
    fiD = kasm.apply(p, c, "kmfibfd", tinst(KFIBFD_H, {"E": TGK_}), "%s e. %s" % (FI, "( LW ^m ( LW ^m _om ) )"), {"%s e. _om" % Qq: sQ})
    CUS = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (Aa, NN, FI, R0)
    tgV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % TGK_)], "%s e. _V" % TGK_)
    vs = c.st("syl3anc", [sS, sD, c.st("jca", [tV, tgV], "( T e. _V /\\ %s e. _V )" % TGK_),
                          p.st("kmvibs", [], "( ( S e. %s /\\ D e. _V /\\ ( T e. _V /\\ %s e. _V ) ) -> ( %s ` S ) = %s )" % (D1, TGK_, VIB("D", "T"), CUS))], "( %s ` S ) = %s" % (VIB("D", "T"), CUS))
    uis = c.st("eqtrd", [c.st("fveq1d", [tf[UIVk("K")]], "( ( U ` %s ) ` S ) = ( %s ` S )" % (I_, VIB("D", "T"))), vs], "( ( U ` %s ) ` S ) = %s" % (I_, CUS))
    # the empty families
    SHG = "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( %s ` k ) )" % (NN, NN, NN, B1, G1)
    GKX = "A. k e. %s ( %s ` k ) e. KEx" % (NN, G1)
    NMG = "A. k e. %s ( ( KNm ` ( %s ` k ) ) ` Y ) = 1o" % (NN, G1)
    TYB = TYKb("K", "H", "k")
    empt = {}
    for st in (SHG, GKX, NMG, TYB):
        body0 = st.replace(NN, "(/)")
        assert body0.startswith("A. ") and body0.split()[3] == "(/)"
        bi = c.st("syl", [nn0, p.st("!cong", [], "( %s = (/) -> ( %s <-> %s ) )" % (NN, st, body0))], "( %s <-> %s )" % (st, body0))
        empt[st] = c.st("mpbird", [c.st("a1i", [p.st("ral0", [], body0)], body0), bi], st)
    FD_ = "( LW ^m ( LW ^m _om ) )"
    facts = dict(tf)
    facts.update({"%s e. _V" % G1: gV, "%s e. %s" % (FI, FD_): fiD, "( ( U ` %s ) ` S ) = %s" % (I_, CUS): uis,
                  "%s e. _om" % NN: nNN, "%s e. KEx" % B1: bK, SPH: sph, "( %s KSp %s ) = %s" % (B1, NN, IC): spn, SHG: empt[SHG], GKX: empt[GKX], NMG: empt[NMG], TYB: empt[TYB]})
    M3H = dict(M3, R="H")
    Hs = tinst(KSPF_H, M3H)
    KSPC = tsub(KSPF_C, M3H)
    WH = tsub(Wq, {"V": "H"})
    assert KSPC == "( %s e. %s /\\ %s = ( %s ` %s ) )" % (WH, KXT(Aa, NN, "S", R0, "T"), KIg(B1, "H", "U"), FI, WH), KSPC[:300]
    miss = kasm.missing(c, Hs, facts)
    assert not miss, [m_[:200] for m_ in miss]
    sf = kasm.apply(p, c, "kmspfi", Hs, KSPC, facts)
    # no arguments: the argument valuation is the base
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    wX = c.st("simpld", [sf], "%s e. %s" % (WH, KXT(Aa, NN, "S", R0, "T")))
    X0 = KXT(Aa, "(/)", "S", R0, "T")
    WX = "%s e. %s" % (WH, KXT(Aa, NN, "S", R0, "T"))
    WH0 = WH.replace(NN, "(/)")
    assert WX.replace(NN, "(/)") == "%s e. %s" % (WH0, X0)
    wX0 = c.st("mpbid", [wX, c.st("syl", [nn0, p.st("!cong", [], "( %s = (/) -> ( %s <-> %s e. %s ) )" % (NN, WX, WH0, X0))], "( %s <-> %s e. %s )" % (WX, WH0, X0))], "%s e. %s" % (WH0, X0))
    x0 = c.st("syl2anc", [c.st("3jca", [sS, r0, sT], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)), tf["%s e. KEx" % Aa],
                          p.st("kxt0r", [], "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ %s e. KEx ) -> %s = { %s } )" % (D1, R0, D2, D3, Aa, X0, R0))], "%s = { %s }" % (X0, R0))
    w00 = c.st("syl", [c.st("eleqtrd", [wX0, x0], "%s e. { %s }" % (WH0, R0)), p.st("elsni", [], "( %s e. { %s } -> %s = %s )" % (WH0, R0, WH0, R0))], "%s = %s" % (WH0, R0))
    wh = c.st("syl", [nn0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (NN, WH, WH0))], "%s = %s" % (WH, WH0))
    w0 = c.st("eqtrd", [wh, w00], "%s = %s" % (WH, R0))
    # the former's body at the base
    MCYz = lambda z: MCY("D", "S", "T", z, TGK_)
    PR = "( ( KEv ` %s ) ` S ) = (/)" % "( 2nd ` ( ( KBd ` ( 1st ` ( 2nd ` ( ( 1st ` D ) ` (/) ) ) ) ) ` ( ( 1st ` ( 1st ` ( 2nd ` D ) ) ) +o ( 2nd ` ( 2nd ` ( ( 1st ` D ) ` (/) ) ) ) ) ) )"
    assert PR == PRs
    IFz = lambda z: "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRs, MCYz(z), MCYz(z))
    assert FI == "( z e. %s |-> %s )" % (D2, IFz("z"))
    ifV = p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % MCYz(R0)),
                        p.st("rabex", [p.st("fvex", [], "%s e. _V" % CO("D", "S", "T", MPAR("D", R0, TGK_)))], "%s e. _V" % MCYz(R0))], "%s e. _V" % IFz(R0))
    fv = c.st("syl", [r0, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> %s = %s )" % (R0, IFz("z"), IFz(R0))), p.st("eqid", [], "%s = %s" % (FI, FI)), ifV],
                               "( %s e. %s -> ( %s ` %s ) = %s )" % (R0, D2, FI, R0, IFz(R0)))], "( %s ` %s ) = %s" % (FI, R0, IFz(R0)))
    fv2 = c.st("eqtrd", [fv, c.st("iffalsed", [npr], "%s = %s" % (IFz(R0), MCYz(R0)))], "( %s ` %s ) = %s" % (FI, R0, MCYz(R0)))
    # the parameters are the base, and there are no index values
    zX = g(HZ2[0][1])
    ZX0 = KXT(CJ, "(/)", "S", R0, "U")
    zX0 = c.st("mpbid", [zX, c.st("syl", [vnp, p.st("!cong", [], "( %s = (/) -> ( Z e. %s <-> Z e. %s ) )" % (Pp, KXT(CJ, Pp, "S", R0, "U"), ZX0))],
                                   "( Z e. %s <-> Z e. %s )" % (KXT(CJ, Pp, "S", R0, "U"), ZX0))], "Z e. %s" % ZX0)
    zx0 = c.st("syl2anc", [c.st("3jca", [sS, r0, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), g("%s e. KEx" % CJ),
                           p.st("kxt0r", [], "( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx ) -> %s = { %s } )" % (D1, R0, D2, D3, CJ, ZX0, R0))], "%s = { %s }" % (ZX0, R0))
    zr = c.st("syl", [c.st("eleqtrd", [zX0, zx0], "Z e. { %s }" % R0), p.st("elsni", [], "( Z e. { %s } -> Z = %s )" % (R0, R0))], "Z = %s" % R0)
    PAR0 = MPAR("D", R0, TGK_)
    PAR1 = "( w e. _om |-> ( %s ` ( (/) +o w ) ) )" % R0
    PAR2 = "( w e. _om |-> ( %s ` w ) )" % R0
    assert PAR0 == "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (R0, Qq)
    pa1 = c.st("syl", [vnik, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (Qq, PAR0, PAR1))], "%s = %s" % (PAR0, PAR1))
    pa2 = p.st("mpteq2ia", [p.st("fveq2d", [p.st("nna0r", [], "( w e. _om -> ( (/) +o w ) = w )")], "( w e. _om -> ( %s ` ( (/) +o w ) ) = ( %s ` w ) )" % (R0, R0))], "%s = %s" % (PAR1, PAR2))
    rfn = p.st("ax-mp", [p.st("ax-mp", [p.st("kr0", [], "%s e. %s" % (R0, D2)), p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (R0, D2, R0))], "%s : _om --> LW" % R0),
                         p.st("ffn", [], "( %s : _om --> LW -> %s Fn _om )" % (R0, R0))], "%s Fn _om" % R0)
    pa3 = p.st("mpbi", [rfn, p.st("dffn5", [], "( %s Fn _om <-> %s = %s )" % (R0, R0, PAR2))], "%s = %s" % (R0, PAR2))
    par = c.st("eqtr4d", [c.st("eqtrd", [pa1, c.st("a1i", [pa2], "%s = %s" % (PAR1, PAR2))], "%s = %s" % (PAR0, PAR2)), c.st("a1i", [pa3], "%s = %s" % (R0, PAR2))], "%s = %s" % (PAR0, R0))
    parz = c.st("eqtr4d", [par, zr], "%s = Z" % PAR0)
    MC0 = MCYz(R0)
    MC1 = MC0.replace(PAR0, "Z")
    m1 = c.st("syl", [parz, p.st("!cong", [], "( %s = Z -> %s = %s )" % (PAR0, MC0, MC1))], "%s = %s" % (MC0, MC1))
    IX = "( i e. %s |-> ( %s ` i ) )" % (Qq, R0)
    IX0 = "( i e. (/) |-> ( %s ` i ) )" % R0
    assert MC1.count(IX) == 1 and MC1.replace(IX, "").count(Qq) == 0
    MC2 = MC1.replace(IX, IX0)
    m2 = c.st("syl", [vnik, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (Qq, MC1, MC2))], "%s = %s" % (MC1, MC2))
    MC3 = MC2.replace(IX0, "(/)")
    assert MC3 == REC0(TGK_), MC3[:300]
    m3 = c.st("a1i", [p.st("ax-mp", [p.st("mpt0", [], "%s = (/)" % IX0), p.st("!cong", [], "( %s = (/) -> %s = %s )" % (IX0, MC2, MC3))], "%s = %s" % (MC2, MC3))], "%s = %s" % (MC2, MC3))
    KB1, KDM = KIg(B1, "H", "U"), KIg(dmK("K"), "H", "U")
    k1 = c.st("syl", [b1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (B1, dmK("K"), KB1, KDM))], "%s = %s" % (KB1, KDM))
    k2 = c.st("eqtrd", [c.st("simprd", [sf], "%s = ( %s ` %s )" % (KB1, FI, WH)), c.st("fveq2d", [w0], "( %s ` %s ) = ( %s ` %s )" % (FI, WH, FI, R0))], "%s = ( %s ` %s )" % (KB1, FI, R0))
    k3 = c.st("eqtrd", [k2, fv2], "%s = %s" % (KB1, MC0))
    k4 = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [k3, m1], "%s = %s" % (KB1, MC1)), m2], "%s = %s" % (KB1, MC2)), m3], "%s = %s" % (KB1, MC3))
    c.st("eqtr3d", [k1, k4], KRECDOM_C)
    p.done()


if __name__ == "__main__":
    gen_krecdom()
    open("k68b.msrc", "w").write("\n".join(kh.L) + "\n")
