#!/usr/bin/env python3
"""v3 (k103, first part): the value of a recursive field's codomain with
the block's parameters.  kmspz: k42c's kmchild without the label and the
branch: at a valuation ` H ` of a constructor's first ` K ` fields reached
from the parameters' valuation ` Z ` , and a valuation ` V ` of the field's
binders reached from ` H ` , the codomain (the target former applied to the
parameters and the index arguments) has the value ` ( FI ` W ) ` at the
arguments' valuation ` W ` , which lies in the target former's binders and
whose parameters' part is ` Z ` (the parameter arguments are the bound
variables of the parameters, ` SPKb ` ).  This is the step of v1's
` krecdom ` (k68b) that needed no parameters; k103 generalizes k68-k69 on
it.  Writes k103a.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, KPS, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k15d import KIg
from k24a import KXT
from k24m import KPVPOS_H, KPVPOS_C
from k24n import xtsh2
from k40a import DM, MRP as RP, NY
from k40c import G3, G3R, g3_at
from k40f import KFIBFD_H, KSPF_H, KSPF_C
from k42h import SPKb, TYKb, AGR, NMP, dmK
from k40a import MCO as CO, MCY, MPAR
from k42h import NYK, target_facts
from k42d import PRs, XTh, XTy, TYKp
from k64a import V1
from k68b import VNIK, REC0
import kvar
from k42c import (HA, HN, Pp, Mm, NMS, TGK_, Aa, Qq, NN, I_, IC, UIV, PAR, CJ, fJ, BJ, RPJ, N1, B1, G1, FI, M3, Wq, PF, VIB)

V3JOIN = '''    # the fields valuation joined to the parameters' is Step 4c's binder valuation
    sP, r0 = g("%s e. _om" % Pp), c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    kpf = pj[KPS(CJ, PFJ)]
    kpp = c.st("mpd", [kpf, c.st("syl", [c.st("syl2anc", [sP, fO, p.st("nnaword1", [], "( ( %s e. _om /\\\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, PFJ))], "%s C_ %s" % (Pp, PFJ)),
                                        p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, PFJ, KPS(CJ, PFJ), KPS(CJ, Pp)))], "( %s -> %s )" % (KPS(CJ, PFJ), KPS(CJ, Pp)))], KPS(CJ, Pp))
    ZXP = "Z e. %s" % KXT(CJ, Pp, "S", R0, "U")
    B3 = "B e. %s" % KXT(CJ, PFJ, "S", R0, "U")
    JA1 = "( S e. %s /\\\\ %s e. %s /\\\\ U e. %s )" % (D1, R0, D2, D3)
    JA2 = "( %s e. KEx /\\\\ %s /\\\\ ( %s e. _om /\\\\ %s e. _om ) )" % (CJ, KPS(CJ, Pp), Pp, fJ)
    j12 = c.st("jca", [c.st("3jca", [sS, r0, sU], JA1), c.st("3jca", [cK, kpp, c.st("jca", [sP, fO], "( %s e. _om /\\\\ %s e. _om )" % (Pp, fJ))], JA2)], "( %s /\\\\ %s )" % (JA1, JA2))
    JH = "( ( ( %s /\\\\ %s ) /\\\\ ( %s /\\\\ %s ) ) -> %s )" % (JA1, JA2, ZXP, XTB, B3)
    b3 = c.st("syl2anc", [j12, c.st("jca", [pj[ZXP], bX], "( %s /\\\\ %s )" % (ZXP, XTB)), p.st("kxtjoin", [], JH)], B3)
'''
R68C = [
    ("from k13b import D1, D2, D3, up, trep, rw, eq_sub\n", "from k13b import D1, D2, D3, KPS, up, trep, rw, eq_sub\n", 1),
    ("from k42c import CJ, fJ, BJ, Pp, Mm\n", "from k42c import CJ, fJ, BJ, Pp, Mm, PF as PFJ\n", 1),
    ('KONT_H = (KTOIN_H, nest(EXTRA), (VNP, "-. %s e. N" % Os("J"), XTB))', 'KONT_H = (KTOIN_H, nest(EXTRA), ("-. %s e. N" % Os("J"), XTB))', 1),
    ('p = P("kontree", "v1: at a fields valuation of an auxiliary constructor of a block without parameters, a coherent tree of the constructor\'s former converts into the constructor\'s recorded value at the valuation\'s conversion.")',
     'p = P("kontreep", "v3: at a fields valuation ` B ` of an auxiliary constructor reached from the parameters\' valuation ` Z ` , a coherent tree of the constructor\'s former at ` Z ` converts into the constructor\'s recorded value at the valuation\'s conversion ( ` kontree ` with parameters).")', 1),
    ('    vnp, nOJ, bX, npr = g(VNP), g("-. %s e. N" % Os("J")), g(XTB), g("-. %s" % PRs)\n', '    nOJ, bX, npr = g("-. %s e. N" % Os("J")), g(XTB), g("-. %s" % PRs)\n', 1),
    ('        if l in need or l == "Z e. %s" % KXT(CJ, Pp, "S", R0, "U"):\n', '        if l in need or l == "Z e. %s" % KXT(CJ, Pp, "S", R0, "U") or l == KPS(CJ, PFJ):\n', 1),
    ([("    # no parameters: Z is the base, BJ is CJ, and the binders are the fields\n")], '    assert B3 == "B e. %s" % XTC, B3[:300]\n', V3JOIN),
]
K68C = kvar.variant("k68c", "k68cv", R68C)
del kh.L[:]

HZP = (("Z e. %s" % D2, "Z e. %s" % KXT(CJ, Pp, "S", R0, "U")), ("%s e. KEx" % CJ, KPS(CJ, PF)),
       ("K e. %s" % RPJ, "H e. %s" % KXT(BJ, "K", "S", "Z", "U"), "V e. %s" % KXT(dmK("K"), N1, "S", "H", "U")))
KMSPZ_H = ((HA, HN), HZP, (SPKb("K"), TYKb("K", "V")))
KMSPZ_C = "( ( %s e. %s /\\ %s = ( %s ` %s ) ) /\\ %s = Z )" % (Wq, KXT(Aa, NN, "S", R0, "T"), KIg(B1, "V", "U"), FI, Wq, PAR("D", Wq))


def kfield(p, c):
    """The recursive position ` K ` of constructor ` J ` and the valuation
    ` H ` of its earlier fields, reached from the parameters' valuation ` Z ` ."""
    g = c.get
    sU, sD, jM = g("U e. %s" % D3), g("D e. _V"), g("J e. %s" % Mm)
    sZ, kR, gX = g("Z e. %s" % D2), g("K e. %s" % RPJ), g("H e. %s" % KXT(BJ, "K", "S", "Z", "U"))
    fO, bK, kpb = g3_at(p, c, "J", jM, g(G3))
    jV = c.st("elexd", [jM], "J e. _V")
    # the recursive position
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM("D", o, k), NY(DM("D", o, k)), KPS(DM("D", o, k), NY(DM("D", o, k)), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (RP("D", o), G3Rb(o, "k")), g(G3R), jM)
    gK = rsp_at(p, c, "k", "K", RPJ, lambda k: G3Rb("J", k), gJ, kR)
    dK, nY, kpd = c.st("simp1d", [gK], "%s e. KEx" % dmK("K")), c.st("simp2d", [gK], "%s e. _om" % N1), c.st("simp3d", [gK], KPS(dmK("K"), N1, "j"))
    RPB = "{ k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ %s ) ) = 1o }" % (fJ, dmK("k"), NMS)
    rpv = c.st("syl2anc", [sD, jV, p.st("kmrpval", [], "( ( D e. _V /\\ J e. _V ) -> %s = %s )" % (RPJ, RPB))], "%s = %s" % (RPJ, RPB))
    rss = c.st("eqsstrd", [rpv, c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (RPB, fJ))], "%s C_ %s" % (RPB, fJ))], "%s C_ %s" % (RPJ, fJ))
    kf = c.st("sseldd", [rss, kR], "K e. %s" % fJ)
    kO = c.st("syl2anc", [kf, fO, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    kss = c.st("syl2anc", [c.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ), kf, p.st("ordelss", [], "( ( Ord %s /\\ K e. %s ) -> K C_ %s )" % (fJ, fJ, fJ))], "K C_ %s" % fJ)
    kpbK = c.st("mpd", [kpb, c.st("syl", [kss, p.st("ssralv", [], "( K C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "K")))], "( %s -> %s )" % (KPS(BJ, fJ), KPS(BJ, "K")))], KPS(BJ, "K"))
    # H and V are valuations with the expected shifts
    gsh = xtsh2(p, c, BJ, bK, "Z", sZ, "K", kO, kpbK, "U", sU, "H", gX)
    gD = c.st("simpld", [gsh], "H e. %s" % D2)
    gS = c.st("simprd", [gsh], "A. t e. _om ( H ` ( K +o t ) ) = ( Z ` t )")
    return fO, jV, gK, dK, nY, kpd, kO, gD, gS


def gen_kmspz():
    p = P("kmspz", "v3: the value of a recursive field's codomain (its target former applied to the parameters and the index arguments) at a valuation of the field's binders reached from a valuation of the earlier fields reached from the parameters' valuation ` Z ` is the target's body at the arguments' valuation, which lies in the target's binders and has ` Z ` as its parameters' part.")
    c = Ctx(p, KMSPZ_H)
    g = c.get
    sS, sT, sU = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3)
    sD = g("D e. _V")
    sP, sQ, kpa = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g(KPS(Aa, NN))
    uI, sY, agr, nmp = g(UIV), g("Y e. ~P _om"), g(AGR), g(NMP)
    zX = g("Z e. %s" % KXT(CJ, Pp, "S", R0, "U"))
    cK, kpc = g("%s e. KEx" % CJ), g(KPS(CJ, PF))
    qX = g("V e. %s" % KXT(dmK("K"), N1, "S", "H", "U"))
    sp1, tyq = g(SPKb("K")), g(TYKb("K", "V"))
    fO, jV, gK, dK, nY, kpd, kO, gD, gS = kfield(p, c)
    tV = c.st("elexd", [sT], "T e. _V")
    nNN = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    qsh = xtsh2(p, c, dmK("K"), dK, "H", gD, N1, nY, kpd, "U", sU, "V", qX, kv="j")
    qD = c.st("simpld", [qsh], "V e. %s" % D2)
    qS = c.st("simprd", [qsh], "A. t e. _om ( V ` ( %s +o t ) ) = ( H ` t )" % N1)
    # ------------------------------------------------------------ kmspfi at the codomain
    gV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % G1)], "%s e. _V" % G1)
    fiD = kasm.apply(p, c, "kmfibfd", tinst(KFIBFD_H, {"E": TGK_}), "%s e. %s" % (FI, "( LW ^m ( LW ^m _om ) )"), {})
    CUS = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (Aa, NN, FI, R0)
    tgV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % TGK_)], "%s e. _V" % TGK_)
    vs = c.st("syl3anc", [sS, sD, c.st("jca", [tV, tgV], "( T e. _V /\\ %s e. _V )" % TGK_), p.st("kmvibs", [], "( ( S e. %s /\\ D e. _V /\\ ( T e. _V /\\ %s e. _V ) ) -> ( %s ` S ) = %s )" % (D1, TGK_, VIB("D", "T"), CUS))], "( %s ` S ) = %s" % (VIB("D", "T"), CUS))
    uis = c.st("eqtrd", [c.st("fveq1d", [uI], "( ( U ` %s ) ` S ) = ( %s ` S )" % (I_, VIB("D", "T"))), vs], "( ( U ` %s ) ` S ) = %s" % (I_, CUS))
    SPH = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, B1)
    sph = c.st("simplld", [sp1], SPH)
    spn = c.st("simplrd", [sp1], "( %s KSp %s ) = %s" % (B1, NN, IC))
    SPP = "A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( ( %s +o K ) +o w ) >." % (Pp, B1, Qq, N1)
    spp = c.st("simprld", [sp1], SPP)
    NMB = "A. o e. %s ( ( KNm ` ( %s KAg o ) ) ` Y ) = 1o" % (NN, B1)
    nmb = c.st("simprrd", [sp1], NMB)
    SHG = "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( %s ` k ) )" % (NN, NN, NN, B1, G1)
    shg = c.st("syl", [nNN, p.st("kgsh", [], "( %s e. _om -> %s )" % (NN, SHG))], SHG)
    bkK = c.st("syl3anc", [dK, nY, kpd, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (dmK("K"), N1, KPS(dmK("K"), N1, "j"), B1))], "%s e. KEx" % B1)
    GKX = "A. k e. %s ( %s ` k ) e. KEx" % (NN, G1)
    gkx = c.st("syl3anc", [bkK, nNN, sph, p.st("kgkx", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (B1, NN, SPH, GKX))], GKX)

    def pnm(c2):
        ch = [c.H, c2.H]
        kN = c2.get("c e. %s" % NN)
        nN2 = up(p, nNN, "%s e. _om" % NN, ch)
        ko = c2.st("syl2anc", [kN, nN2, p.st("elnn", [], "( ( c e. %s /\\ %s e. _om ) -> c e. _om )" % (NN, NN))], "c e. _om")
        SBN = "( KSb ` <. %s , suc c >. )" % NN
        IT = lambda x: "( %s KAg ( KSb ` <. %s , suc %s >. ) )" % (B1, NN, x)
        gk = c2.st("syl", [ko, p.st("fvmpt", [p.st("!cong", [], "( c' = c -> %s = %s )" % (IT("c'"), IT("c"))), p.st("eqid", [], "%s = %s" % (G1, G1)), p.st("ovex", [], "%s e. _V" % IT("c"))],
                                        "( c e. _om -> ( %s ` c ) = %s )" % (G1, IT("c")))], "( %s ` c ) = %s" % (G1, IT("c")))
        sre = c2.st("syl2anc", [nN2, kN, p.st("ksbreg", [], "( ( %s e. _om /\\ c e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = c ) )" % (NN, NN, SBN, NN, NN, SBN))],
                    "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = c )" % (SBN, NN, NN, SBN))
        sN = c2.st("simpld", [sre], "%s e. %s" % (SBN, NN))
        nm = rsp_at(p, c2, "o", SBN, NN, lambda o: "( ( KNm ` ( %s KAg %s ) ) ` Y ) = 1o" % (B1, o), up(p, nmb, NMB, ch), sN)
        return c2.st("eqtrd", [c2.st("fveq1d", [c2.st("fveq2d", [gk], "( KNm ` ( %s ` c ) ) = ( KNm ` %s )" % (G1, IT("c")))], "( ( KNm ` ( %s ` c ) ) ` Y ) = ( ( KNm ` %s ) ` Y )" % (G1, IT("c"))), nm],
                       "( ( KNm ` ( %s ` c ) ) ` Y ) = 1o" % G1)
    NMG = "A. k e. %s ( ( KNm ` ( %s ` k ) ) ` Y ) = 1o" % (NN, G1)
    nmg = ral_intro(p, c, "k", "c", NN, lambda k: "( ( KNm ` ( %s ` %s ) ) ` Y ) = 1o" % (G1, k), pnm)
    ty3 = c.st("sylib", [tyq, p.st("cbvralvw", [p.st("!cong", [], "( k' = k -> ( %s <-> %s ) )" % (TYKb("K", "V")[len("A. k' e. %s " % NN):], TYKb("K", "V", "k")[len("A. k e. %s " % NN):]))],
                                   "( %s <-> %s )" % (TYKb("K", "V"), TYKb("K", "V", "k")))], TYKb("K", "V", "k"))
    Hs = tinst(KSPF_H, M3)
    KSPC = tsub(KSPF_C, M3)
    facts = {"V e. %s" % D2: qD, "%s e. _V" % G1: gV, "%s e. %s" % (FI, "( LW ^m ( LW ^m _om ) )"): fiD, "( ( U ` %s ) ` S ) = %s" % (I_, CUS): uis,
             "%s e. _om" % NN: nNN, "%s e. KEx" % B1: bkK, SPH: sph, "( %s KSp %s ) = %s" % (B1, NN, IC): spn, SHG: shg, GKX: gkx, NMG: nmg, TYKb("K", "V", "k"): ty3}
    miss = kasm.missing(c, Hs, facts)
    assert not miss, miss
    sf = kasm.apply(p, c, "kmspfi", Hs, KSPC, facts)
    assert KSPC == "( %s e. %s /\\ %s = ( %s ` %s ) )" % (Wq, KXT(Aa, NN, "S", R0, "T"), KIg(B1, "V", "U"), FI, Wq), KSPC
    wX = c.st("simpld", [sf], "%s e. %s" % (Wq, KXT(Aa, NN, "S", R0, "T")))
    POSH = lambda cc, ch, C, Cl: kasm.apply(p, cc, "kpvpos", tinst(KPVPOS_H, {"R": "V", "N": NN, "G": G1, "B": B1, "C": C}), tsub(KPVPOS_C, {"R": "V", "N": NN, "G": G1, "B": B1, "C": C}),
                                         {"V e. %s" % D2: up(p, qD, "V e. %s" % D2, ch), "%s e. _om" % NN: up(p, nNN, "%s e. _om" % NN, ch), "%s e. _V" % G1: up(p, gV, "%s e. _V" % G1, ch),
                                          SHG: up(p, shg, SHG, ch), GKX: up(p, gkx, GKX, ch), "%s e. %s" % (C, NN): Cl})
    # ------------------------------------------------------------ the parameters of W ( k42c's kmchild )
    HP = "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ %s e. %s )" % (D1, R0, D2, D3, Aa, KPS(Aa, NN), Pp, Qq, Wq, KXT(Aa, NN, "S", R0, "T"))
    hp = kasm.build(p, c, (((("S e. %s" % D1, "%s e. %s" % (R0, D2), "T e. %s" % D3)), (("%s e. KEx" % Aa, KPS(Aa, NN)), ("%s e. _om" % Pp, "%s e. _om" % Qq))), "%s e. %s" % (Wq, KXT(Aa, NN, "S", R0, "T"))),
                    {"%s e. %s" % (R0, D2): r0, "%s e. %s" % (Wq, KXT(Aa, NN, "S", R0, "T")): wX})
    PW = PAR("D", Wq)
    pwX = c.st("syl", [hp, p.st("kparxt", [], "( %s -> %s e. %s )" % (HP, PW, KXT(Aa, Pp, "S", R0, "T")))], "%s e. %s" % (PW, KXT(Aa, Pp, "S", R0, "T")))
    kpcP = c.st("mpd", [kpc, c.st("syl", [c.st("syl2anc", [sP, fO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, PF))], "%s C_ %s" % (Pp, PF)),
                                         p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, PF, KPS(CJ, PF), KPS(CJ, Pp)))], "( %s -> %s )" % (KPS(CJ, PF), KPS(CJ, Pp)))], KPS(CJ, Pp))
    kpaP = c.st("mpd", [kpa, c.st("syl", [c.st("syl2anc", [sP, sQ, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN)),
                                         p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NN, KPS(Aa, NN), KPS(Aa, Pp)))], "( %s -> %s )" % (KPS(Aa, NN), KPS(Aa, Pp)))], KPS(Aa, Pp))
    XN = "( ( ( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) ) -> %s = %s )" % (
        D1, R0, D2, D3, D3, CJ, Pp, KPS(CJ, Pp), AGR, NMP, KXT(CJ, Pp, "S", R0, "T"), KXT(CJ, Pp, "S", R0, "U"))
    xn = c.st("syl2anc", [c.st("jca", [c.st("jca", [sS, r0], "( S e. %s /\\ %s e. %s )" % (D1, R0, D2)), c.st("jca", [sT, sU], "( T e. %s /\\ U e. %s )" % (D3, D3))],
                                     "( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (D1, R0, D2, D3, D3)),
                          c.st("jca", [c.st("3jca", [cK, sP, kpcP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, Pp, KPS(CJ, Pp))), c.st("3jca", [sY, agr, nmp], "( Y e. ~P _om /\\ %s /\\ %s )" % (AGR, NMP))],
                                "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) )" % (CJ, Pp, KPS(CJ, Pp), AGR, NMP)), p.st("kxtnm", [], XN)],
              "%s = %s" % (KXT(CJ, Pp, "S", R0, "T"), KXT(CJ, Pp, "S", R0, "U")))
    zT = c.st("eleqtrrd", [zX, xn], "Z e. %s" % KXT(CJ, Pp, "S", R0, "T"))

    def ppar(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        dP = c2.get("d e. %s" % Pp)
        sP2, sQ2 = L(sP, "%s e. _om" % Pp), L(sQ, "%s e. _om" % Qq)
        do = c2.st("syl2anc", [dP, sP2, p.st("elnn", [], "( ( d e. %s /\\ %s e. _om ) -> d e. _om )" % (Pp, Pp))], "d e. _om")
        r = c2.st("syl", [do, p.st("fvmpt", [p.st("!cong", [], "( w = d -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o d ) ) )" % (Wq, Qq, Wq, Qq)), p.st("eqid", [], "%s = %s" % (PW, PW)), p.st("fvex", [], "( %s ` ( %s +o d ) ) e. _V" % (Wq, Qq))],
                                         "( d e. _om -> ( %s ` d ) = ( %s ` ( %s +o d ) ) )" % (PW, Wq, Qq))], "( %s ` d ) = ( %s ` ( %s +o d ) )" % (PW, Wq, Qq))
        qd1 = c2.st("mpd", [dP, c2.st("syl2anc", [sP2, sQ2, p.st("nnaordi", [], "( ( %s e. _om /\\ %s e. _om ) -> ( d e. %s -> ( %s +o d ) e. ( %s +o %s ) ) )" % (Pp, Qq, Pp, Qq, Qq, Pp))],
                                         "( d e. %s -> ( %s +o d ) e. ( %s +o %s ) )" % (Pp, Qq, Qq, Pp))], "( %s +o d ) e. ( %s +o %s )" % (Qq, Qq, Pp))
        qd = c2.st("eleqtrd", [qd1, c2.st("syl2anc", [sQ2, sP2, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = %s )" % (Qq, Pp, Qq, Pp, NN))], "( %s +o %s ) = %s" % (Qq, Pp, NN))], "( %s +o d ) e. %s" % (Qq, NN))
        QD = "( %s +o d )" % Qq
        ps = POSH(c2, ch, QD, qd)
        sh = rsp_at(p, c2, "w", "d", Pp, lambda w: "( %s KAg ( %s +o %s ) ) = <. (/) , ( ( %s +o K ) +o %s ) >." % (B1, Qq, w, N1, w), L(spp, SPP), dP)
        NKD = "( ( %s +o K ) +o d )" % N1
        KIA = lambda x, r, t: KIg("( %s KAg %s )" % (B1, x), r, t)
        kb1 = c2.st("fveq1d", [c2.st("fveq2d", [sh], "( KI ` ( %s KAg %s ) ) = ( KI ` <. (/) , %s >. )" % (B1, QD, NKD))], "%s = %s" % (KIA(QD, "V", "T"), KIg("<. (/) , %s >." % NKD, "V", "T")))
        kb2 = c2.st("syl", [c2.st("3jca", [L(sS, "S e. %s" % D1), L(qD, "V e. %s" % D2), L(sT, "T e. %s" % D3)], "( S e. %s /\\ V e. %s /\\ T e. %s )" % (D1, D2, D3)),
                            p.st("kibt", [p.st("ovex", [], "%s e. _V" % NKD)], "( ( S e. %s /\\ V e. %s /\\ T e. %s ) -> %s = ( V ` %s ) )" % (D1, D2, D3, KIg("<. (/) , %s >." % NKD, "V", "T"), NKD))],
                    "%s = ( V ` %s )" % (KIg("<. (/) , %s >." % NKD, "V", "T"), NKD))
        ko, nY2 = L(kO, "K e. _om"), L(nY, "%s e. _om" % N1)
        KD = "( K +o d )"
        as1 = c2.st("syl3anc", [nY2, ko, do, p.st("nnaass", [], "( ( %s e. _om /\\ K e. _om /\\ d e. _om ) -> %s = ( %s +o %s ) )" % (N1, NKD, N1, KD))], "%s = ( %s +o %s )" % (NKD, N1, KD))
        kdo = c2.st("syl2anc", [ko, do, p.st("nnacl", [], "( ( K e. _om /\\ d e. _om ) -> %s e. _om )" % KD)], "%s e. _om" % KD)
        v1 = c2.st("fveq2d", [as1], "( V ` %s ) = ( V ` ( %s +o %s ) )" % (NKD, N1, KD))
        vv = rsp_at(p, c2, "t", KD, "_om", lambda t: "( V ` ( %s +o %s ) ) = ( H ` %s )" % (N1, t, t), L(qS, "A. t e. _om ( V ` ( %s +o t ) ) = ( H ` t )" % N1), kdo)
        gg = rsp_at(p, c2, "t", "d", "_om", lambda t: "( H ` ( K +o %s ) ) = ( Z ` %s )" % (t, t), L(gS, "A. t e. _om ( H ` ( K +o t ) ) = ( Z ` t )"), do)
        chain = r
        for lab_, rhs in ((ps, KIA(QD, "V", "T")), (kb1, KIg("<. (/) , %s >." % NKD, "V", "T")), (kb2, "( V ` %s )" % NKD), (v1, "( V ` ( %s +o %s ) )" % (N1, KD)), (vv, "( H ` %s )" % KD), (gg, "( Z ` d )")):
            chain = c2.st("eqtrd", [chain, lab_], "( %s ` d ) = %s" % (PW, rhs))
        return chain
    pa = ral_intro(p, c, "a", "d", Pp, lambda a: "( %s ` %s ) = ( Z ` %s )" % (PW, a, a), ppar)
    XH = ((("S e. %s" % D1, "%s e. %s" % (R0, D2), "T e. %s" % D3), ("%s e. KEx" % Aa, "%s e. KEx" % CJ, "%s e. _om" % Pp), (KPS(Aa, Pp), KPS(CJ, Pp))),
          ("%s e. %s" % (PW, KXT(Aa, Pp, "S", R0, "T")), "Z e. %s" % KXT(CJ, Pp, "S", R0, "T"), "A. a e. %s ( %s ` a ) = ( Z ` a )" % (Pp, PW)))
    pe = kasm.apply(p, c, "kxteq", XH, "%s = Z" % PW, {"%s e. %s" % (R0, D2): r0, KPS(CJ, Pp): kpcP, KPS(Aa, Pp): kpaP, "%s e. %s" % (PW, KXT(Aa, Pp, "S", R0, "T")): pwX,
                                                       "Z e. %s" % KXT(CJ, Pp, "S", R0, "T"): zT, "A. a e. %s ( %s ` a ) = ( Z ` a )" % (Pp, PW): pa})
    c.st("jca", [sf, pe], KMSPZ_C)
    p.done()



# ------------------------------------------------------------------ krecdomp
TYH = lambda k, h: "A. y' e. %s %s" % (XTy(k, h), TYKb(k, "y'"))
KRECDOMP_H = ((HA, HN), (HZP[0], HZP[1], HZP[2][:2]), ((SPKb("K"), TYH("K", "H")), (V1, VNIK, "-. %s" % PRs)))
KRECDOMP_C = "%s = %s" % (KIg(dmK("K"), "H", "U"), REC0(TGK_))


def gen_krecdomp():
    p = P("krecdomp", "v3: the domain of a recursive field without binders at ` U ` , when its target former has no indices, at a valuation ` H ` of the earlier fields reached from the parameters' valuation ` Z ` , is the set of coherent trees of the target former at ` Z ` ( ` krecdom ` with parameters).")
    c = Ctx(p, KRECDOMP_H)
    g = c.get
    sS, sT, sU = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3)
    kR, vnik, npr = g("K e. %s" % RPJ), g(VNIK), g("-. %s" % PRs)
    sA, sP, sQ, kpa = g("%s e. KEx" % Aa), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g(KPS(Aa, NN))
    fO, jV, gK, dK, nY, kpd, kO, gD, gS = kfield(p, c)
    nNN = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    # no binders: H is the binders' valuation
    assert N1 == NYK("K")
    ny0 = rsp_at(p, c, "k", "K", RPJ, lambda k: "%s = (/)" % NYK(k), g(V1), kR)
    X0 = KXT(dmK("K"), "(/)", "S", "H", "U")
    x0 = c.st("syl2anc", [c.st("3jca", [sS, gD, sU], "( S e. %s /\\ H e. %s /\\ U e. %s )" % (D1, D2, D3)), dK,
                          p.st("kxt0r", [], "( ( ( S e. %s /\\ H e. %s /\\ U e. %s ) /\\ %s e. KEx ) -> %s = { H } )" % (D1, D2, D3, dmK("K"), X0))], "%s = { H }" % X0)
    hsn = c.st("syl", [gD, p.st("snidg", [], "( H e. %s -> H e. { H } )" % D2)], "H e. { H }")
    hX0 = c.st("eleqtrrd", [hsn, x0], "H e. %s" % X0)
    XN = "H e. %s" % KXT(dmK("K"), N1, "S", "H", "U")
    hX = c.st("mpbird", [hX0, c.st("syl", [ny0, p.st("!cong", [], "( %s = (/) -> ( %s <-> H e. %s ) )" % (N1, XN, X0))], "( %s <-> H e. %s )" % (XN, X0))], XN)
    assert XN == "H e. %s" % XTy("K", "H")
    ty = rsp_at(p, c, "y'", "H", XTy("K", "H"), lambda y: TYKb("K", y), g(TYH("K", "H")), hX)
    # kmspz with the binders' valuation H
    MV = {"V": "H"}
    Hs = tinst(KMSPZ_H, MV)
    SC = tsub(KMSPZ_C, MV)
    WH = tsub(Wq, MV)
    PW = PAR("D", WH)
    KB1 = KIg(B1, "H", "U")
    A1 = "( %s e. %s /\\ %s = ( %s ` %s ) )" % (WH, KXT(Aa, NN, "S", R0, "T"), KB1, FI, WH)
    assert SC == "( %s /\\ %s = Z )" % (A1, PW), SC[:200]
    facts = {XN: hX, TYKb("K", "H"): ty}
    miss = kasm.missing(c, Hs, facts)
    assert not miss, [m_[:200] for m_ in miss]
    sf = kasm.apply(p, c, "kmspz", Hs, SC, facts)
    a1 = c.st("simpld", [sf], A1)
    pz = c.st("simprd", [sf], "%s = Z" % PW)
    wX = c.st("simpld", [a1], "%s e. %s" % (WH, KXT(Aa, NN, "S", R0, "T")))
    kb = c.st("simprd", [a1], "%s = ( %s ` %s )" % (KB1, FI, WH))
    wD = c.st("simpld", [xtsh2(p, c, Aa, sA, R0, r0, NN, nNN, kpa, "T", sT, WH, wX)], "%s e. %s" % (WH, D2))
    # the target former's body at W
    MCYz = lambda z: MCY("D", "S", "T", z, TGK_)
    IFz = lambda z: "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRs, MCYz(z), MCYz(z))
    assert FI == "( z e. %s |-> %s )" % (D2, IFz("z"))
    PAR0 = MPAR("D", WH, TGK_)
    assert PAR0 == PW
    ifV = p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % MCYz(WH)),
                        p.st("rabex", [p.st("fvex", [], "%s e. _V" % CO("D", "S", "T", PAR0))], "%s e. _V" % MCYz(WH))], "%s e. _V" % IFz(WH))
    fv = c.st("syl", [wD, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> %s = %s )" % (WH, IFz("z"), IFz(WH))), p.st("eqid", [], "%s = %s" % (FI, FI)), ifV],
                               "( %s e. %s -> ( %s ` %s ) = %s )" % (WH, D2, FI, WH, IFz(WH)))], "( %s ` %s ) = %s" % (FI, WH, IFz(WH)))
    MC0 = MCYz(WH)
    fv2 = c.st("eqtrd", [fv, c.st("iffalsed", [npr], "%s = %s" % (IFz(WH), MC0))], "( %s ` %s ) = %s" % (FI, WH, MC0))
    # the parameters' part is Z , and there are no index values
    assert MC0.count(PAR0) == 2
    MC1 = MC0.replace(PAR0, "Z")
    m1 = c.st("syl", [pz, p.st("!cong", [], "( %s = Z -> %s = %s )" % (PAR0, MC0, MC1))], "%s = %s" % (MC0, MC1))
    IX = "( i e. %s |-> ( %s ` i ) )" % (Qq, WH)
    IX0 = "( i e. (/) |-> ( %s ` i ) )" % WH
    assert MC1.count(IX) == 1
    ixe = c.st("eqtrd", [c.st("syl", [vnik, p.st("mpteq1", [], "( %s = (/) -> %s = %s )" % (Qq, IX, IX0))], "%s = %s" % (IX, IX0)),
                         c.st("a1i", [p.st("mpt0", [], "%s = (/)" % IX0)], "%s = (/)" % IX0)], "%s = (/)" % IX)
    MC3 = MC1.replace(IX, "(/)")
    assert MC3 == REC0(TGK_), MC3[:300]
    m3 = c.st("syl", [ixe, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (IX, MC1, MC3))], "%s = %s" % (MC1, MC3))
    # the field's type is its body
    B10 = "( ( KBd ` %s ) ` (/) )" % dmK("K")
    b1 = c.st("eqtrd", [c.st("fveq2d", [ny0], "%s = %s" % (B1, B10)), c.st("syl", [dK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (dmK("K"), B10, dmK("K")))], "%s = %s" % (B10, dmK("K")))],
               "%s = %s" % (B1, dmK("K")))
    KDM = KIg(dmK("K"), "H", "U")
    k1 = c.st("syl", [b1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (B1, dmK("K"), KB1, KDM))], "%s = %s" % (KB1, KDM))
    k2 = c.st("eqtrd", [kb, fv2], "%s = %s" % (KB1, MC0))
    k3 = c.st("eqtrd", [c.st("eqtrd", [k2, m1], "%s = %s" % (KB1, MC1)), m3], "%s = %s" % (KB1, MC3))
    c.st("eqtr3d", [k1, k3], KRECDOMP_C)
    p.done()



class PJCtx:
    """a context whose get also finds the per-constructor facts at J in pj"""
    def __init__(self, c, pj):
        self.c, self.pj = c, pj

    def get(self, x):
        return self.pj[x] if x in self.pj else self.c.get(x)

    def __getattr__(self, a):
        return getattr(self.c, a)


def krecdomp_at(p, c, pj, K, kR, H, hX, fr, hv):
    """( c.H -> krecdomp's conclusion at the field K and the earlier values H of constructor J ) , from the
    per-constructor facts pj at J ( k69b's pj_at ), kR : K e. RPJ , hX : H e. XTh ( K , U ) and further facts fr ;
    through the fresh set variable hv for H , since krecdomp has $d H with its bound variables"""
    SPA = "A. k e. %s %s" % (RPJ, SPKb("k"))
    base = dict(pj)
    base.update(fr)
    base.update(target_facts(p, PJCtx(c, pj), K, kR))
    base[SPKb(K)] = rsp_at(p, c, "k", K, RPJ, SPKb, pj[SPA], kR)
    TYB = lambda k: "A. h e. %s %s" % (XTh(k, "U"), TYH(k, "h"))
    assert "A. k e. %s %s" % (RPJ, TYB("k")) == TYKp
    tk = rsp_at(p, c, "k", K, RPJ, TYB, pj[TYKp], kR)
    KRC = lambda h: tinst(KRECDOMP_C, {"K": K, "H": h})
    XH = lambda h: "%s e. %s" % (h, XTh(K, "U"))

    def inner(cv):
        ch = [c.H, cv.H]
        f2 = dict((k_, up(p, v_, k_, ch)) for k_, v_ in base.items())
        hX2 = cv.get(XH(hv))
        f2[XH(hv)] = hX2
        f2[TYH(K, hv)] = rsp_at(p, cv, "h", hv, XTh(K, "U"), lambda h: TYH(K, h), up(p, tk, TYB(K), ch), hX2)
        KRH = tinst(KRECDOMP_H, {"K": K, "H": hv})
        miss = kasm.missing(cv, KRH, f2)
        assert not miss, [m_[:200] for m_ in miss]
        return kasm.apply(p, cv, "krecdomp", KRH, KRC(hv), f2)
    allk = ral_intro(p, c, hv, hv, XTh(K, "U"), KRC, inner)
    return rsp_at(p, c, hv, H, XTh(K, "U"), KRC, allk, hX)


# ------------------------------------------------------------------ kontreep
def gen_kontreep():
    K68C.gen_kontree()


if __name__ == "__main__":
    gen_kmspz()
    gen_krecdomp()
    gen_kontreep()
    open("k103a.msrc", "w").write("\n".join(kh.L) + "\n")
