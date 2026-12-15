#!/usr/bin/env python3
"""Step 4c, M4 (k42, third part), ported from k28c: ` kmchild ` , the
children at a branch of a label of a mutual block: the pair of a recursive
position ` K ` and the tuple of values reached through its domain's binders
is a branch, the body of the value of the field's target former
` TGk ( K ) ` at those values is that former's value at the valuation of
the codomain's arguments, with the label's parameters, and the root the
branch asks is ` <. TGk ( K ) , idx >. ` .  The target's type, closedness,
value at ` U ` and freshness of its name are hypotheses at the target.
Writes k42c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k15d import KIg, LL
from k24a import KXT, SH, KSB, BDy, NY, KCU
from k24b import one_fd
from k40a import (mpr, DM, MUT as UT, MLB as LB, MRP as RP, MVQ as VQ, MBR as BR, MVY as VY, MCX as CX, MCXbody as CXbody, MFI, MVI, MPAR)
from k40b import UTD3
from k40c import G3, G3R, KLBEL_H, KVQXT_H, INNER, g3_at
from k40f import KVYXT_H, KVYXT_C, KFIBFD_H, KSPF_H, KSPF_C, Z0 as Z0J
from k24m import KPVPOS_H, KPVPOS_C
from k24n import xtsh2
from k42h import SPKb, TYKb, GK, BK, dmK, NYK, AGR, NMP, TGk, Ak, Qk, Ik, NNk, ICk, CLAk, UIVk

Dq = mpr("D")
Pp, Mm, Co, fo, NMS = Dq["P"], Dq["M"], Dq["C"], Dq["f"], Dq["NMS"]
TGK_ = TGk("K")
Aa, Qq, NN, I_, IC = Ak("K"), Qk("K"), NNk("K"), Ik("K"), ICk("K")
CLA, UIV = CLAk("K"), UIVk("K")


def FIb(D, S, T):
    return MFI(D, S, T, TGK_)


def VIB(D, T):
    return MVI(D, T, TGK_)


def PAR(D, z):
    return MPAR(D, z, TGK_)


CJ, fJ = Co("J"), fo("J")


BJ = "( ( KBd ` %s ) ` %s )" % (CJ, Pp)


RPJ = RP("D", "J")


UTt = UT("D", "T")


VQX = VQ("D", "S", "T", "Z", "X")


BL = lambda H, k: "( v e. _om |-> if ( ( v e. %s /\\ ( KSb ` <. %s , suc v >. ) e. %s ) , (/) , ( %s ` v ) ) )" % (k, k, RPJ, H)


SHQ = lambda k: SH(VQX, KSB(fJ, k))


N1 = NYK("K")


RB = lambda V, n, r: "( u e. _om |-> if ( u e. %s , ( %s ` u ) , ( %s ` ( KSb ` <. u , %s >. ) ) ) )" % (n, V, r, n)


RBq = RB("V", N1, BL("H", "K"))


B1 = BK("K")


G1 = GK("K")


FI = FIb("D", "S", "T")


M3 = {"A": Aa, "N": NN, "F": FI, "R": "V", "G": G1, "B": B1, "E": TGK_}


Wq = tsub(Z0J, M3)


BRX = "( %s \" { X } )" % BR("D", "S", "T", "Z")


BB = "<. K , ( V KTu %s ) >." % N1


PRB = "<. X , %s >." % BB


KIA = lambda x, r, t: KIg("( %s KAg %s )" % (B1, x), r, t)


HCOD = "A. x e. %s %s = %s" % (Qq, KIA("x", "V", "T"), KIA("x", RBq, UTt))


HA = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3), ("D e. _V", "J e. %s" % Mm, UTD3), (("%s e. KEx" % Aa, "%s e. _om" % Pp, "%s e. _om" % Qq), KPS(Aa, NN), (G3, G3R, CLA)))


HN = (UIV, ("Y e. ~P _om", AGR, "-. %s e. Y" % I_), (NMP, "%s e. _om" % Mm))


PF = "( %s +o %s )" % (Pp, fJ)


HZ = (("Z e. %s" % D2, "Z e. %s" % KXT(CJ, Pp, "S", R0, "U"), "X e. %s" % LB("D", "S", "T", "Z")), ("( 1st ` X ) = J", "%s e. KEx" % CJ, KPS(CJ, PF)),
      ("K e. %s" % RPJ, "H e. %s" % KXT(BJ, "K", "S", "Z", "U"), "%s = %s" % (BL("H", "K"), SHQ("K"))))


HQ = (("V e. %s" % KXT(dmK("K"), N1, "S", "H", "U"), "%s e. %s" % (RBq, KXT(dmK("K"), N1, "S", BL("H", "K"), UTt))), HCOD, (SPKb("K"), TYKb("K", "V")))


KCHILD_H = ((HA, HN), HZ, HQ)


CXB = CX("D", "S", "T", "Z", PRB)


X1 = "( 1st ` X )"


VQXT1 = "%s e. %s" % (VQX, KXT("( ( KBd ` %s ) ` %s )" % (Co(X1), Pp), fo(X1), "S", "Z", UTt))


KVQXT_CX = "( %s /\\ ( 2nd ` X ) = ( %s KTu %s ) )" % (VQXT1, VQX, fo(X1))


IXV = "<. %s , ( i e. %s |-> %s ) >. = %s" % (TGK_, Qq, KIA("i", "V", "T"), CXB)


KCHILD_C = "( %s e. %s /\\ ( %s e. %s /\\ %s = ( %s ` %s ) ) /\\ ( %s = Z /\\ <. %s , ( i e. %s |-> ( %s ` i ) ) >. = %s /\\ %s ) )" % (
    BB, BRX, Wq, KXT(Aa, NN, "S", R0, "T"), KIg(B1, "V", "U"), FI, Wq, PAR("D", Wq), TGK_, Qq, Wq, CXB, IXV)


def cg(p, c, lab, eq_lab, a, b, st):
    """from ( H -> st ) and ( H -> a = b ) get ( H -> st[a:=b] ) (a replaced as a string)"""
    st2 = st.replace(a, b)
    bi = c.st("syl", [eq_lab, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (a, b, st, st2))], "( %s <-> %s )" % (st, st2))
    return c.st("mpbid", [lab, bi], st2)


def gen_kmchild():
    p = P("kmchild", "The children at a branch of a label: a pair of a recursive position and the tuple of values reached through its domain's binders from a field valuation at ` U ` is a branch, and the former's body there is the former's value at the valuation of the codomain's arguments, with the label's parameters and the index values the branch asks.")
    c = Ctx(p, KCHILD_H)
    g = c.get
    sS, sT, sU = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3)
    sD, jM, ut = g("D e. _V"), g("J e. %s" % Mm), g(UTD3)
    sA, sP, sQ, kpa = g("%s e. KEx" % Aa), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g(KPS(Aa, NN))
    g3, g3r, clA = g(G3), g(G3R), g(CLA)
    uI, sY, agr, nI, nmp, sM = g(UIV), g("Y e. ~P _om"), g(AGR), g("-. %s e. Y" % I_), g(NMP), g("%s e. _om" % Mm)
    sZ, zX, xL, x1 = g("Z e. %s" % D2), g("Z e. %s" % KXT(CJ, Pp, "S", R0, "U")), g("X e. %s" % LB("D", "S", "T", "Z")), g("( 1st ` X ) = J")
    kR, gX, blq = g("K e. %s" % RPJ), g("H e. %s" % KXT(BJ, "K", "S", "Z", "U")), g("%s = %s" % (BL("H", "K"), SHQ("K")))
    qX, rbX, hcod, sp1, tyq = g("V e. %s" % KXT(dmK("K"), N1, "S", "H", "U")), g("%s e. %s" % (RBq, KXT(dmK("K"), N1, "S", BL("H", "K"), UTt))), g(HCOD), g(SPKb("K")), g(TYKb("K", "V"))
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    jV = c.st("elexd", [jM], "J e. _V")
    tV = c.st("elexd", [sT], "T e. _V")
    nNN = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    # the recursive position
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM("D", o, k), NY(DM("D", o, k)), KPS(DM("D", o, k), NY(DM("D", o, k)), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (RP("D", o), G3Rb(o, "k")), g3r, jM)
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
    qsh = xtsh2(p, c, dmK("K"), dK, "H", gD, N1, nY, kpd, "U", sU, "V", qX, kv="j")
    qD = c.st("simpld", [qsh], "V e. %s" % D2)
    qS = c.st("simprd", [qsh], "A. t e. _om ( V ` ( %s +o t ) ) = ( H ` t )" % N1)
    # RBq at the label's shifted valuation
    XTK = lambda r: KXT(dmK("K"), N1, "S", r, UTt)
    RBq2 = RB("V", N1, SHQ("K"))
    rbX2 = cg(p, c, rbX, blq, BL("H", "K"), SHQ("K"), "%s e. %s" % (RBq, XTK(BL("H", "K"))))
    hcod2 = cg(p, c, hcod, blq, BL("H", "K"), SHQ("K"), HCOD)
    # the label's valuation
    X1 = "( 1st ` X )"
    vq = kasm.apply(p, c, "kmvqxt", KVQXT_H, KVQXT_CX, {})
    vqX0 = c.st("simpld", [vq], VQXT1)
    vqX = cg(p, c, vqX0, x1, X1, "J", VQXT1)
    vsh = xtsh2(p, c, BJ, bK, "Z", sZ, fJ, fO, kpb, UTt, ut, VQX, vqX)
    vqD = c.st("simpld", [vsh], "%s e. %s" % (VQX, D2))
    sbk = c.st("syl2anc", [fO, kf, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (fJ, fJ, KSB(fJ, "K"), KSB(fJ, "K"), fJ))],
                "( %s e. _om /\\ ( K +o %s ) = %s )" % (KSB(fJ, "K"), KSB(fJ, "K"), fJ))
    sbo = c.st("simpld", [sbk], "%s e. _om" % KSB(fJ, "K"))
    SHw = "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (VQX, KSB(fJ, "K"))
    shw = c.st("syl2anc", [vqD, sbo, p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (VQX, D2, KSB(fJ, "K"), SHw, D2))], "%s e. %s" % (SHw, D2))
    shqD = c.st("eqeltrrid", [p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o v ) ) )" % (VQX, KSB(fJ, "K"), VQX, KSB(fJ, "K")))], "%s = %s" % (SHw, SHQ("K"))), shw],
                 "%s e. %s" % (SHQ("K"), D2))
    rsh = xtsh2(p, c, dmK("K"), dK, SHQ("K"), shqD, N1, nY, kpd, UTt, ut, RBq2, rbX2, kv="j")
    rbD = c.st("simpld", [rsh], "%s e. %s" % (RBq2, D2))
    # ------------------------------------------------------------ the branch
    ONE = "( h e. %s |-> 1o )" % D2
    oneD = one_fd(p, c)
    o1 = c.st("syl", [rbD, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> 1o = 1o )" % RBq2), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                 "( %s e. %s -> ( %s ` %s ) = 1o )" % (RBq2, D2, ONE, RBq2))], "( %s ` %s ) = 1o" % (ONE, RBq2))
    z1 = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), o1], "(/) e. ( %s ` %s )" % (ONE, RBq2))
    kpdk = c.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (dmK("K"), dmK("K")))],
                                              "( %s <-> %s )" % (KPS(dmK("K"), N1, "j"), KPS(dmK("K"), N1)))], KPS(dmK("K"), N1))
    CUe = lambda e, r: KCU(e, N1, ONE, "S", r, UTt)
    TUB = lambda e, r: "( %s -> A. z' e. %s ( (/) e. ( %s ` z' ) -> ( z' KTu %s ) e. %s ) )" % (KPS(e, N1), KXT(e, N1, "S", r, UTt), ONE, N1, CUe(e, r))
    ct = p.st("kcutu", [], "( %s e. _om -> ( ( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (N1, D1, UTt, D3, ONE, FD, D2, TUB("e", "r")))
    ct1 = c.st("sylc", [nY, c.st("jca", [c.st("jca", [sS, ut], "( S e. %s /\\ %s e. %s )" % (D1, UTt, D3)), oneD], "( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s )" % (D1, UTt, D3, ONE, FD)), ct],
                "A. e e. KEx A. r e. %s %s" % (D2, TUB("e", "r")))
    ct2 = c.st("sylc", [c.st("jca", [dK, shqD], "( %s e. KEx /\\ %s e. %s )" % (dmK("K"), SHQ("K"), D2)), ct1,
                        p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (dmK("K"), TUB("e", "r"), TUB(dmK("K"), "r"))),
                                        p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (SHQ("K"), TUB(dmK("K"), "r"), TUB(dmK("K"), SHQ("K"))))],
                             "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (dmK("K"), SHQ("K"), D2, D2, TUB("e", "r"), TUB(dmK("K"), SHQ("K"))))],
                TUB(dmK("K"), SHQ("K")))
    ct3 = c.st("mpd", [kpdk, ct2], "A. z' e. %s ( (/) e. ( %s ` z' ) -> ( z' KTu %s ) e. %s )" % (XTK(SHQ("K")), ONE, N1, CUe(dmK("K"), SHQ("K"))))
    ct4 = rsp_at(p, c, "z'", RBq2, XTK(SHQ("K")), lambda V: "( (/) e. ( %s ` %s ) -> ( %s KTu %s ) e. %s )" % (ONE, V, V, N1, CUe(dmK("K"), SHQ("K"))), ct3, rbX2)
    tuR = c.st("mpd", [z1, ct4], "( %s KTu %s ) e. %s" % (RBq2, N1, CUe(dmK("K"), SHQ("K"))))

    def agree(c2):
        ch = [c.H, c2.H]
        oN = c2.get("b e. %s" % N1)
        oo = c2.st("syl2anc", [oN, up(p, nY, "%s e. _om" % N1, ch), p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (N1, N1))], "b e. _om")
        IFo = lambda u: "if ( %s e. %s , ( V ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (u, N1, u, SHQ("K"), u, N1)
        f1 = c2.st("syl", [oo, p.st("fvmpt", [p.st("!cong", [], "( u = b -> %s = %s )" % (IFo("u"), IFo("b"))), p.st("eqid", [], "%s = %s" % (RBq2, RBq2)),
                                               p.st("ifex", [p.st("fvex", [], "( V ` b ) e. _V"), p.st("fvex", [], "( %s ` ( KSb ` <. b , %s >. ) ) e. _V" % (SHQ("K"), N1))], "%s e. _V" % IFo("b"))],
                                    "( b e. _om -> ( %s ` b ) = %s )" % (RBq2, IFo("b")))], "( %s ` b ) = %s" % (RBq2, IFo("b")))
        f2 = c2.st("iftrued", [oN], "%s = ( V ` b )" % IFo("b"))
        return c2.st("eqtr2d", [f1, f2], "( V ` b ) = ( %s ` b )" % RBq2)
    agl = ral_intro(p, c, "k", "b", N1, lambda k: "( V ` %s ) = ( %s ` %s )" % (k, RBq2, k), agree)
    qV, rV = c.st("elexd", [qD], "V e. _V"), c.st("elexd", [rbD], "%s e. _V" % RBq2)
    tueq = c.st("syl2anc", [c.st("jca", [c.st("jca", [qV, rV], "( V e. _V /\\ %s e. _V )" % RBq2), nY], "( ( V e. _V /\\ %s e. _V ) /\\ %s e. _om )" % (RBq2, N1)), agl,
                            p.st("ktueq", [], "( ( ( ( V e. _V /\\ %s e. _V ) /\\ %s e. _om ) /\\ A. k e. %s ( V ` k ) = ( %s ` k ) ) -> ( V KTu %s ) = ( %s KTu %s ) )" % (RBq2, N1, N1, RBq2, N1, RBq2, N1))],
                "( V KTu %s ) = ( %s KTu %s )" % (N1, RBq2, N1))
    tuQ = c.st("eqeltrd", [tueq, tuR], "( V KTu %s ) e. %s" % (N1, CUe(dmK("K"), SHQ("K"))))
    BIM = "( %s \" { X } ) = %s" % (BR("D", "S", "T", "Z"), INNER("X"))
    bim = kasm.apply(p, c, "kmbrim", KLBEL_H, BIM, {})
    bimJ = cg(p, c, bim, x1, X1, "J", BIM)
    INJ = INNER("X").replace(X1, "J")
    assert INJ.startswith("LamL k e. %s " % RPJ)
    BODYk = INJ[len("LamL k e. %s " % RPJ):]
    BODYK = BODYk.replace("( KBd ` ( ( KBd ` %s ) ` %s ) ) ` k )" % (CJ, Pp), "( KBd ` ( ( KBd ` %s ) ` %s ) ) ` K )" % (CJ, Pp)).replace(" , k >. ) +o v )", " , K >. ) +o v )")
    assert BODYK == CUe(dmK("K"), SHQ("K")), (BODYK[:300], CUe(dmK("K"), SHQ("K"))[:300])
    UXP = "U_ k e. %s ( { k } X. %s )" % (RPJ, BODYk)
    dl = p.st("df-laml", [], "%s = %s" % (INJ, UXP))
    op = p.st("opeliunxp2", [p.st("!cong", [], "( k = K -> %s = %s )" % (BODYk, BODYK))], "( %s e. %s <-> ( K e. %s /\\ ( V KTu %s ) e. %s ) )" % (BB, UXP, RPJ, N1, BODYK))
    inU = c.st("mpbird", [c.st("jca", [kR, tuQ], "( K e. %s /\\ ( V KTu %s ) e. %s )" % (RPJ, N1, BODYK)), c.st("a1i", [op], "( %s e. %s <-> ( K e. %s /\\ ( V KTu %s ) e. %s ) )" % (BB, UXP, RPJ, N1, BODYK))],
                   "%s e. %s" % (BB, UXP))
    inL = c.st("eleqtrrd", [inU, c.st("a1i", [dl], "%s = %s" % (INJ, UXP))], "%s e. %s" % (BB, INJ))
    bB = c.st("eleqtrrd", [inL, bimJ], "%s e. %s" % (BB, BRX))
    # ------------------------------------------------------------ kspfi
    cK, kpc = g("%s e. KEx" % CJ), g(KPS(CJ, PF))
    gV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % G1)], "%s e. _V" % G1)
    fiD = kasm.apply(p, c, "kmfibfd", tinst(KFIBFD_H, {"E": TGK_}), "%s e. %s" % (FI, FD), {})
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
    NMG = "A. k e. %s ( ( KNm ` ( %s ` k ) ) ` Y ) = 1o" % (NN, G1)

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
    nmg = ral_intro(p, c, "k", "c", NN, lambda k: "( ( KNm ` ( %s ` %s ) ) ` Y ) = 1o" % (G1, k), pnm)
    ty3 = c.st("sylib", [tyq, p.st("cbvralvw", [p.st("!cong", [], "( k' = k -> ( %s <-> %s ) )" % (TYKb("K", "V")[len("A. k' e. %s " % NN):], TYKb("K", "V", "k")[len("A. k e. %s " % NN):]))],
                                   "( %s <-> %s )" % (TYKb("K", "V"), TYKb("K", "V", "k")))], TYKb("K", "V", "k"))
    Hs = tinst(KSPF_H, M3)
    KSPC = tsub(KSPF_C, M3)
    facts = {"V e. %s" % D2: qD, "%s e. _V" % G1: gV, "%s e. %s" % (FI, FD): fiD, "( ( U ` %s ) ` S ) = %s" % (I_, CUS): uis,
             "%s e. _om" % NN: nNN, "%s e. KEx" % B1: bkK, SPH: sph, "( %s KSp %s ) = %s" % (B1, NN, IC): spn, SHG: shg, GKX: gkx, NMG: nmg, TYKb("K", "V", "k"): ty3}
    miss = kasm.missing(c, Hs, facts)
    assert not miss, miss
    sf = kasm.apply(p, c, "kmspfi", Hs, KSPC, facts)
    assert KSPC == "( %s e. %s /\\ %s = ( %s ` %s ) )" % (Wq, KXT(Aa, NN, "S", R0, "T"), KIg(B1, "V", "U"), FI, Wq), KSPC
    wX = c.st("simpld", [sf], "%s e. %s" % (Wq, KXT(Aa, NN, "S", R0, "T")))
    wB = c.st("simprd", [sf], "%s = ( %s ` %s )" % (KIg(B1, "V", "U"), FI, Wq))
    POSH = lambda cc, ch, C, Cl: kasm.apply(p, cc, "kpvpos", tinst(KPVPOS_H, {"R": "V", "N": NN, "G": G1, "B": B1, "C": C}), tsub(KPVPOS_C, {"R": "V", "N": NN, "G": G1, "B": B1, "C": C}),
                                         {"V e. %s" % D2: up(p, qD, "V e. %s" % D2, ch), "%s e. _om" % NN: up(p, nNN, "%s e. _om" % NN, ch), "%s e. _V" % G1: up(p, gV, "%s e. _V" % G1, ch),
                                          SHG: up(p, shg, SHG, ch), GKX: up(p, gkx, GKX, ch), "%s e. %s" % (C, NN): Cl})
    # ------------------------------------------------------------ index values
    qsN = c.st("syl2anc", [sQ, sP, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))
    HCOD2 = HCOD.replace(BL("H", "K"), SHQ("K"))

    def pidx(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        cQ = c2.get("c e. %s" % Qq)
        iN = c2.st("sseldd", [L(qsN, "%s C_ %s" % (Qq, NN)), cQ], "c e. %s" % NN)
        ps = POSH(c2, ch, "c", iN)
        hc = rsp_at(p, c2, "x", "c", Qq, lambda x: "%s = %s" % (KIA(x, "V", "T"), KIA(x, RBq2, UTt)), L(hcod2, HCOD2), cQ)
        return c2.st("eqtrd", [ps, hc], "( %s ` c ) = %s" % (Wq, KIA("c", RBq2, UTt)))
    c2i = Ctx(p, (c.t, "c e. %s" % Qq))
    pi = pidx(c2i)
    mix = p.st("mpteq2dva", [pi], "( %s -> ( c e. %s |-> ( %s ` c ) ) = ( c e. %s |-> %s ) )" % (c.H, Qq, Wq, Qq, KIA("c", RBq2, UTt)))
    cv1 = p.st("cbvmptv", [p.st("!cong", [], "( i = c -> ( %s ` i ) = ( %s ` c ) )" % (Wq, Wq))], "( i e. %s |-> ( %s ` i ) ) = ( c e. %s |-> ( %s ` c ) )" % (Qq, Wq, Qq, Wq))
    cv2 = p.st("cbvmptv", [p.st("!cong", [], "( i = c -> %s = %s )" % (KIA("i", RBq2, UTt), KIA("c", RBq2, UTt)))], "( i e. %s |-> %s ) = ( c e. %s |-> %s )" % (Qq, KIA("i", RBq2, UTt), Qq, KIA("c", RBq2, UTt)))
    mi = c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cv1], "( i e. %s |-> ( %s ` i ) ) = ( c e. %s |-> ( %s ` c ) )" % (Qq, Wq, Qq, Wq)), mix], "( i e. %s |-> ( %s ` i ) ) = ( c e. %s |-> %s )" % (Qq, Wq, Qq, KIA("c", RBq2, UTt))),
                         c.st("a1i", [cv2], "( i e. %s |-> %s ) = ( c e. %s |-> %s )" % (Qq, KIA("i", RBq2, UTt), Qq, KIA("c", RBq2, UTt)))], "( i e. %s |-> ( %s ` i ) ) = ( i e. %s |-> %s )" % (Qq, Wq, Qq, KIA("i", RBq2, UTt)))
    # the branch's valuation is RBq2
    xV = c.st("elexd", [xL], "X e. _V")
    kV = c.st("elexd", [kR], "K e. _V")
    tuV = c.st("a1i", [p.st("ovex", [], "( V KTu %s ) e. _V" % N1)], "( V KTu %s ) e. _V" % N1)
    b1 = c.st("syl2anc", [kV, tuV, p.st("op1stg", [], "( ( K e. _V /\\ ( V KTu %s ) e. _V ) -> ( 1st ` %s ) = K )" % (N1, BB))], "( 1st ` %s ) = K" % BB)
    b2 = c.st("syl2anc", [kV, tuV, p.st("op2ndg", [], "( ( K e. _V /\\ ( V KTu %s ) e. _V ) -> ( 2nd ` %s ) = ( V KTu %s ) )" % (N1, BB, N1))], "( 2nd ` %s ) = ( V KTu %s )" % (BB, N1))
    mY = {"Y": BB}
    VYC = tsub(KVYXT_C, mY)
    vy = kasm.apply(p, c, "kmvyxt", tinst(KVYXT_H, mY), VYC, {"%s e. %s" % (BB, BRX): bB})
    VYB = VY("D", "S", "T", "Z", PRB)
    XTy = KXT(DM("D", X1, "( 1st ` %s )" % BB), NY(DM("D", X1, "( 1st ` %s )" % BB)), "S", SH(VQX, KSB(fo(X1), "( 1st ` %s )" % BB)), UTt)
    NYy = NY(DM("D", X1, "( 1st ` %s )" % BB))
    vyX0 = c.st("simprld", [vy], "%s e. %s" % (VYB, XTy))
    vyT0 = c.st("simprrd", [vy], "( 2nd ` %s ) = ( %s KTu %s )" % (BB, VYB, NYy))
    vyX1 = cg(p, c, vyX0, x1, X1, "J", "%s e. %s" % (VYB, XTy))
    vyX = cg(p, c, vyX1, b1, "( 1st ` %s )" % BB, "K", "%s e. %s" % (VYB, XTy.replace(X1, "J")))
    vyT1 = cg(p, c, vyT0, x1, X1, "J", "( 2nd ` %s ) = ( %s KTu %s )" % (BB, VYB, NYy))
    vyT2 = cg(p, c, vyT1, b1, "( 1st ` %s )" % BB, "K", "( 2nd ` %s ) = ( %s KTu %s )" % (BB, VYB, NYy.replace(X1, "J")))
    vyT = c.st("eqtr3d", [b2, vyT2], "( V KTu %s ) = ( %s KTu %s )" % (N1, VYB, N1))
    tt = c.st("eqtr3d", [vyT, tueq], "( %s KTu %s ) = ( %s KTu %s )" % (VYB, N1, RBq2, N1))
    vyV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % VYB)], "%s e. _V" % VYB)
    ag2 = c.st("mpd", [tt, c.st("syl2anc", [c.st("jca", [vyV, rV], "( %s e. _V /\\ %s e. _V )" % (VYB, RBq2)), nY,
                                           p.st("ktuinj", [], "( ( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om ) -> ( ( %s KTu %s ) = ( %s KTu %s ) -> A. k e. %s ( %s ` k ) = ( %s ` k ) ) )" % (VYB, RBq2, N1, VYB, N1, RBq2, N1, N1, VYB, RBq2))],
                                   "( ( %s KTu %s ) = ( %s KTu %s ) -> A. k e. %s ( %s ` k ) = ( %s ` k ) )" % (VYB, N1, RBq2, N1, N1, VYB, RBq2))],
                 "A. k e. %s ( %s ` k ) = ( %s ` k )" % (N1, VYB, RBq2))
    ag3 = c.st("sylib", [ag2, p.st("cbvralvw", [p.st("!cong", [], "( k = a -> ( ( %s ` k ) = ( %s ` k ) <-> ( %s ` a ) = ( %s ` a ) ) )" % (VYB, RBq2, VYB, RBq2))],
                                   "( A. k e. %s ( %s ` k ) = ( %s ` k ) <-> A. a e. %s ( %s ` a ) = ( %s ` a ) )" % (N1, VYB, RBq2, N1, VYB, RBq2))], "A. a e. %s ( %s ` a ) = ( %s ` a )" % (N1, VYB, RBq2))
    XE = "( ( ( ( S e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s ) ) /\\ ( %s e. %s /\\ %s e. %s /\\ A. a e. %s ( %s ` a ) = ( %s ` a ) ) ) -> %s = %s )" % (
        D1, SHQ("K"), D2, UTt, D3, dmK("K"), dmK("K"), N1, KPS(dmK("K"), N1), KPS(dmK("K"), N1), VYB, XTK(SHQ("K")), RBq2, XTK(SHQ("K")), N1, VYB, RBq2, VYB, RBq2)
    vyr = c.st("syl2anc", [c.st("3jca", [c.st("3jca", [sS, shqD, ut], "( S e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, SHQ("K"), D2, UTt, D3)),
                                         c.st("3jca", [dK, dK, nY], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (dmK("K"), dmK("K"), N1)),
                                         c.st("jca", [kpdk, kpdk], "( %s /\\ %s )" % (KPS(dmK("K"), N1), KPS(dmK("K"), N1)))],
                               "( ( S e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s ) )" % (D1, SHQ("K"), D2, UTt, D3, dmK("K"), dmK("K"), N1, KPS(dmK("K"), N1), KPS(dmK("K"), N1))),
                          c.st("3jca", [vyX, rbX2, ag3], "( %s e. %s /\\ %s e. %s /\\ A. a e. %s ( %s ` a ) = ( %s ` a ) )" % (VYB, XTK(SHQ("K")), RBq2, XTK(SHQ("K")), N1, VYB, RBq2)),
                          p.st("kxteq", [], XE)], "%s = %s" % (VYB, RBq2))
    # KCx at the branch
    prV = c.st("a1i", [p.st("opex", [], "%s e. _V" % PRB)], "%s e. _V" % PRB)
    CXb = CXbody("D", "S", "T", "Z", PRB)
    cxv = c.st("syl", [c.st("jca", [c.st("jca", [sD, c.st("elexd", [sS], "S e. _V")], "( D e. _V /\\ S e. _V )"),
                                    c.st("3jca", [tV, c.st("elexd", [sZ], "Z e. _V"), prV], "( T e. _V /\\ Z e. _V /\\ %s e. _V )" % PRB)],
                         "( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) )" % PRB),
                       p.st("kmcxval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) ) -> %s = %s )" % (PRB, CXB, CXb))], "%s = %s" % (CXB, CXb))
    q1 = c.st("syl2anc", [xV, c.st("a1i", [p.st("opex", [], "%s e. _V" % BB)], "%s e. _V" % BB), p.st("op1stg", [], "( ( X e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = X )" % (BB, PRB))], "( 1st ` %s ) = X" % PRB)
    q2 = c.st("syl2anc", [xV, c.st("a1i", [p.st("opex", [], "%s e. _V" % BB)], "%s e. _V" % BB), p.st("op2ndg", [], "( ( X e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (BB, PRB, BB))], "( 2nd ` %s ) = %s" % (PRB, BB))
    CX1 = CXb.replace("( 1st ` %s )" % PRB, "X")
    CX2 = CX1.replace("( 2nd ` %s )" % PRB, BB)
    CX3 = CX2.replace(X1, "J")
    CX4 = CX3.replace("( 1st ` %s )" % BB, "K")
    CX5 = CX4.replace(VYB, RBq2)
    assert CX5 == "<. %s , ( i e. %s |-> %s ) >." % (TGK_, Qq, KIA("i", RBq2, UTt)), CX5[:300]
    e1 = c.st("syl", [q1, p.st("!cong", [], "( ( 1st ` %s ) = X -> %s = %s )" % (PRB, CXb, CX1))], "%s = %s" % (CXb, CX1))
    e2 = c.st("syl", [q2, p.st("!cong", [], "( ( 2nd ` %s ) = %s -> %s = %s )" % (PRB, BB, CX1, CX2))], "%s = %s" % (CX1, CX2))
    e3 = c.st("syl", [x1, p.st("!cong", [], "( %s = J -> %s = %s )" % (X1, CX2, CX3))], "%s = %s" % (CX2, CX3))
    e4 = c.st("syl", [b1, p.st("!cong", [], "( ( 1st ` %s ) = K -> %s = %s )" % (BB, CX3, CX4))], "%s = %s" % (CX3, CX4))
    e5 = c.st("syl", [vyr, p.st("!cong", [], "( %s = %s -> %s = %s )" % (VYB, RBq2, CX4, CX5))], "%s = %s" % (CX4, CX5))
    ce = cxv
    for lab_, rhs in ((e1, CX1), (e2, CX2), (e3, CX3), (e4, CX4), (e5, CX5)):
        ce = c.st("eqtrd", [ce, lab_], "%s = %s" % (CXB, rhs))
    mi2 = c.st("opeq2d", [mi], "<. %s , ( i e. %s |-> ( %s ` i ) ) >. = <. %s , ( i e. %s |-> %s ) >." % (TGK_, Qq, Wq, TGK_, Qq, KIA("i", RBq2, UTt)))
    idx = c.st("eqtr4d", [mi2, ce], "<. %s , ( i e. %s |-> ( %s ` i ) ) >. = %s" % (TGK_, Qq, Wq, CXB))
    # the same for the index arguments' values at V
    c2v = Ctx(p, (c.t, "c e. %s" % Qq))
    hcv = rsp_at(p, c2v, "x", "c", Qq, lambda x: "%s = %s" % (KIA(x, "V", "T"), KIA(x, RBq2, UTt)), up(p, hcod2, HCOD2, [c.H, c2v.H]), c2v.get("c e. %s" % Qq))
    mixv = p.st("mpteq2dva", [hcv], "( %s -> ( c e. %s |-> %s ) = ( c e. %s |-> %s ) )" % (c.H, Qq, KIA("c", "V", "T"), Qq, KIA("c", RBq2, UTt)))
    cv3 = p.st("cbvmptv", [p.st("!cong", [], "( i = c -> %s = %s )" % (KIA("i", "V", "T"), KIA("c", "V", "T")))], "( i e. %s |-> %s ) = ( c e. %s |-> %s )" % (Qq, KIA("i", "V", "T"), Qq, KIA("c", "V", "T")))
    miv = c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cv3], "( i e. %s |-> %s ) = ( c e. %s |-> %s )" % (Qq, KIA("i", "V", "T"), Qq, KIA("c", "V", "T"))), mixv], "( i e. %s |-> %s ) = ( c e. %s |-> %s )" % (Qq, KIA("i", "V", "T"), Qq, KIA("c", RBq2, UTt))),
                          c.st("a1i", [cv2], "( i e. %s |-> %s ) = ( c e. %s |-> %s )" % (Qq, KIA("i", RBq2, UTt), Qq, KIA("c", RBq2, UTt)))], "( i e. %s |-> %s ) = ( i e. %s |-> %s )" % (Qq, KIA("i", "V", "T"), Qq, KIA("i", RBq2, UTt)))
    miv2 = c.st("opeq2d", [miv], "<. %s , ( i e. %s |-> %s ) >. = <. %s , ( i e. %s |-> %s ) >." % (TGK_, Qq, KIA("i", "V", "T"), TGK_, Qq, KIA("i", RBq2, UTt)))
    idxv = c.st("eqtr4d", [miv2, ce], IXV)
    # ------------------------------------------------------------ the parameters of W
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
    c.st("3jca", [bB, c.st("jca", [wX, wB], "( %s e. %s /\\ %s = ( %s ` %s ) )" % (Wq, KXT(Aa, NN, "S", R0, "T"), KIg(B1, "V", "U"), FI, Wq)),
                  c.st("3jca", [pe, idx, idxv], "( %s = Z /\\ <. %s , ( i e. %s |-> ( %s ` i ) ) >. = %s /\\ %s )" % (PW, TGK_, Qq, Wq, CXB, IXV))], KCHILD_C)
    p.done()


if __name__ == "__main__":
    gen_kmchild()
    open("k42c.msrc", "w").write("\n".join(kh.L) + "\n")
