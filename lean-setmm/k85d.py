#!/usr/bin/env python3
"""Step 4d (k85, fourth part): krvr, the restored model ` V ` at the
recursor's name of former ` t1 ` : the value of ` T' ` there (the name is
not a template name), ` kgt ` 's restored value ` KCUR ` at the first stage's
constant values ` V1 = TT ( M' , T1 ) ` , which equals ` KCUR ` at ` V ` since
the recursor type mentions no recursor names and ` V1 ` , ` V ` agree off
them (` kttag ` , ` kcunm ` ).  This is the value part of krmall0's per-level
leaf 36.  Writes k85d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, KPS, up, rw, eq_sub
from k13c import ral_intro, rsp_at
from k15b import R0
from k20a import NMS
from k41h import NF, Mm, Ks, Os, Ie
from k71b import TT
from k72a import RT, NS, NFM
from k74a import B0
from k82a import VRT, KCURt, V1X
from k82b import H_DR, H_NR, G_R, YR1
from k82c import TTp, H_MD, H_RF, H_85, DXb
from k85b import KTTAG_H, KTTAG_C
from kalpha import alpha
del kh.L[:]

FD = "( LW ^m %s )" % D2
om = lambda x: "%s e. _om" % x
RR = "( R ` t1 )"
RT1 = tinst(RT, {"E": "t1"})
NMR = "A. k e. dom M' ( ( KNm ` ( M' ` k ) ) ` %s ) = 1o" % YR1
AGT = "A. o e. %s ( T' ` o ) = ( T1 ` o )" % YR1
LQ = "( L\" ` s ) = L'"
KRVR_H = ((("V = %s" % TTp, H_MD), (H_RF, H_DR), (G_R, H_NR, "t1 e. %s" % NF)),
          (("s e. %s" % D1, LQ, "V e. %s" % D3), (H_85, NMR), ("T1 e. %s" % D3, "T' e. %s" % D3, AGT)),
          (("%s e. KEx" % RT1, KPS(RT1, NS), NMS(RT1, NS, YR1)), (om(NF), om(Mm))))
K0 = KCURt("t1")
K1 = K0.replace('( ( L" ` s ) ` t1 )', "( L' ` t1 )")
assert K0.count('( ( L" ` s ) ` t1 )') > 0 and '( L" ` s )' not in K1
PRE1 = "( ( KCu ` %s ) ` <. %s , <. " % (RT1, NS)
POST1 = " , <. s , <. %s , %s >. >. >. >. )" % (B0, V1X)
assert K1.startswith(PRE1) and K1.endswith(POST1)
BODY = K1[len(PRE1):-len(POST1)]
K2 = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , V >. >. >. >. )" % (RT1, NS, BODY, B0)
KRVR_C = "( ( V ` %s ) ` s ) = %s" % (RR, K2)


KIFBFD_C = "( x e. %s |-> if ( A e. LW , A , (/) ) ) e. %s" % (D2, FD)


def gen_kifbfd():
    p = P("kifbfd", "A function from valuations that takes the value of a class when it is in ` LW ` and the empty set otherwise is a function from valuations to ` LW ` .")
    BX = "( x e. %s |-> if ( A e. LW , A , (/) ) )" % D2
    t1 = p.st("simpr", [], "( ( x e. %s /\\ A e. LW ) -> A e. LW )" % D2)
    t2 = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( x e. %s /\\ -. A e. LW ) -> (/) e. LW )" % D2)
    ic = p.st("ifclda", [t1, t2], "( x e. %s -> if ( A e. LW , A , (/) ) e. LW )" % D2)
    fm = p.st("fmpti", [p.st("eqid", [], "%s = %s" % (BX, BX)), ic], "%s : %s --> LW" % (BX, D2))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                        p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, BX, FD, BX, D2))], "( %s e. %s <-> %s : %s --> LW )" % (BX, FD, BX, D2))
    p.st("mpbir", [fm, em], KIFBFD_C)
    p.done()


def gen_krvr():
    p = P("krvr", "The restored constant values of the nested step give the recursor of a former its restored value, at the restored constant values.")
    c = Ctx(p, KRVR_H)
    g = c.get
    used = set(c.H.split()) | set(KRVR_C.split())
    EV, JV, VV = [v for v in ("e0", "f1", "g0", "g1", "h0", "h1", "q0", "r0") if v not in used][:3]
    tN, sS, vD = g("t1 e. %s" % NF), g("s e. %s" % D1), g("V e. %s" % D3)
    rO = rsp_at(p, c, "e", "t1", NF, lambda e: "( R ` %s ) e. _om" % e, g(H_NR), tN)
    # the recursor's name is not a template name
    EB = lambda e: "( -. %s e. N /\\ %s = %s )" % (e, RR, Ie(e))
    JB = lambda j: "( -. %s e. N /\\ %s = %s )" % (Os(j), RR, Ks(j))
    rf = rsp_at(p, c, "j", "t1", NF, lambda j: "A. k e. %s -. ( R ` %s ) = %s" % (NF, j, Ie("k")), g(H_RF), tN)
    rd = rsp_at(p, c, "j", "t1", NF, lambda j: "A. k e. %s -. ( R ` %s ) = %s" % (Mm, j, Ks("k")), g(H_DR), tN)

    def pe(ce):
        ne = rsp_at(p, ce, "k", EV, NF, lambda k: "-. %s = %s" % (RR, Ie(k)), up(p, rf, "A. k e. %s -. %s = %s" % (NF, RR, Ie("k")), [c.H, ce.H]), ce.get("%s e. %s" % (EV, NF)))
        return ce.st("intnand", [ne], "-. %s" % EB(EV))

    def pj(cj):
        ne = rsp_at(p, cj, "k", JV, Mm, lambda k: "-. %s = %s" % (RR, Ks(k)), up(p, rd, "A. k e. %s -. %s = %s" % (Mm, RR, Ks("k")), [c.H, cj.H]), cj.get("%s e. %s" % (JV, Mm)))
        return cj.st("intnand", [ne], "-. %s" % JB(JV))
    na = ral_intro(p, c, "e", EV, NF, lambda e: "-. %s" % EB(e), pe)
    nb = ral_intro(p, c, "j", JV, Mm, lambda j: "-. %s" % JB(j), pj)
    EA, EJ = "E. e e. %s %s" % (NF, EB("e")), "E. j e. %s %s" % (Mm, JB("j"))
    nA = c.st("sylib", [na, p.st("ralnex", [], "( A. e e. %s -. %s <-> -. %s )" % (NF, EB("e"), EA))], "-. %s" % EA)
    nB = c.st("sylib", [nb, p.st("ralnex", [], "( A. j e. %s -. %s <-> -. %s )" % (Mm, JB("j"), EJ))], "-. %s" % EJ)
    DX = DXb(RR)
    assert DX == "( %s \\/ %s )" % (EA, EJ)
    nD = c.st("sylibr", [c.st("jca", [nA, nB], "( -. %s /\\ -. %s )" % (EA, EJ)), p.st("ioran", [], "( -. %s <-> ( -. %s /\\ -. %s ) )" % (DX, EA, EJ))], "-. %s" % DX)
    rs = p.st("rspcv", [p.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (RR, DXb("k"), DX))], "( %s e. dom M' -> ( %s -> %s ) )" % (RR, H_MD, DX))
    imc = c.st("syl", [g(H_MD), p.st("com12", [rs], "( %s -> ( %s e. dom M' -> %s ) )" % (H_MD, RR, DX))], "( %s e. dom M' -> %s )" % (RR, DX))
    nd = c.st("mtod", [nD, imc], "-. %s e. dom M'" % RR)
    # so V there is T' there, kgt's restored value
    IFo = lambda o: "if ( %s e. dom M' , ( s e. %s |-> ( ( KI ` ( M' ` %s ) ) ` <. s , <. %s , T' >. >. ) ) , ( T' ` %s ) )" % (o, D1, o, R0, o)
    assert TTp == "( o e. _om |-> %s )" % IFo("o")
    ifV = p.st("ifex", [p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "( s e. %s |-> ( ( KI ` ( M' ` %s ) ) ` <. s , <. %s , T' >. >. ) ) e. _V" % (D1, RR, R0)), p.st("fvex", [], "( T' ` %s ) e. _V" % RR)], "%s e. _V" % IFo(RR))
    fv = c.st("syl", [rO, p.st("fvmpt", [p.st("!cong", [], "( o = %s -> %s = %s )" % (RR, IFo("o"), IFo(RR))), p.st("eqid", [], "%s = %s" % (TTp, TTp)), ifV], "( %s e. _om -> ( %s ` %s ) = %s )" % (RR, TTp, RR, IFo(RR)))],
              "( %s ` %s ) = %s" % (TTp, RR, IFo(RR)))
    v1 = c.st("eqtrd", [c.st("fveq1d", [g("V = %s" % TTp)], "( V ` %s ) = ( %s ` %s )" % (RR, TTp, RR)), fv], "( V ` %s ) = %s" % (RR, IFo(RR)))
    v2 = c.st("eqtrd", [v1, c.st("iffalsed", [nd], "%s = ( T' ` %s )" % (IFo(RR), RR))], "( V ` %s ) = ( T' ` %s )" % (RR, RR))
    gr = rsp_at(p, c, "t", "t1", NF, lambda t: "( T' ` ( R ` %s ) ) = %s" % (t, VRT(t)), g(G_R), tN)
    v3 = c.st("eqtrd", [v2, gr], "( V ` %s ) = %s" % (RR, VRT("t1")))
    assert VRT("t1") == "( s e. %s |-> %s )" % (D1, K0)
    v4 = c.st("sylancl", [sS, p.st("fvex", [], "%s e. _V" % K0), p.st("fvmpt2", [p.st("eqid", [], "%s = %s" % (VRT("t1"), VRT("t1")))],
                                                                         "( ( s e. %s /\\ %s e. _V ) -> ( %s ` s ) = %s )" % (D1, K0, VRT("t1"), K0))], "( %s ` s ) = %s" % (VRT("t1"), K0))
    v5 = c.st("eqtrd", [c.st("fveq1d", [v3], "( ( V ` %s ) ` s ) = ( %s ` s )" % (RR, VRT("t1"))), v4], "( ( V ` %s ) ` s ) = %s" % (RR, K0))
    # the preimage map at the level valuation
    k1, KK1 = eq_sub(p, c, g(LQ), '( L" ` s )', "L'", K0)
    assert KK1 == K1
    # the first stage's constant values agree with V off the recursors' names
    mT = {"M": "M'", "T": "T1", "U": "T'", "Y": YR1}
    elpw = c.st("a1i", [p.st("mpbir", [p.st("difss", [], "%s C_ _om" % YR1), p.st("elpw2", [p.st("omex", [], "_om e. _V")], "( %s e. ~P _om <-> %s C_ _om )" % (YR1, YR1))], "%s e. ~P _om" % YR1)],
                "%s e. ~P _om" % YR1)
    AGS = "A. o e. %s ( T1 ` o ) = ( T' ` o )" % YR1
    ags = c.st("sylib", [g(AGT), p.st("ralbii", [p.st("eqcom", [], "( ( T' ` o ) = ( T1 ` o ) <-> ( T1 ` o ) = ( T' ` o ) )")], "( %s <-> %s )" % (AGT, AGS))], AGS)
    HT = tinst(KTTAG_H, mT)
    tg = kasm.apply(p, c, "kttag", HT, tinst(KTTAG_C, mT), {"%s e. ~P _om" % YR1: elpw, AGS: ags})
    TTa, TTb = tinst(TT, {"M": "M'", "T": "T1"}), tinst(TT, {"M": "M'", "T": "T'"})
    assert TTb == TTp
    CT = tinst(KTTAG_C, mT)
    QV = CT.split()[1]
    assert CT == "A. %s e. %s ( %s ` %s ) = ( %s ` %s )" % (QV, YR1, TTa, QV, TTb, QV)
    al, AL = alpha(p, TTa, {"o": "w1", "s": "s1"})
    assert AL == V1X
    t2, CT2 = rw(p, c, tg, CT, c.st("a1i", [al], "%s = %s" % (TTa, V1X)), TTa, V1X)
    t3, CT3 = rw(p, c, t2, CT2, c.st("eqcomd", [g("V = %s" % TTp)], "%s = V" % TTp), TTb, "V")
    AGV = "A. o e. %s ( %s ` o ) = ( V ` o )" % (YR1, V1X)
    assert CT3 == "A. %s e. %s ( %s ` %s ) = ( V ` %s )" % (QV, YR1, V1X, QV, QV)
    agv = c.st("sylib", [t3, p.st("cbvralvw", [p.st("!cong", [], "( %s = o -> ( ( %s ` %s ) = ( V ` %s ) <-> ( %s ` o ) = ( V ` o ) ) )" % (QV, V1X, QV, QV, V1X))], "( %s <-> %s )" % (CT3, AGV))], AGV)
    md = c.st("syl2anc", [g(H_85), g("T1 e. %s" % D3), p.st("krstmd", [], "( ( %s /\\ T1 e. %s ) -> %s e. %s )" % (H_85, D3, TTa, D3))], "%s e. %s" % (TTa, D3))
    v1D = c.st("eqeltrd", [c.st("a1i", [p.st("eqcomi", [al], "%s = %s" % (V1X, TTa))], "%s = %s" % (V1X, TTa)), md], "%s e. %s" % (V1X, D3))
    # the body is a function from valuations to LW
    BV = BODY.split()[1]
    assert BODY.startswith("( %s e. %s |-> if ( " % (BV, D2))
    IFB = BODY[len("( %s e. %s |-> " % (BV, D2)):-2]
    assert IFB.startswith("if ( ") and IFB.endswith(" , (/) )")
    _t = IFB.split()[2:]
    _d, _k = 0, 0
    for _k, _x in enumerate(_t):
        _d += (_x == "(") - (_x == ")")
        if _d == 0:
            break
    AA = " ".join(_t[:_k + 1])
    assert IFB == "if ( %s e. LW , %s , (/) )" % (AA, AA)
    bD = c.st("a1i", [p.st("kifbfd", [], "%s e. %s" % (BODY, FD))], "%s e. %s" % (BODY, FD))
    # kcunm moves KCUR from V1 to V
    nfO, mmO = g(om(NF)), g(om(Mm))
    nmO = c.st("syl2anc", [nfO, mmO, p.st("nnacl", [], "( ( %s /\\ %s ) -> %s e. _om )" % (om(NF), om(Mm), NFM))], "%s e. _om" % NFM)
    nsO = c.st("syl", [nmO, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (NFM, NS))], "%s e. _om" % NS)
    b0D = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (B0, D2))], "%s e. %s" % (B0, D2))
    KCU_H = ((("s e. %s" % D1, "%s e. %s" % (BODY, FD)), ("%s e. %s" % (V1X, D3), "V e. %s" % D3), ("%s e. ~P _om" % YR1, AGV)),
             (("%s e. KEx" % RT1, "%s e. _om" % NS, KPS(RT1, NS)), "%s e. %s" % (B0, D2), NMS(RT1, NS, YR1)))
    kc = kasm.apply(p, c, "kcunm", KCU_H, "%s = %s" % (K1, K2), {"%s e. %s" % (BODY, FD): bD, "%s e. %s" % (V1X, D3): v1D, "%s e. ~P _om" % YR1: elpw, AGV: agv,
                                                               "%s e. _om" % NS: nsO, "%s e. %s" % (B0, D2): b0D})
    c.st("eqtrd", [c.st("eqtrd", [v5, k1], "( ( V ` %s ) ` s ) = %s" % (RR, K1)), kc], KRVR_C)
    p.done()


if __name__ == "__main__":
    gen_kifbfd()
    gen_krvr()
    open("k85d.msrc", "w").write("\n".join(kh.L) + "\n")
