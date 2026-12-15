#!/usr/bin/env python3
"""Step 4d (k87, sixth part): the model of the nested step from its
definitions.  kgvk: the restored constant values ` V ` give an auxiliary
constructor's name the value of its template (the recorded constructor
` ( M ` j ) ` of the occurrence's recorded block at the occurrence's levels
and argument), when ` M' ` maps the name to the template and the template
mentions only old names and the original formers' names ( ` kinmo ` ).  kndef: with ` T1 ` , ` T' ` , ` V ` and
` L" ` defined as the two model updates, the restored constant values and the
preimage maps, the facts of the final context about them ( ` kgt ` , ` kgt2 ` ,
` kgv ` , ` kgvc ` , ` kgvk ` , with ` kvcj ` and ` kvrt ` for the values in
` LW ` ), in the final context's spelling ( the base valuation ` R0 ` , the
canonical bound variables ).  Writes k87f.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k16c import KIl
from k19a import NM
from k41h import NF, Mm, Ks, Os, Ie
from k13b import rw
from k20d import W_
from k44m import grp
from k48b import ran_mem
from k81c import YNEW
from k82a import ORC, VCJ, VRT, MUC, T1X, TPX, E1
from k82b import KGT_H, KGT_C, G_C, G_R, G_O, H_NC, H_IC, MPC, YC1, H_VC, H_VR
from k82c import TTp, QM2, QAG, KIC, QTPb, KGV_H, KGV_C, DE, H_MD, H_CF
from k84g import KGVC_H, KGVC_C
from k85b import KGT2_C
from k82c import KAGYN_H, KAGYN_C, AGb, KYNPW_H, KYNPW_C
from k87e import KVCJ_H, KVRT_H
from kalpha import alpha
import kn4c
from kn4c import dom_end
import kquant
import k87c
del kh.L[:]

ZR = {"Z": R0}


def _needs():
    """the needed facts of the final context ( k87c's planner ) , in order"""
    out = []
    for nm, ix, desc in k87c.LEMMAS:
        n, g = k87c.planned(ix)
        out += [x for x in n if x not in out]
    for i in k87c.IDENT:
        if kn4c.UF[i] not in out:
            out.append(kn4c.UF[i])
    return out


NEEDS = _needs()
TPRI = "T' e. %s" % D3
T1D = "T1 e. %s" % D3
VD = "V e. %s" % D3
VTT1 = tinst(kquant.VTT1, ZR)
assert VTT1 in NEEDS and TPRI in NEEDS and T1D in NEEDS and VD in NEEDS
GO = tinst(G_O, ZR)
AGT = tinst(KGT2_C, ZR).split(" /\\ ", 1)[1][:-2]
GR1 = tinst(tsub(tsub(G_R, {"s": "k0"}), {"t": "t1"}), ZR)
GC1 = tinst(tsub(tsub(G_C, {"s": "k0"}), {"j": "j1"}), ZR)
for _x in (GO, AGT, GR1, GC1):
    assert _x in NEEDS, _x[:200]
N16 = tsub(tinst(QM2, ZR), {"t": "t1"})
assert N16 in NEEDS
N15 = "A. t1 e. %s A. s0 e. %s ( -. t1 e. N -> ( ( V ` %s ) ` s0 ) = %s )" % (NF, D1, Ie("t1"), tinst(KIC("t1", "s0"), ZR))
assert N15 in NEEDS, N15[:200]
SGNz = lambda z: "( n1 e. _om |-> ( ( KEv ` ( if ( ( 2nd ` ( 1st ` ( 2nd ` D ) ) ) = (/) , ( i' e. _om |-> <. 4o , i' >. ) , ( i' e. _om |-> <. 4o , suc i' >. ) ) ` n1 ) ) ` %s ) )" % z
_N8 = [x for x in NEEDS if x.startswith("A. s0 e. %s A. j1 e. %s ( -. %s e. N -> ( ( V ` %s ) ` %s ) = " % (D1, Mm, Os("j1"), Ks("j1"), SGNz("s0")))]
assert len(_N8) == 1
N8 = _N8[0]
_rhs = N8[len("A. s0 e. %s A. j1 e. %s ( -. %s e. N -> ( ( V ` %s ) ` %s ) = " % (D1, Mm, Os("j1"), Ks("j1"), SGNz("s0"))):-2]
_t = _rhs.split()
assert _t[:4] == ["(", "(", "KI", "`"]
_e = dom_end(_t, 4)
TPL1 = " ".join(_t[4:_e + 1])
assert _rhs == "( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (TPL1, SGNz("s0"), R0)
TPLC = lambda j: tsub(TPL1, {"j1": j})
assert "s0" not in TPL1.split()
VCJ1 = lambda j: tsub(tinst(VCJ(j), ZR), {"s": "s1"})
N11 = "A. j1 e. %s ( %s e. N -> ( V ` %s ) = %s )" % (Mm, Os("j1"), Ks("j1"), VCJ1("j1"))
assert N11 in NEEDS, N11[:200]
LDEF = [x for x in NEEDS if x.startswith("A. s0 e. %s ( L\" ` s0 ) = " % D1)]
assert len(LDEF) == 1
N27 = LDEF[0]
LDB = N27[len("A. s0 e. %s ( L\" ` s0 ) = " % D1):]
LMAP = "( s0 e. %s |-> %s )" % (D1, LDB)

# kgvk
AGD = "A. o e. %s ( T' ` o ) = ( U ` o )" % DE
AGY = "A. o e. %s ( T' ` o ) = ( U ` o )" % YNEW
MCD = "A. j1 e. %s ( -. %s e. N -> %s e. dom M' )" % (Mm, Os("j1"), Ks("j1"))
MCE = "A. j1 e. %s ( -. %s e. N -> ( M' ` %s ) = %s )" % (Mm, Os("j1"), Ks("j1"), TPLC("j1"))
TCK = "A. j1 e. %s ( -. %s e. N -> ( %s e. KEx /\\ %s ) )" % (Mm, Os("j1"), TPLC("j1"), NM(TPLC("j1"), YNEW))
KGVK_H = (("V = %s" % TTp, "U e. %s" % D3, TPRI), (KYNPW_C, AGY, H_NC), (MCD, MCE, TCK))
QKb = lambda z, j: "( -. %s e. N -> ( ( V ` %s ) ` %s ) = %s )" % (Os(j), Ks(j), SGNz(z), KIl(TPLC(j), R0, SGNz(z), "U"))
QKs = lambda z: "A. j1 e. %s %s" % (Mm, QKb(z, "j1"))
KGVK_C = "A. s0 e. %s %s" % (D1, QKs("s0"))
assert KGVK_C == N8
IFo = lambda o: "if ( %s e. dom M' , ( s e. %s |-> ( ( KI ` ( M' ` %s ) ) ` <. s , <. %s , T' >. >. ) ) , ( T' ` %s ) )" % (o, D1, o, R0, o)
assert TTp == "( o e. _om |-> %s )" % IFo("o")


def sgn_in(p, cc, z):
    """( cc.H -> SGN ( z ) e. D1 ) from z e. D1 in cc"""
    zD = cc.get("%s e. %s" % (z, D1))
    USp = "if ( ( 2nd ` ( 1st ` ( 2nd ` D ) ) ) = (/) , ( i' e. _om |-> <. 4o , i' >. ) , ( i' e. _om |-> <. 4o , suc i' >. ) )"
    KLO = "( ( KLv ` _om ) ^m _om )"
    us = cc.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    SGB = lambda n: "( ( KEv ` ( %s ` %s ) ) ` %s )" % (USp, n, z)
    SGj = "( j e. _om |-> %s )" % SGB("j")
    assert SGNz(z) == "( n1 e. _om |-> %s )" % SGB("n1")
    sgj = cc.st("syl2anc", [zD, us, p.st("kusucl", [], "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (z, D1, USp, KLO, SGj, D1))], "%s e. %s" % (SGj, D1))
    ej = p.st("cbvmptv", [p.st("!cong", [], "( j = n1 -> %s = %s )" % (SGB("j"), SGB("n1")))], "%s = %s" % (SGj, SGNz(z)))
    return cc.st("eqeltrrd", [cc.st("a1i", [ej], "%s = %s" % (SGj, SGNz(z))), sgj], "%s e. %s" % (SGNz(z), D1))


def gen_kgvk():
    p = P("kgvk", "The restored constant values of the nested step give an auxiliary constructor's name, at the arguments of the final context, the value of its template, which mentions only old names and the original formers' names.")
    c = Ctx(p, KGVK_H)
    used = set(c.H.split()) | set(KGVK_C.split())
    ZV, JV = [v for v in ("k1", "v1", "p1", "q1", "y1") if v not in used][:2]

    def ps(c2):
        def pj(c3):
            jM = c3.get("%s e. %s" % (JV, Mm))
            G = "-. %s e. N" % Os(JV)
            c4 = Ctx(p, (c3.t, G))
            gl = c4.get(G)
            jM4 = up(p, jM, "%s e. %s" % (JV, Mm), [c3.H, c4.H])
            K = Ks(JV)
            TJ = TPLC(JV)
            XV = SGNz(ZV)
            xD = sgn_in(p, c4, ZV)
            dmK = c4.st("mpd", [gl, rsp_at(p, c4, "j1", JV, Mm, lambda j: "( -. %s e. N -> %s e. dom M' )" % (Os(j), Ks(j)), c4.get(MCD), jM4)], "%s e. dom M'" % K)
            mK = c4.st("mpd", [gl, rsp_at(p, c4, "j1", JV, Mm, lambda j: "( -. %s e. N -> ( M' ` %s ) = %s )" % (Os(j), Ks(j), TPLC(j)), c4.get(MCE), jM4)], "( M' ` %s ) = %s" % (K, TJ))
            tc = c4.st("mpd", [gl, rsp_at(p, c4, "j1", JV, Mm, lambda j: "( -. %s e. N -> ( %s e. KEx /\\ %s ) )" % (Os(j), TPLC(j), NM(TPLC(j), YNEW)), c4.get(TCK), jM4)],
                       "( %s e. KEx /\\ %s )" % (TJ, NM(TJ, YNEW)))
            tK, tN = c4.st("simpld", [tc], "%s e. KEx" % TJ), c4.st("simprd", [tc], NM(TJ, YNEW))
            kO = rsp_at(p, c4, "j", JV, Mm, lambda j: "%s e. _om" % Ks(j), c4.get(H_NC), jM4)
            MAPI = "( s e. %s |-> ( ( KI ` ( M' ` %s ) ) ` <. s , <. %s , T' >. >. ) )" % (D1, K, R0)
            ifV = p.st("ifex", [p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % MAPI), p.st("fvex", [], "( T' ` %s ) e. _V" % K)], "%s e. _V" % IFo(K))
            fv = c4.st("syl", [kO, p.st("fvmpt", [p.st("!cong", [], "( o = %s -> %s = %s )" % (K, IFo("o"), IFo(K))), p.st("eqid", [], "%s = %s" % (TTp, TTp)), ifV],
                                        "( %s e. _om -> ( %s ` %s ) = %s )" % (K, TTp, K, IFo(K)))], "( %s ` %s ) = %s" % (TTp, K, IFo(K)))
            v0 = c4.st("eqtrd", [c4.st("fveq1d", [c4.get("V = %s" % TTp)], "( V ` %s ) = ( %s ` %s )" % (K, TTp, K)), fv], "( V ` %s ) = %s" % (K, IFo(K)))
            v1 = c4.st("eqtrd", [v0, c4.st("iftrued", [dmK], "%s = %s" % (IFo(K), MAPI))], "( V ` %s ) = %s" % (K, MAPI))
            f1 = c4.st("fveq1d", [v1], "( ( V ` %s ) ` %s ) = ( %s ` %s )" % (K, XV, MAPI, XV))
            KM = lambda x: "( ( KI ` ( M' ` %s ) ) ` <. %s , <. %s , T' >. >. )" % (K, x, R0)
            f2 = c4.st("syl", [xD, p.st("fvmpt", [p.st("!cong", [], "( s = %s -> %s = %s )" % (XV, KM("s"), KM(XV))), p.st("eqid", [], "%s = %s" % (MAPI, MAPI)), p.st("fvex", [], "%s e. _V" % KM(XV))],
                                         "( %s e. %s -> ( %s ` %s ) = %s )" % (XV, D1, MAPI, XV, KM(XV)))], "( %s ` %s ) = %s" % (MAPI, XV, KM(XV)))
            KT = lambda m: KIl(TJ, R0, XV, m)
            f3 = c4.st("syl", [mK, p.st("!cong", [], "( ( M' ` %s ) = %s -> %s = %s )" % (K, TJ, KM(XV), KT("T'")))], "%s = %s" % (KM(XV), KT("T'")))
            r0 = c4.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
            H1 = "( %s e. KEx /\\ %s e. ~P _om /\\ %s )" % (TJ, YNEW, NM(TJ, YNEW))
            H2 = "( %s e. %s /\\ %s e. %s )" % (XV, D1, R0, D2)
            H3 = "( ( T' e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGY)
            EQ = "%s = %s" % (KT("T'"), KT("U"))
            f4 = c4.st("syl3anc", [c4.st("3jca", [tK, c4.get(KYNPW_C), tN], H1), c4.st("jca", [xD, r0], H2),
                                   c4.st("jca", [c4.st("jca", [c4.get(TPRI), c4.get("U e. %s" % D3)], "( T' e. %s /\\ U e. %s )" % (D3, D3)), c4.get(AGY)], H3),
                                   p.st("kinmo", [], "( ( %s /\\ %s /\\ %s ) -> %s )" % (H1, H2, H3, EQ))], EQ)
            cur = f1
            for lab, rhs in ((f2, KM(XV)), (f3, KT("T'")), (f4, KT("U"))):
                cur = c4.st("eqtrd", [cur, lab], "( ( V ` %s ) ` %s ) = %s" % (K, XV, rhs))
            return p.st("ex", [cur], "( %s -> %s )" % (c3.H, QKb(ZV, JV)))
        return ral_intro(p, c2, "j1", JV, Mm, lambda j: QKb(ZV, j), pj)
    ral_intro(p, c, "s0", ZV, D1, QKs, ps)
    p.done()


# kt1d: the first stage alone ( kgt's first part , without the values' typing )
KT1D_H = (("U e. %s" % D3, "T1 = %s" % T1X), (H_NC, H_IC))


def gen_kt1d():
    p = P("kt1d", "The first stage ` T1 ` of the nested step's assignment is an assignment.")
    c = Ctx(p, KT1D_H)
    g = c.get
    used = set(c.H.split()) | {"T1"}
    JV = [v for v in ("c'", "f'", "g'", "l'", "m'", "u'", "w'", "z'") if v not in used][0]
    elpw = lambda Y: c.st("a1i", [p.st("mpbir", [p.st("difss", [], "%s C_ _om" % Y), p.st("elpw2", [p.st("omex", [], "_om e. _V")], "( %s e. ~P _om <-> %s C_ _om )" % (Y, Y))], "%s e. ~P _om" % Y)], "%s e. ~P _om" % Y)
    orcss = p.st("ssrab2", [], "%s C_ %s" % (ORC, Mm))
    mC = {"V": "U", "Y": YC1}
    HC = tinst(MUC["H"], mC)
    CC = tinst(MUC["CON"], mC)
    ncO = c.st("mpd", [g(H_NC), c.st("a1i", [p.st("ax-mp", [orcss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> A. j e. %s %s e. _om ) )" % (ORC, Mm, H_NC, ORC, Ks("j")))],
                                                        "( %s -> A. j e. %s %s e. _om )" % (H_NC, ORC, Ks("j")))], "( %s -> A. j e. %s %s e. _om )" % (H_NC, ORC, Ks("j")))], "A. j e. %s %s e. _om" % (ORC, Ks("j")))
    INJO = "A. j e. %s A. k e. %s ( %s = %s -> j = k )" % (ORC, ORC, Ks("j"), Ks("k"))
    icO = c.st("mpd", [g(H_IC), c.st("a1i", [p.st("ax-mp", [orcss, p.st("ss2ralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (ORC, Mm, H_IC, INJO))], "( %s -> %s )" % (H_IC, INJO))], "( %s -> %s )" % (H_IC, INJO))], INJO)

    def nyc(c2):
        jO = c2.get("%s e. %s" % (JV, ORC))
        return c2.st("syl", [ran_mem(p, c2, MPC, ORC, JV, jO), p.st("elndif", [], "( %s e. ran %s -> -. %s e. %s )" % (Ks(JV), MPC, Ks(JV), YC1))], "-. %s e. %s" % (Ks(JV), YC1))
    nyC = ral_intro(p, c, "j", JV, ORC, lambda j: "-. %s e. %s" % (Ks(j), YC1), nyc)
    fC = {"U e. %s" % D3: g("U e. %s" % D3), "%s e. ~P _om" % YC1: elpw(YC1), "A. j e. %s %s e. _om" % (ORC, Ks("j")): ncO, "A. j e. %s -. %s e. %s" % (ORC, Ks("j"), YC1): nyC, INJO: icO}
    kc = kasm.apply(p, c, "knupdc", HC, CC, fC)
    e1 = c.st("eqcomd", [g("T1 = %s" % T1X)], "%s = T1" % T1X)
    kc2, CC2 = rw(p, c, kc, CC, e1, T1X, "T1")
    CJ1 = "A. j e. %s ( T1 ` %s ) = %s" % (ORC, Ks("j"), W_(VCJ("j")))
    CO1 = "A. o e. %s ( T1 ` o ) = ( U ` o )" % YC1
    assert CC2 == "( %s /\\ %s /\\ %s )" % (T1D, CJ1, CO1), CC2[:400]
    c.st("simp1d", [kc2], T1D)
    p.done()


# kndef's conversions , each in a small context
Z0 = lambda x: tinst(x, ZR)
QM2_0, QTP_0 = Z0(QM2), Z0("A. t e. %s %s" % (NF, QTPb("t")))
G_C0, G_R0, G_O0 = Z0(G_C), Z0(G_R), Z0(G_O)
assert G_O0 == GO
VTT = kquant.VTT
TPX0, T1X0 = Z0(TPX), Z0(T1X)
LH = "L\" = %s" % LMAP


def fresh(c, extra, k):
    used = set(c.H.split()) | set(extra.split())
    return [v for v in ("k1", "v1", "p1", "q1", "y1", "c'", "f'", "g'", "l'") if v not in used][:k]


def gen_kndm():
    p = P("kndm", "Renaming the bound variable of the restored constant values' agreement on the original formers' names.")
    c = Ctx(p, QM2_0)
    bd = lambda t: "( %s e. N -> ( V ` %s ) = ( U ` %s ) )" % (t, Ie(t), Ie(t))
    assert QM2_0 == "A. t e. %s %s" % (NF, bd("t")) and N16 == "A. t1 e. %s %s" % (NF, bd("t1"))
    cb = p.st("cbvralvw", [p.st("!cong", [], "( t = t1 -> ( %s <-> %s ) )" % (bd("t"), bd("t1")))], "( %s <-> %s )" % (QM2_0, N16))
    c.st("sylib", [c.get(QM2_0), cb], N16)
    p.done()


def gen_kndp():
    p = P("kndp", "The restored constant values of the auxiliary formers' names, at each level valuation.")
    c = Ctx(p, QTP_0)
    TV, XV = fresh(c, N15, 2)
    QB = lambda t: Z0(QTPb(t))
    EQ = lambda t, x: "( ( V ` %s ) ` %s ) = %s" % (Ie(t), x, Z0(KIC(t, x)))
    B1 = lambda t: "A. s0 e. %s ( -. %s e. N -> %s )" % (D1, t, EQ(t, "s0"))
    assert N15 == "A. t1 e. %s %s" % (NF, B1("t1"))

    def pt(c2):
        tN = c2.get("%s e. %s" % (TV, NF))
        q = rsp_at(p, c2, "t", TV, NF, QB, c2.get(QTP_0), tN)

        def px(c3):
            xD = c3.get("%s e. %s" % (XV, D1))
            G = "-. %s e. N" % TV
            c4 = Ctx(p, (c3.t, G))
            al = c4.st("mpd", [c4.get(G), up(p, q, QB(TV), [c2.H, c3.H, c4.H])], "A. x e. %s %s" % (D1, EQ(TV, "x")))
            r = rsp_at(p, c4, "x", XV, D1, lambda x: EQ(TV, x), al, up(p, xD, "%s e. %s" % (XV, D1), [c3.H, c4.H]))
            return p.st("ex", [r], "( %s -> ( %s -> %s ) )" % (c3.H, G, EQ(TV, XV)))
        return ral_intro(p, c2, "s0", XV, D1, lambda x: "( -. %s e. N -> %s )" % (TV, EQ(TV, x)), px)
    ral_intro(p, c, "t1", TV, NF, B1, pt)
    p.done()


KNDC_H = ((VTT1, H_MD, H_IC), (H_CF, G_C0, H_NC))
KNDC_C = "( %s /\\ %s )" % (N11, GC1)
assert [l for l in leaves(KGVC_H) if "J" in l.split()] == ["J e. %s" % ORC]


def gen_kndc():
    p = P("kndc", "The restored constant values of the original constructors' names, and the new model's values there, in the final context's spelling.")
    c = Ctx(p, KNDC_H)
    JV, = fresh(c, KNDC_C, 1)
    BC = lambda j: "( %s e. N -> ( V ` %s ) = %s )" % (Os(j), Ks(j), VCJ1(j))
    assert N11 == "A. j1 e. %s %s" % (Mm, BC("j1"))

    def pj(c2):
        jM = c2.get("%s e. %s" % (JV, Mm))
        G = "%s e. N" % Os(JV)
        c3 = Ctx(p, (c2.t, G))
        jM3 = up(p, jM, "%s e. %s" % (JV, Mm), [c2.H, c3.H])
        er = p.st("elrab", [p.st("!cong", [], "( %s = %s -> ( %s e. N <-> %s e. N ) )" % (E1, JV, Os(E1), Os(JV)))], "( %s e. %s <-> ( %s e. %s /\\ %s e. N ) )" % (JV, ORC, JV, Mm, Os(JV)))
        jO = c3.st("sylibr", [c3.st("jca", [jM3, c3.get(G)], "( %s e. %s /\\ %s e. N )" % (JV, Mm, Os(JV))), er], "%s e. %s" % (JV, ORC))
        mJ = dict(ZR)
        mJ["J"] = JV
        CJ = tinst(KGVC_C, mJ)
        assert CJ == "( V ` %s ) = %s" % (Ks(JV), Z0(VCJ(JV)))
        v = kasm.apply(p, c3, "kgvc", tinst(KGVC_H, mJ), CJ, {VTT: kquant.h_vtt(p, c3), "%s e. %s" % (JV, ORC): jO})
        al, AL = alpha(p, Z0(VCJ(JV)), {"s": "s1"})
        assert AL == VCJ1(JV)
        e = c3.st("eqtrd", [v, c3.st("a1i", [al], "%s = %s" % (Z0(VCJ(JV)), AL))], "( V ` %s ) = %s" % (Ks(JV), AL))
        return p.st("ex", [e], "( %s -> %s )" % (c2.H, BC(JV)))
    n11 = ral_intro(p, c, "j1", JV, Mm, BC, pj)
    VCk = lambda j: Z0(tsub(VCJ(j), {"s": "k0"}))
    BG = lambda j: "( T' ` %s ) = %s" % (Ks(j), VCk(j))
    assert GC1 == "A. j1 e. %s %s" % (ORC, BG("j1"))
    assert G_C0 == "A. j e. %s ( T' ` %s ) = %s" % (ORC, Ks("j"), Z0(VCJ("j")))

    def pc(c2):
        jO = c2.get("%s e. %s" % (JV, ORC))
        g1 = rsp_at(p, c2, "j", JV, ORC, lambda j: "( T' ` %s ) = %s" % (Ks(j), Z0(VCJ(j))), c2.get(G_C0), jO)
        al, AL = alpha(p, Z0(VCJ(JV)), {"s": "k0"})
        assert AL == VCk(JV)
        return c2.st("eqtrd", [g1, c2.st("a1i", [al], "%s = %s" % (Z0(VCJ(JV)), AL))], BG(JV))
    gc1 = ral_intro(p, c, "j1", JV, ORC, BG, pc)
    c.st("jca", [n11, gc1], KNDC_C)
    p.done()


def gen_kndr():
    p = P("kndr", "The new model's values at the recursors' names, in the final context's spelling.")
    c = Ctx(p, G_R0)
    TV, = fresh(c, GR1, 1)
    VRk = lambda t: Z0(tsub(VRT(t), {"s": "k0"}))
    BR = lambda t: "( T' ` ( R ` %s ) ) = %s" % (t, VRk(t))
    assert GR1 == "A. t1 e. %s %s" % (NF, BR("t1"))
    assert G_R0 == "A. t e. %s ( T' ` ( R ` t ) ) = %s" % (NF, Z0(VRT("t")))

    def pt(c2):
        tN = c2.get("%s e. %s" % (TV, NF))
        g1 = rsp_at(p, c2, "t", TV, NF, lambda t: "( T' ` ( R ` %s ) ) = %s" % (t, Z0(VRT(t))), c2.get(G_R0), tN)
        al, AL = alpha(p, Z0(VRT(TV)), {"s": "k0"})
        assert AL == VRk(TV)
        return c2.st("eqtrd", [g1, c2.st("a1i", [al], "%s = %s" % (Z0(VRT(TV)), AL))], BR(TV))
    ral_intro(p, c, "t1", TV, NF, BR, pt)
    p.done()


def gen_kndl():
    p = P("kndl", "The preimage maps of the nested step at each level valuation.")
    c = Ctx(p, LH)
    XV, = fresh(c, N27, 1)
    assert LDB.startswith("( d e. dom ( 1st ` D ) |-> ")
    LX = lambda x: tsub(LDB, {"s0": x})
    BL = lambda x: "( L\" ` %s ) = %s" % (x, LX(x))
    assert N27 == "A. s0 e. %s %s" % (D1, BL("s0"))

    def px(c2):
        xD = c2.get("%s e. %s" % (XV, D1))
        f1 = c2.st("fveq1d", [c2.get(LH)], "( L\" ` %s ) = ( %s ` %s )" % (XV, LMAP, XV))
        ex = p.st("mptex", [p.st("dmex", [p.st("fvex", [], "( 1st ` D ) e. _V")], "dom ( 1st ` D ) e. _V")], "%s e. _V" % LX(XV))
        f2 = c2.st("syl", [xD, p.st("fvmpt", [p.st("!cong", [], "( s0 = %s -> %s = %s )" % (XV, LDB, LX(XV))), p.st("eqid", [], "%s = %s" % (LMAP, LMAP)), ex],
                                         "( %s e. %s -> ( %s ` %s ) = %s )" % (XV, D1, LMAP, XV, LX(XV)))], "( %s ` %s ) = %s" % (LMAP, XV, LX(XV)))
        return c2.st("eqtrd", [f1, f2], BL(XV))
    ral_intro(p, c, "s0", XV, D1, BL, px)
    p.done()


def gen_kndag():
    p = P("kndag", "Step 4c's model and the new model of the nested step agree on the old names.")
    c = Ctx(p, KAGYN_C)
    assert YNEW.startswith("( %s u. " % DE)
    a = p.st("ssralv", [], "( %s C_ %s -> ( %s -> A. o e. %s %s ) )" % (DE, YNEW, KAGYN_C, DE, AGb("o")))
    b = p.st("ax-mp", [p.st("ssun1", [], "%s C_ %s" % (DE, YNEW)), a], "( %s -> A. o e. %s %s )" % (KAGYN_C, DE, AGb("o")))
    l1 = c.st("syl", [c.get(KAGYN_C), b], "A. o e. %s %s" % (DE, AGb("o")))
    rb = p.st("ralbii", [p.st("eqcom", [], "( %s <-> ( T' ` o ) = ( U ` o ) )" % AGb("o"))], "( A. o e. %s %s <-> %s )" % (DE, AGb("o"), AGD))
    c.st("sylib", [l1, rb], AGD)
    p.done()


def gen_kndagy():
    p = P("kndagy", "Step 4c's model and the new model of the nested step agree on the old names and the original formers' names (written with the new model first).")
    c = Ctx(p, KAGYN_C)
    rb = p.st("ralbii", [p.st("eqcom", [], "( %s <-> ( T' ` o ) = ( U ` o ) )" % AGb("o"))], "( %s <-> %s )" % (KAGYN_C, AGY))
    c.st("sylib", [c.get(KAGYN_C), rb], AGY)
    p.done()


# kndef
R0D = "%s e. %s" % (R0, D2)
H_VC0, H_VR0 = Z0(H_VC), Z0(H_VR)
DERIVED = {T1D, H_VC0, H_VR0, TPRI, G_C0, G_R0, G_O0, VTT, AGD, AGY, KYNPW_C, R0D, KAGYN_C, QM2_0, QTP_0}
KNDEF_LV = []
for _h in (Z0(KT1D_H), Z0(KVCJ_H), Z0(KVRT_H), Z0(KGT_H), Z0(KAGYN_H), Z0(KGV_H), KYNPW_H, KGVK_H, KNDC_H, LH):
    for _l in leaves(_h):
        if _l not in DERIVED and _l not in KNDEF_LV:
            KNDEF_LV.append(_l)
assert "T1 = %s" % T1X0 in KNDEF_LV and "T' = %s" % TPX0 in KNDEF_LV and VTT1 in KNDEF_LV and LH in KNDEF_LV
KNDEF_H = grp(KNDEF_LV)
QAG0 = Z0(QAG)
KNDEF_OUT = [T1D, TPRI, VD, AGT, GO, GR1, GC1, N15, N16, N8, N11, N27, KAGYN_C, AGD, QAG0]
KNDEF_C = tstr(grp(KNDEF_OUT))


def gen_kndef():
    p = P("kndef", "The model of the nested step from its definitions: the facts of the final context about the two model updates, the restored constant values and the preimage maps.")
    c = Ctx(p, KNDEF_H)
    r0 = c.st("a1i", [p.st("kr0", [], R0D)], R0D)
    t1d = kasm.apply(p, c, "kt1d", Z0(KT1D_H), T1D, {})
    hvc = kasm.apply(p, c, "kvcj", Z0(KVCJ_H), H_VC0, {R0D: r0})
    hvr = kasm.apply(p, c, "kvrt", Z0(KVRT_H), H_VR0, {T1D: t1d})
    hk = kasm.build(p, c, Z0(KGT_H), {H_VC0: hvc, H_VR0: hvr})
    KGTs = tstr(Z0(KGT_H))
    kg = c.st("syl", [hk, p.st("kgt", [], "( %s -> %s )" % (KGTs, Z0(KGT_C)))], Z0(KGT_C))
    kg2 = c.st("syl", [hk, p.st("kgt2", [], "( %s -> %s )" % (KGTs, Z0(KGT2_C)))], Z0(KGT2_C))
    G3 = "( %s /\\ %s /\\ %s )" % (G_C0, G_R0, G_O0)
    assert Z0(KGT_C) == "( %s /\\ %s /\\ %s )" % (T1D, TPRI, G3)
    assert Z0(KGT2_C) == "( %s /\\ %s )" % (T1D, AGT)
    tpD, g3 = c.st("simp2d", [kg], TPRI), c.st("simp3d", [kg], G3)
    gc, gr, go = c.st("simp1d", [g3], G_C0), c.st("simp2d", [g3], G_R0), c.st("simp3d", [g3], G_O0)
    agt = c.st("simprd", [kg2], AGT)
    kag = kasm.apply(p, c, "kagyn", Z0(KAGYN_H), KAGYN_C, {G_O0: go})
    agd = kasm.apply(p, c, "kndag", KAGYN_C, AGD, {KAGYN_C: kag})
    agy = kasm.apply(p, c, "kndagy", KAGYN_C, AGY, {KAGYN_C: kag})
    ynp = kasm.apply(p, c, "kynpw", KYNPW_H, KYNPW_C, {})
    vtt = kquant.h_vtt(p, c)
    KV = Z0(KGV_C)
    INN = "( %s /\\ %s /\\ %s )" % (Z0(QAG), QM2_0, QTP_0)
    assert KV == "( %s /\\ %s )" % (VD, INN)
    kv = kasm.apply(p, c, "kgv", Z0(KGV_H), KV, {TPRI: tpD, G_O0: go, R0D: r0, VTT: vtt})
    vD, inn = c.st("simpld", [kv], VD), c.st("simprd", [kv], INN)
    qag, qm2, qtp = c.st("simp1d", [inn], Z0(QAG)), c.st("simp2d", [inn], QM2_0), c.st("simp3d", [inn], QTP_0)
    n16 = kasm.apply(p, c, "kndm", QM2_0, N16, {QM2_0: qm2})
    n15 = kasm.apply(p, c, "kndp", QTP_0, N15, {QTP_0: qtp})
    kc = kasm.apply(p, c, "kndc", KNDC_H, KNDC_C, {G_C0: gc})
    n11, gc1 = c.st("simpld", [kc], N11), c.st("simprd", [kc], GC1)
    gr1 = kasm.apply(p, c, "kndr", G_R0, GR1, {G_R0: gr})
    n8 = kasm.apply(p, c, "kgvk", KGVK_H, N8, {TPRI: tpD, KYNPW_C: ynp, AGY: agy, VTT: vtt})
    n27 = kasm.apply(p, c, "kndl", LH, N27, {})
    kasm.build(p, c, grp(KNDEF_OUT), {T1D: t1d, TPRI: tpD, VD: vD, AGT: agt, GO: go, GR1: gr1, GC1: gc1, N15: n15, N16: n16, N8: n8, N11: n11, N27: n27, KAGYN_C: kag, AGD: agd, QAG0: qag})
    p.done()


if __name__ == "__main__":
    for _g in (gen_kgvk, gen_kt1d, gen_kndm, gen_kndp, gen_kndc, gen_kndr, gen_kndl, gen_kndag, gen_kndagy, gen_kndef):
        _g()
    open("k87f.msrc", "w").write("\n".join(kh.L) + "\n")
