#!/usr/bin/env python3
"""Step 4d (k87, thirteenth part): the extended environment of the nested
step is scoped.  kscpext: a scoped environment extended by entries whose
types, and rules whose sides and types, mention names in a set ` W ` of
declared names of the extension is scoped.  kmnmyr: the names facts of
` kmindscpr ` (the old names with the block's names, ` YR ` , and the
recursors' types and the iota rules' sides and types mention only them).
kndscp: the environment after a nested step is scoped, with ` W ` the old
names, the original formers' and constructors' names and the recursors'
names ( ` krstnm ` for the restored recursor types and iota rules, the
templates mentioning only old names).  Writes k87m.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst, tsub, leaves
from k13b import up
from k13c import ral_intro, rsp_at
from k19a import NM, PM
from k20c import ent_eq, subst_goal
from k20d import knmss_at
from k20e import SCN, INV1, INV2, G3
from k33b import pm_of, un_om
from k41h import NF, Mm, Ks, Os, Ie, Ae
from k44m import grp, conj_split
from k43b import GC, GCo
import k45d
import k48c
from k48a import RLj, RHj, RYj, KRTe
from k48b import MPI, MPK, MPR, ran_mem, rn_sub, cbv_all
import k52a
from k81c import YNEW, TN
from k82a import ORC
from k82c import DE, H_ED, H_NS, H_85, H_MF, H_MD, H_TC, MFb, DXb, TCb
from k86b import KYNPW_H, KYNPW_C, MPN, RANN
from k86c import XNF, XNC, XNR, XN1, XN2, EXTN, LR
from k79y import TRp
from k87e import CJK
from k87f import MCD, MCE, TCK, TPLC
import k87l
from k87l import nm_eq
del kh.L[:]

A1 = "( ( 1st ` E ) u. X )"
B1 = "( ( 2nd ` E ) u. Z )"
EX = "<. %s , %s >." % (A1, B1)
NX = "A. p0 e. _om A. q0 e. _om A. r0 e. KEx ( <. p0 , <. q0 , r0 >. >. e. X -> %s )" % NM("r0", "W")
NZ = "A. q0 e. _om A. d0 e. KEx A. g0 e. KEx A. r0 e. KEx ( <. q0 , <. d0 , <. g0 , r0 >. >. >. e. Z -> ( %s /\\ %s /\\ %s ) )" % (NM("d0", "W"), NM("g0", "W"), NM("r0", "W"))
KSCPEXT_H = (("E e. KScp", "W e. ~P _om"), ("W C_ dom %s" % A1, "X e. _V", "Z e. _V"), (NX, NZ))
KSCPEXT_C = "%s e. KScp" % EX


def gen_kscpext():
    p = P("kscpext", "A scoped environment extended by entries whose types, and rules whose sides and types, mention names in a set of declared names of the extension is scoped.")
    c = Ctx(p, KSCPEXT_H)
    g = c.get
    for v in ("p", "q", "r", "a", "b", "h"):
        assert v not in c.H.split(), v
    a1V = c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 1st ` E ) e. _V")], "( 1st ` E ) e. _V"), g("X e. _V")], "%s e. _V" % A1)
    b1V = c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 2nd ` E ) e. _V")], "( 2nd ` E ) e. _V"), g("Z e. _V")], "%s e. _V" % B1)
    o1 = c.st("syl2anc", [a1V, b1V, p.st("op1stg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = %s )" % (A1, B1, EX, A1))], "( 1st ` %s ) = %s" % (EX, A1))
    o2 = c.st("syl2anc", [a1V, b1V, p.st("op2ndg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (A1, B1, EX, B1))], "( 2nd ` %s ) = %s" % (EX, B1))
    DX = "dom ( 1st ` %s )" % EX
    dA = c.st("dmeqd", [o1], "%s = dom %s" % (DX, A1))
    wD = c.st("sseqtrrd", [g("W C_ dom %s" % A1), dA], "W C_ %s" % DX)
    e1 = c.st("sseqtrrd", [c.st("a1i", [p.st("ssun1", [], "( 1st ` E ) C_ %s" % A1)], "( 1st ` E ) C_ %s" % A1), o1], "( 1st ` E ) C_ ( 1st ` %s )" % EX)
    dmE = c.st("syl", [e1, p.st("dmss", [], "( ( 1st ` E ) C_ ( 1st ` %s ) -> dom ( 1st ` E ) C_ %s )" % (EX, DX))], "dom ( 1st ` E ) C_ %s" % DX)
    kscp = c.st("syl", [g("E e. KScp"), p.st("kscpi", [], "( E e. KScp -> ( %s /\\ %s ) )" % (INV1("E"), INV2("E")))], "( %s /\\ %s )" % (INV1("E"), INV2("E")))

    def mono(cc, x, lab, ch):
        return cc.st("syl2anc", [up(p, dmE, "dom ( 1st ` E ) C_ %s" % DX, ch), lab, p.st("knmmono", [], "( ( dom ( 1st ` E ) C_ %s /\\ %s ) -> %s )" % (DX, SCN("E", x), SCN(EX, x)))], SCN(EX, x))

    def scw(cc, x, nml, ch):
        BOD = lambda h: "( %s C_ %s /\\ %s )" % (h, DX, NM(x, h))
        return cc.st("syl2anc", [up(p, g("W e. ~P _om"), "W e. ~P _om", ch), cc.st("jca", [up(p, wD, "W C_ %s" % DX, ch), nml], BOD("W")),
                                 p.st("rspcev", [p.st("!cong", [], "( h = W -> ( %s <-> %s ) )" % (BOD("h"), BOD("W")))], "( ( W e. ~P _om /\\ %s ) -> %s )" % (BOD("W"), SCN(EX, x)))], SCN(EX, x))

    def rsp_same(cc, var, dom, body, lab, inl):
        r = cc.st("syl", [lab, p.st("rsp", [], "( A. %s e. %s %s -> ( %s e. %s -> %s ) )" % (var, dom, body, var, dom, body))], "( %s e. %s -> %s )" % (var, dom, body))
        return cc.st("mpd", [inl, r], body)
    # the constant entries
    ENT = "<. p , <. q , r >. >."
    cq = Ctx(p, (c.t, ("p e. _om", "q e. _om", "r e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. ( 1st ` %s )" % (ENT, EX)))
    chi = [c.H, cq.H, ci.H]
    ea = ci.st("eleqtrd", [ci.get("%s e. ( 1st ` %s )" % (ENT, EX)), up(p, o1, "( 1st ` %s ) = %s" % (EX, A1), chi)], "%s e. %s" % (ENT, A1))
    un = ci.st("sylib", [ea, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` E ) \\/ %s e. X ) )" % (ENT, A1, ENT, ENT))], "( %s e. ( 1st ` E ) \\/ %s e. X )" % (ENT, ENT))
    GL = SCN(EX, "r")
    co = Ctx(p, (ci.t, "%s e. ( 1st ` E )" % ENT))
    cho = chi + [co.H]
    i1 = co.st("simpld", [up(p, kscp, "( %s /\\ %s )" % (INV1("E"), INV2("E")), cho)], INV1("E"))
    B1p = lambda x: "A. q e. _om A. r e. KEx ( <. %s , <. q , r >. >. e. ( 1st ` E ) -> %s )" % (x, SCN("E", "r"))
    i2 = rsp_same(co, "p", "_om", B1p("p"), i1, co.get("p e. _om"))
    i3 = rsp_same(co, "q", "_om", "A. r e. KEx ( %s e. ( 1st ` E ) -> %s )" % (ENT, SCN("E", "r")), i2, co.get("q e. _om"))
    i4 = rsp_same(co, "r", "KEx", "( %s e. ( 1st ` E ) -> %s )" % (ENT, SCN("E", "r")), i3, co.get("r e. KEx"))
    gO = mono(co, "r", co.st("mpd", [co.get("%s e. ( 1st ` E )" % ENT), i4], SCN("E", "r")), cho)
    cx = Ctx(p, (ci.t, "%s e. X" % ENT))
    chx = chi + [cx.H]
    NXb = lambda a, b, r: "( <. %s , <. %s , %s >. >. e. X -> %s )" % (a, b, r, NM(r, "W"))
    x1 = rsp_at(p, cx, "p0", "p", "_om", lambda v: "A. q0 e. _om A. r0 e. KEx %s" % NXb(v, "q0", "r0"), cx.get(NX), cx.get("p e. _om"))
    x2 = rsp_at(p, cx, "q0", "q", "_om", lambda v: "A. r0 e. KEx %s" % NXb("p", v, "r0"), x1, cx.get("q e. _om"))
    x3 = rsp_at(p, cx, "r0", "r", "KEx", lambda v: NXb("p", "q", v), x2, cx.get("r e. KEx"))
    gX = scw(cx, "r", cx.st("mpd", [cx.get("%s e. X" % ENT), x3], NM("r", "W")), chx)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 1st ` E ) -> %s ) )" % (ci.H, ENT, GL)), p.st("ex", [gX], "( %s -> ( %s e. X -> %s ) )" % (ci.H, ENT, GL)), un], GL)
    inv1 = p.st("ralrimivvva", [p.st("ex", [gI], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (cq.H, ENT, EX, GL))], "( %s -> %s )" % (c.H, INV1(EX)))
    # the rules
    ENT2 = "<. q , <. a , <. b , r >. >. >."
    cq3 = Ctx(p, (c.t, ("q e. _om", "a e. KEx", "b e. KEx")))
    cq = Ctx(p, (cq3.t, "r e. KEx"))
    ci = Ctx(p, (cq.t, "%s e. ( 2nd ` %s )" % (ENT2, EX)))
    chi = [c.H, cq3.H, cq.H, ci.H]
    G2L = G3(EX, "a", "b", "r")
    eb = ci.st("eleqtrd", [ci.get("%s e. ( 2nd ` %s )" % (ENT2, EX)), up(p, o2, "( 2nd ` %s ) = %s" % (EX, B1), chi)], "%s e. %s" % (ENT2, B1))
    un = ci.st("sylib", [eb, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` E ) \\/ %s e. Z ) )" % (ENT2, B1, ENT2, ENT2))], "( %s e. ( 2nd ` E ) \\/ %s e. Z )" % (ENT2, ENT2))
    co = Ctx(p, (ci.t, "%s e. ( 2nd ` E )" % ENT2))
    cho = chi + [co.H]
    j1 = co.st("simprd", [up(p, kscp, "( %s /\\ %s )" % (INV1("E"), INV2("E")), cho)], INV2("E"))
    IMP = "( %s e. ( 2nd ` E ) -> %s )" % (ENT2, G3("E", "a", "b", "r"))
    j2 = rsp_same(co, "q", "_om", "A. a e. KEx A. b e. KEx A. r e. KEx %s" % IMP, j1, co.get("q e. _om"))
    j3 = rsp_same(co, "a", "KEx", "A. b e. KEx A. r e. KEx %s" % IMP, j2, co.get("a e. KEx"))
    j4 = rsp_same(co, "b", "KEx", "A. r e. KEx %s" % IMP, j3, co.get("b e. KEx"))
    j5 = rsp_same(co, "r", "KEx", IMP, j4, co.get("r e. KEx"))
    o3 = co.st("mpd", [co.get("%s e. ( 2nd ` E )" % ENT2), j5], G3("E", "a", "b", "r"))
    gO = co.st("3jca", [mono(co, x, co.st(r_, [o3], SCN("E", x)), cho) for (x, r_) in (("a", "simp1d"), ("b", "simp2d"), ("r", "simp3d"))], G2L)
    cz = Ctx(p, (ci.t, "%s e. Z" % ENT2))
    chz = chi + [cz.H]
    NZb = lambda q, a, b, r: "( <. %s , <. %s , <. %s , %s >. >. >. e. Z -> ( %s /\\ %s /\\ %s ) )" % (q, a, b, r, NM(a, "W"), NM(b, "W"), NM(r, "W"))
    z1 = rsp_at(p, cz, "q0", "q", "_om", lambda v: "A. d0 e. KEx A. g0 e. KEx A. r0 e. KEx %s" % NZb(v, "d0", "g0", "r0"), cz.get(NZ), cz.get("q e. _om"))
    z2 = rsp_at(p, cz, "d0", "a", "KEx", lambda v: "A. g0 e. KEx A. r0 e. KEx %s" % NZb("q", v, "g0", "r0"), z1, cz.get("a e. KEx"))
    z3 = rsp_at(p, cz, "g0", "b", "KEx", lambda v: "A. r0 e. KEx %s" % NZb("q", "a", v, "r0"), z2, cz.get("b e. KEx"))
    z4 = rsp_at(p, cz, "r0", "r", "KEx", lambda v: NZb("q", "a", "b", v), z3, cz.get("r e. KEx"))
    n3 = cz.st("mpd", [cz.get("%s e. Z" % ENT2), z4], "( %s /\\ %s /\\ %s )" % (NM("a", "W"), NM("b", "W"), NM("r", "W")))
    gZ = cz.st("3jca", [scw(cz, x, cz.st(r_, [n3], NM(x, "W")), chz) for (x, r_) in (("a", "simp1d"), ("b", "simp2d"), ("r", "simp3d"))], G2L)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 2nd ` E ) -> %s ) )" % (ci.H, ENT2, G2L)), p.st("ex", [gZ], "( %s -> ( %s e. Z -> %s ) )" % (ci.H, ENT2, G2L)), un], G2L)
    BODY2 = "( %s e. ( 2nd ` %s ) -> %s )" % (ENT2, EX, G2L)
    r1 = p.st("ralrimiva", [p.st("ex", [gI], "( %s -> %s )" % (cq.H, BODY2))], "( %s -> A. r e. KEx %s )" % (cq3.H, BODY2))
    inv2 = p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, INV2(EX)))
    exV = c.st("a1i", [p.st("opex", [], "%s e. _V" % EX)], "%s e. _V" % EX)
    c.st("syl2anc", [exV, c.st("jca", [inv1, inv2], "( %s /\\ %s )" % (INV1(EX), INV2(EX))),
                     p.st("kscpii", [], "( ( %s e. _V /\\ ( %s /\\ %s ) ) -> %s e. KScp )" % (EX, INV1(EX), INV2(EX), EX))], KSCPEXT_C)
    p.done()


# ------------------------------------------------------------------ kmnmyr : the names facts of kmindscpr
YR = k48c.YR
RLB = lambda j: "( %s /\\ %s /\\ %s )" % (NM(RLj(j), YR), NM(RHj(j), YR), NM(RYj(j), YR))
YRP = "%s e. %s" % (YR, PM)
NMRA = "A. e e. %s %s" % (NF, NM(KRTe("e"), YR))
NMLA = "A. j e. %s %s" % (Mm, RLB("j"))
KMNMYR_H = k48c.KMSCPR_H
KMNMYR_C = "( %s /\\ %s /\\ %s )" % (YRP, NMRA, NMLA)
_src = inspect.getsource(k48c.gen_kmindscpr)
_cut = '    nmla = ral_intro(p, c, "j", MV, Mm, RLB, pnl)\n'
_h1 = '    p = P("kmindscpr", "An environment extended by a mutual block whose types mention only declared names and the block\'s own names is scoped ( ` kindscpr ` for a mutual block).")\n'
_h2 = '    p = P("kmnmyr", "The first part of ` kmindscpr ` : the old names with the names of a mutual block form a set of natural numbers, and the types of the recursors and the sides and types of the iota rules mention only these names.")\n'
for _a in (_cut, _h1, "def gen_kmindscpr():"):
    assert _src.count(_a) == 1, _a
_src = _src[:_src.index(_cut) + len(_cut)] + '    c.st("3jca", [yrP, nmra, nmla], KMNMYR_C)\n    p.done()\n'
_src = _src.replace(_h1, _h2).replace("def gen_kmindscpr():", "def gen_kmnmyr():")
_ns = dict(vars(k48c))
_ns["KMNMYR_C"] = KMNMYR_C
exec(_src, _ns)
gen_kmnmyr = _ns["gen_kmnmyr"]

# ------------------------------------------------------------------ kndscp : the environment after a nested step is scoped
MPKO = "( r' e. %s |-> %s )" % (ORC, Ks("r'"))
YN1 = "( %s u. ran %s )" % (YNEW, MPKO)
YN = "( %s u. ran %s )" % (YN1, MPR)
YRD = tsub(YR, {"Y": DE})
YC2 = "( ( %s u. ran %s ) u. ran %s )" % (DE, MPI, MPK)
YI2 = "( %s u. ran %s )" % (DE, MPI)
assert YRD == "( %s u. ran %s )" % (YC2, MPR)
assert YNEW == "( %s u. %s )" % (DE, RANN) and MPN == "( %s e. N |-> %s )" % (TN, Ie(TN))
assert ORC == "{ e1 e. %s | %s e. N }" % (Mm, Os("e1"))
assert k45d.FORM == "A. e e. %s %s" % (NF, k45d.BDF("e"))
YY = "%s C_ %s" % (DE, DE)
KMSD_t = tinst(KMNMYR_H, {"Y": DE})
KMNMYRD = tsub(KMNMYR_C, {"Y": DE})
NMRAD, NMLAD = tsub(NMRA, {"Y": DE}), tsub(NMLA, {"Y": DE})
RLBD = lambda j: tsub(RLB(j), {"Y": DE})
CNM = "A. j1 e. %s %s" % (ORC, NM('( C" ` j1 )', YNEW))
NMAN = "A. e e. N %s" % NM(Ae("e"), YNEW)
MDQ = "M' e. ~P ( _om X. LW )"
RTK = "A. t1 e. %s ( D KMrt t1 ) e. KEx" % NF
KND_L = []
for _x in [l for l in leaves(KMSD_t) if l != YY] + list(k52a.CLRM_L) + [H_NS, "N e. _V", H_ED, CNM, CJK, NMAN, MDQ, H_85, H_MF, H_MD, H_TC, MCD, MCE, TCK, RTK]:
    if _x not in KND_L:
        KND_L.append(_x)
KNDSCP_H = grp(KND_L)
KNDSCP_C = "%s e. KScp" % EXTN
A1N = "( ( 1st ` E ) u. %s )" % XN1
assert EXTN == "<. %s , ( ( 2nd ` E ) u. %s ) >." % (A1N, XN2)
DA = "dom %s" % A1N
U2N = "( %s u. %s )" % (XNF, XNC)
assert XN1 == "( %s u. %s )" % (U2N, XNR)
SBK = {"W": YN, "X": XN1, "Z": XN2}
assert tsub(KSCPEXT_C, SBK) == KNDSCP_C
SBR = {"M": "M'", "Y": YRD, "Z": YN}
KRA_t = tinst(k87l.KA, SBR)
KRH = lambda w: (KRA_t, "%s e. KEx" % w)
KRP = lambda w: tsub(k87l.PH("A"), dict(SBR, A=w))
EFn = lambda e: "<. %s , <. L , %s >. >." % (Ie(e), Ae(e))
ECn = lambda j: "<. %s , <. L , ( C\" ` %s ) >. >." % (Ks(j), j)
ERn = lambda e: "<. ( R ` %s ) , <. %s , %s >. >." % (e, LR, TRp(KRTe(e)))
ELn = lambda j: "<. %s , <. %s , <. %s , %s >. >. >." % (LR, TRp(RLj(j)), TRp(RHj(j)), TRp(RYj(j)))
assert XNF == "ran ( e e. N |-> %s )" % EFn("e") and XNC == "ran ( j e. %s |-> %s )" % (ORC, ECn("j"))
assert XNR == "ran ( e e. %s |-> %s )" % (NF, ERn("e")) and XN2 == "ran ( j e. %s |-> %s )" % (Mm, ELn("j"))


def rmem(p, c, v, dom, EB, j, jl, xV):
    """( c.H -> EB(j) e. ran ( v e. dom |-> EB(v) ) ) from jl : ( c.H -> j e. dom ) , xV : |- EB(j) e. _V"""
    MP = "( %s e. %s |-> %s )" % (v, dom, EB(v))
    K0 = EB(j)
    EQ = "( %s e. ran %s <-> E. %s e. %s %s = %s )" % (K0, MP, v, dom, K0, EB(v))
    er = p.st("ax-mp", [xV, p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> %s )" % (K0, EQ))], EQ)
    ex = c.st("sylancl", [jl, p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("rspcev", [p.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (v, j, K0, EB(v), K0, K0))],
                                                                         "( ( %s e. %s /\\ %s = %s ) -> E. %s e. %s %s = %s )" % (j, dom, K0, K0, v, dom, K0, EB(v)))],
               "E. %s e. %s %s = %s" % (v, dom, K0, EB(v)))
    return c.st("mpbird", [ex, c.st("a1i", [er], EQ)], "%s e. ran %s" % (K0, MP))


def from_rn(p, cn, x, xV, v, dom, EB, CV, prove, G):
    """( cn.H -> G ) from cn's hypothesis x e. ran ( v e. dom |-> EB(v) ) ( xV : |- x e. _V ) and prove(ce, chain) : ( ce.H -> G ) in ce = cn + CV e. dom + x = EB(CV)"""
    RN = "ran ( %s e. %s |-> %s )" % (v, dom, EB(v))
    MP = RN[4:]
    EQ = "( %s e. %s <-> E. %s e. %s %s = %s )" % (x, RN, v, dom, x, EB(v))
    el = p.st("ax-mp", [xV, p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> %s )" % (x, EQ))], EQ)
    cv = p.st("cbvrexvw", [p.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (v, CV, x, EB(v), x, EB(CV)))], "( E. %s e. %s %s = %s <-> E. %s e. %s %s = %s )" % (v, dom, x, EB(v), CV, dom, x, EB(CV)))
    ex = cn.st("sylib", [cn.st("sylib", [cn.get("%s e. %s" % (x, RN)), el], "E. %s e. %s %s = %s" % (v, dom, x, EB(v))), cv], "E. %s e. %s %s = %s" % (CV, dom, x, EB(CV)))
    cm = Ctx(p, (cn.t, "%s e. %s" % (CV, dom)))
    ce = Ctx(p, (cm.t, "%s = %s" % (x, EB(CV))))
    g = prove(ce, [cm.H, ce.H])
    return cn.st("mpd", [ex, p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( %s = %s -> %s ) )" % (cm.H, x, EB(CV), G))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cn.H, CV, dom, x, EB(CV), G))], G)


def ent_case(p, cc, chain, ENT, xs, RN, v, dom, EJ, ys, hyp_lab, hyp_fn, GF, args, CV):
    """( cc.H -> GF(args) ) from cc's hypothesis ENT e. RN , RN = ran ( v e. dom |-> EJ(v) ) , ENT the nested pair of the setvars xs ,
    hyp_lab : ( chain[0] -> A. v e. dom hyp_fn(v) ) with hyp_fn(v) the goal at the components ys(v) of EJ(v)"""
    def prove(ce, ch2):
        ysv = ys(CV)
        eqs = ent_eq(p, ce, ce.get("%s = %s" % (ENT, EJ(CV))), xs, ysv)
        hc = rsp_at(p, ce, v, CV, dom, hyp_fn, up(p, hyp_lab, "A. %s e. %s %s" % (v, dom, hyp_fn(v)), chain + ch2), ce.get("%s e. %s" % (CV, dom)))
        idx = [xs.index(a) for a in args]
        return subst_goal(p, ce, hc, GF, args, [ysv[i] for i in idx], [eqs[i] for i in idx])
    return from_rn(p, cc, ENT, p.st("opex", [], "%s e. _V" % ENT), v, dom, EJ, CV, prove, GF(*args))


def sets(p, c, nVl):
    """( c.H -> XN1 e. _V ) and ( c.H -> XN2 e. _V ) from nVl : ( c.H -> N e. _V )"""
    nV = p.st("dmex", [p.st("fvex", [], "( 1st ` D ) e. _V")], "%s e. _V" % NF)
    mV = p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` D ) ) e. _V")], "%s e. _V" % Mm)
    oV = p.st("rabex", [mV], "%s e. _V" % ORC)
    rn = lambda X, dV: p.st("rnex", [p.st("mptex", [dV], "%s e. _V" % X[4:])], "%s e. _V" % X)
    mpN = c.st("syl", [nVl, p.st("mptexg", [], "( N e. _V -> %s e. _V )" % XNF[4:])], "%s e. _V" % XNF[4:])
    fV = c.st("syl", [mpN, p.st("rnexg", [], "( %s e. _V -> %s e. _V )" % (XNF[4:], XNF))], "%s e. _V" % XNF)
    u2V = c.st("unexd", [fV, c.st("a1i", [rn(XNC, oV)], "%s e. _V" % XNC)], "%s e. _V" % U2N)
    x1V = c.st("unexd", [u2V, c.st("a1i", [rn(XNR, nV)], "%s e. _V" % XNR)], "%s e. _V" % XN1)
    x2V = c.st("a1i", [rn(XN2, mV)], "%s e. _V" % XN2)
    return x1V, x2V


def new_entries(p, c, CV, hf, HFb, hc, HCb, hr, HRb, hl, HLb, GF1, GF3):
    """the hypotheses of kscpext and kclext about the new entries: ( c.H -> A. p0 ... ( ENT e. XN1 -> GF1 ( r0 ) ) ) and the rules' ( ... GF3 ( d0 , g0 , r0 ) )"""
    ENT = "<. p0 , <. q0 , r0 >. >."
    cq = Ctx(p, (c.t, ("p0 e. _om", "q0 e. _om", "r0 e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. %s" % (ENT, XN1)))
    chi = [c.H, cq.H, ci.H]
    GX = GF1("r0")
    XS = ["p0", "q0", "r0"]
    un = ci.st("sylib", [ci.get("%s e. %s" % (ENT, XN1)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENT, XN1, ENT, U2N, ENT, XNR))], "( %s e. %s \\/ %s e. %s )" % (ENT, U2N, ENT, XNR))
    cu = Ctx(p, (ci.t, "%s e. %s" % (ENT, U2N)))
    un2 = cu.st("sylib", [cu.get("%s e. %s" % (ENT, U2N)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENT, U2N, ENT, XNF, ENT, XNC))], "( %s e. %s \\/ %s e. %s )" % (ENT, XNF, ENT, XNC))
    cf = Ctx(p, (cu.t, "%s e. %s" % (ENT, XNF)))
    gF = ent_case(p, cf, chi + [cu.H, cf.H], ENT, XS, XNF, "e", "N", EFn, lambda e: [Ie(e), "L", Ae(e)], hf, HFb, GF1, ["r0"], CV)
    cc_ = Ctx(p, (cu.t, "%s e. %s" % (ENT, XNC)))
    gC = ent_case(p, cc_, chi + [cu.H, cc_.H], ENT, XS, XNC, "j", ORC, ECn, lambda j: [Ks(j), "L", '( C" ` %s )' % j], hc, HCb, GF1, ["r0"], CV)
    gU = cu.st("mpjaod", [p.st("ex", [gF], "( %s -> ( %s e. %s -> %s ) )" % (cu.H, ENT, XNF, GX)), p.st("ex", [gC], "( %s -> ( %s e. %s -> %s ) )" % (cu.H, ENT, XNC, GX)), un2], GX)
    cr = Ctx(p, (ci.t, "%s e. %s" % (ENT, XNR)))
    gR = ent_case(p, cr, chi + [cr.H], ENT, XS, XNR, "e", NF, ERn, lambda e: ["( R ` %s )" % e, LR, TRp(KRTe(e))], hr, HRb, GF1, ["r0"], CV)
    gI = ci.st("mpjaod", [p.st("ex", [gU], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT, U2N, GX)), p.st("ex", [gR], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT, XNR, GX)), un], GX)
    NXs = "A. p0 e. _om A. q0 e. _om A. r0 e. KEx ( %s e. %s -> %s )" % (ENT, XN1, GX)
    nx = p.st("ralrimivvva", [p.st("ex", [gI], "( %s -> ( %s e. %s -> %s ) )" % (cq.H, ENT, XN1, GX))], "( %s -> %s )" % (c.H, NXs))
    ENT2 = "<. q0 , <. d0 , <. g0 , r0 >. >. >."
    cq3 = Ctx(p, (c.t, ("q0 e. _om", "d0 e. KEx", "g0 e. KEx")))
    cq4 = Ctx(p, (cq3.t, "r0 e. KEx"))
    cl = Ctx(p, (cq4.t, "%s e. %s" % (ENT2, XN2)))
    G3L = GF3("d0", "g0", "r0")
    gL = ent_case(p, cl, [c.H, cq3.H, cq4.H, cl.H], ENT2, ["q0", "d0", "g0", "r0"], XN2, "j", Mm, ELn, lambda j: [LR, TRp(RLj(j)), TRp(RHj(j)), TRp(RYj(j))], hl, HLb, GF3, ["d0", "g0", "r0"], CV)
    BODY2 = "( %s e. %s -> %s )" % (ENT2, XN2, G3L)
    r1 = p.st("ralrimiva", [p.st("ex", [gL], "( %s -> %s )" % (cq4.H, BODY2))], "( %s -> A. r0 e. KEx %s )" % (cq3.H, BODY2))
    NZs = "A. q0 e. _om A. d0 e. KEx A. g0 e. KEx A. r0 e. KEx %s" % BODY2
    nz = p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, NZs))
    return (NXs, nx), (NZs, nz)


def gen_kndscp():
    p = P("kndscp", "The environment after a nested step is scoped: its new types and rules mention only the old names, the original formers' and constructors' names and the recursors' names.")
    c = Ctx(p, KNDSCP_H)
    g = c.get
    used = set(c.H.split()) | set(KNDSCP_C.split())
    for v_ in ("p0", "q0", "r0", "d0", "g0"):
        assert v_ not in used, v_
    FV = [v for v in ("k1", "v1", "p1", "q1", "y1", "z1", "x1", "w1", "g1", "h1") if v not in used]
    OV, CV = FV[:2]
    om = lambda x: "%s e. _om" % x
    lift = lambda lab, x, ch: up(p, lab, x, ch)
    # the names YN : a set of natural numbers containing the old names and YNEW
    ynewP = kasm.apply(p, c, "kynpw", KYNPW_H, KYNPW_C, {})
    ynewO = c.st("syl", [ynewP, p.st("elpwi", [], "( %s -> %s C_ _om )" % (KYNPW_C, YNEW))], "%s C_ _om" % YNEW)
    orcss = p.st("ssrab2", [], "%s C_ %s" % (ORC, Mm))

    def pko(c2):
        jM = c2.st("sseldd", [c2.st("a1i", [orcss], "%s C_ %s" % (ORC, Mm)), c2.get("%s e. %s" % (CV, ORC))], "%s e. %s" % (CV, Mm))
        gcj = rsp_at(p, c2, "j'", CV, Mm, GCo, c2.get(GC), jM)
        return c2.st("simp1d", [c2.st("simprd", [gcj], conj_split(GCo(CV))[1])], om(Ks(CV)))
    koO = rn_sub(p, c, MPKO, ORC, ral_intro(p, c, "r'", CV, ORC, lambda j: om(Ks(j)), pko), "r'")
    yn1O = un_om(p, c, YNEW, "ran %s" % MPKO, ynewO, koO)
    ynO = un_om(p, c, YN1, "ran %s" % MPR, yn1O, rn_sub(p, c, MPR, NF, g(k52a.RA), "e"))
    ynP = pm_of(p, c, YN, ynO)
    s1 = p.st("ssun1", [], "%s C_ %s" % (YNEW, YN1))
    s2 = p.st("ssun1", [], "%s C_ %s" % (YN1, YN))
    s12 = p.st("sstri", [s1, s2], "%s C_ %s" % (YNEW, YN))
    ynewYN = c.st("a1i", [s12], "%s C_ %s" % (YNEW, YN))
    deYN = c.st("a1i", [p.st("sstri", [p.st("ssun1", [], "%s C_ %s" % (DE, YNEW)), s12], "%s C_ %s" % (DE, YN))], "%s C_ %s" % (DE, YN))
    rnYN = c.st("a1i", [p.st("sstri", [p.st("ssun2", [], "%s C_ %s" % (RANN, YNEW)), s12], "%s C_ %s" % (RANN, YN))], "%s C_ %s" % (RANN, YN))
    koYN = c.st("a1i", [p.st("sstri", [p.st("ssun2", [], "ran %s C_ %s" % (MPKO, YN1)), s2], "ran %s C_ %s" % (MPKO, YN))], "ran %s C_ %s" % (MPKO, YN))
    mrYN = c.st("a1i", [p.st("ssun2", [], "ran %s C_ %s" % (MPR, YN))], "ran %s C_ %s" % (MPR, YN))
    # the names facts of the auxiliary block at the old names
    yy = c.st("a1i", [p.st("ssid", [], YY)], YY)
    km = kasm.apply(p, c, "kmnmyr", KMSD_t, KMNMYRD, {YY: yy})
    yrdP = c.st("simp1d", [km], "%s e. %s" % (YRD, PM))
    nmra = c.st("simp2d", [km], NMRAD)
    nmla = c.st("simp3d", [km], NMLAD)
    # the templates mention only old names and the original formers' names
    NMT0 = "A. k e. dom M' %s" % NM("( M' ` k )", YNEW)

    def pmd(c2):
        kin = c2.get("%s e. dom M'" % OV)
        ch2 = [c.H, c2.H]
        dx = rsp_at(p, c2, "k", OV, "dom M'", DXb, lift(g(H_MD), H_MD, ch2), kin)
        concl = NM("( M' ` %s )" % OV, YNEW)
        EB = lambda e: "( -. %s e. N /\\ %s = %s )" % (e, OV, Ie(e))
        JB = lambda j: "( -. %s e. N /\\ %s = %s )" % (Os(j), OV, Ks(j))

        def ecase(cv2, ch):
            b = cv2.get(EB(CV))
            nN = cv2.st("simpld", [b], "-. %s e. N" % CV)
            kI = cv2.st("simprd", [b], "%s = %s" % (OV, Ie(CV)))
            fF = cv2.get("%s e. %s" % (CV, NF))
            mf = cv2.st("mpd", [nN, rsp_at(p, cv2, "t", CV, NF, MFb, lift(g(H_MF), H_MF, ch), fF)], "( %s e. dom M' /\\ ( M' ` %s ) = ( C ` %s ) )" % (Ie(CV), Ie(CV), CV))
            mC = cv2.st("simprd", [mf], "( M' ` %s ) = ( C ` %s )" % (Ie(CV), CV))
            tc = cv2.st("mpd", [nN, rsp_at(p, cv2, "t", CV, NF, TCb, lift(g(H_TC), H_TC, ch), fF)], TCb(CV)[len("( -. %s e. N -> " % CV):-2])
            nC = cv2.st("simp3d", [tc], NM("( C ` %s )" % CV, YNEW))
            eq = cv2.st("eqtrd", [cv2.st("fveq2d", [kI], "( M' ` %s ) = ( M' ` %s )" % (OV, Ie(CV))), mC], "( M' ` %s ) = ( C ` %s )" % (OV, CV))
            return cv2.st("eqtrd", [nm_eq(p, cv2, eq, "( M' ` %s )" % OV, "( C ` %s )" % CV, YNEW), nC], concl)

        def jcase(cv2, ch):
            b = cv2.get(JB(CV))
            nN = cv2.st("simpld", [b], "-. %s e. N" % Os(CV))
            kK = cv2.st("simprd", [b], "%s = %s" % (OV, Ks(CV)))
            jM = cv2.get("%s e. %s" % (CV, Mm))
            me = cv2.st("mpd", [nN, rsp_at(p, cv2, "j1", CV, Mm, lambda j: "( -. %s e. N -> ( M' ` %s ) = %s )" % (Os(j), Ks(j), TPLC(j)), lift(g(MCE), MCE, ch), jM)], "( M' ` %s ) = %s" % (Ks(CV), TPLC(CV)))
            tk = cv2.st("mpd", [nN, rsp_at(p, cv2, "j1", CV, Mm, lambda j: "( -. %s e. N -> ( %s e. KEx /\\ %s ) )" % (Os(j), TPLC(j), NM(TPLC(j), YNEW)), lift(g(TCK), TCK, ch), jM)],
                        "( %s e. KEx /\\ %s )" % (TPLC(CV), NM(TPLC(CV), YNEW)))
            nT = cv2.st("simprd", [tk], NM(TPLC(CV), YNEW))
            eq = cv2.st("eqtrd", [cv2.st("fveq2d", [kK], "( M' ` %s ) = ( M' ` %s )" % (OV, Ks(CV))), me], "( M' ` %s ) = %s" % (OV, TPLC(CV)))
            return cv2.st("eqtrd", [nm_eq(p, cv2, eq, "( M' ` %s )" % OV, TPLC(CV), YNEW), nT], concl)
        out = []
        for (var, dom, B, case) in (("e", NF, EB, ecase), ("j", Mm, JB, jcase)):
            cv1 = Ctx(p, (c2.t, "%s e. %s" % (CV, dom)))
            cv2 = Ctx(p, (cv1.t, B(CV)))
            lab = case(cv2, ch2 + [cv1.H, cv2.H])
            im = p.st("ex", [lab], "( %s -> ( %s -> %s ) )" % (cv1.H, B(CV), concl))
            rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c2.H, CV, dom, B(CV), concl))
            cbv = p.st("cbvrexvw", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (var, CV, B(var), B(CV)))], "( E. %s e. %s %s <-> E. %s e. %s %s )" % (var, dom, B(var), CV, dom, B(CV)))
            out.append(c2.st("biimtrid", [cbv, rl], "( E. %s e. %s %s -> %s )" % (var, dom, B(var), concl)))
        jo = c2.st("jaod", out, "( %s -> %s )" % (DXb(OV), concl))
        return c2.st("mpd", [dx, jo], concl)
    nmt0 = ral_intro(p, c, "k", OV, "dom M'", lambda k: NM("( M' ` %s )" % k, YNEW), pmd)
    # the hypotheses of krstnm at the templates M' , from the auxiliary names YRD to YN
    tmo = cbv_all(p, c, g(H_85), "dom M'", lambda x: "( M' ` %s ) e. KEx" % x, "k", "o")

    def pnt(c2):
        ch2 = [c.H, c2.H]
        kin = c2.get("%s e. dom M'" % OV)
        nd = rsp_at(p, c2, "k", OV, "dom M'", lambda k: NM("( M' ` %s )" % k, YNEW), lift(nmt0, NMT0, ch2), kin)
        mk = rsp_at(p, c2, "k", OV, "dom M'", lambda k: "( M' ` %s ) e. KEx" % k, lift(g(H_85), H_85, ch2), kin)
        return knmss_at(p, c2, "( M' ` %s )" % OV, mk, lift(ynewP, KYNPW_C, ch2), lift(ynP, "%s e. %s" % (YN, PM), ch2), lift(ynewYN, "%s C_ %s" % (YNEW, YN), ch2), nd, Y=YNEW, M=YN)
    nmt = ral_intro(p, c, "o", OV, "dom M'", lambda o: NM("( M' ` %s )" % o, YN), pnt)
    GZ = lambda o: "( -. %s e. dom M' -> %s e. %s )" % (o, o, YN)

    def pyz(c2):
        ch2 = [c.H, c2.H]
        G = GZ(OV)
        xV = p.st("vex", [], "%s e. _V" % OV)
        isin = lambda cc, X: cc.get("%s e. %s" % (OV, X))

        def split(cc, A_, B_):
            return cc.st("sylib", [isin(cc, "( %s u. %s )" % (A_, B_)), p.st("elun", [], "( %s e. ( %s u. %s ) <-> ( %s e. %s \\/ %s e. %s ) )" % (OV, A_, B_, OV, A_, OV, B_))],
                         "( %s e. %s \\/ %s e. %s )" % (OV, A_, OV, B_))

        def join(cc, A_, B_, la, lb, un):
            ia = p.st("ex", [la], "( %s -> ( %s e. %s -> %s ) )" % (cc.H, OV, A_, G))
            ib = p.st("ex", [lb], "( %s -> ( %s e. %s -> %s ) )" % (cc.H, OV, B_, G))
            return cc.st("mpjaod", [ia, ib, un], G)

        def in_yn(cc, ch, ss_lab, X):
            y = cc.st("sseldd", [lift(ss_lab, "%s C_ %s" % (X, YN), ch), isin(cc, X)], "%s e. %s" % (OV, YN))
            return cc.st("a1d", [y], G)

        def by_dom(cc, x_eq, dmlab, x):
            d = cc.st("eqeltrd", [x_eq, dmlab], "%s e. dom M'" % OV)
            return cc.st("pm2.24d", [d], G)
        cR = Ctx(p, (c2.t, "%s e. ran %s" % (OV, MPR)))
        gR = in_yn(cR, ch2 + [cR.H], mrYN, "ran %s" % MPR)
        cA = Ctx(p, (c2.t, "%s e. %s" % (OV, YC2)))
        cI2 = Ctx(p, (cA.t, "%s e. %s" % (OV, YI2)))
        cD = Ctx(p, (cI2.t, "%s e. %s" % (OV, DE)))
        gD = in_yn(cD, ch2 + [cA.H, cI2.H, cD.H], deYN, DE)
        cI = Ctx(p, (cI2.t, "%s e. ran %s" % (OV, MPI)))
        chI = ch2 + [cA.H, cI2.H, cI.H]

        def prI(ce, chx):
            ch = chI + chx
            eqI = ce.get("%s = %s" % (OV, Ie(CV)))
            fF = ce.get("%s e. %s" % (CV, NF))
            cy = Ctx(p, (ce.t, "%s e. N" % CV))
            rm = rmem(p, cy, TN, "N", Ie, CV, cy.get("%s e. N" % CV), p.st("fvex", [], "%s e. _V" % Ie(CV)))
            on = cy.st("eqeltrd", [lift(eqI, "%s = %s" % (OV, Ie(CV)), [ce.H, cy.H]), rm], "%s e. %s" % (OV, RANN))
            gy = cy.st("a1d", [cy.st("sseldd", [lift(rnYN, "%s C_ %s" % (RANN, YN), ch + [cy.H]), on], "%s e. %s" % (OV, YN))], G)
            cn = Ctx(p, (ce.t, "-. %s e. N" % CV))
            mf = cn.st("mpd", [cn.get("-. %s e. N" % CV), rsp_at(p, cn, "t", CV, NF, MFb, lift(g(H_MF), H_MF, ch + [cn.H]), lift(fF, "%s e. %s" % (CV, NF), [ce.H, cn.H]))],
                       "( %s e. dom M' /\\ ( M' ` %s ) = ( C ` %s ) )" % (Ie(CV), Ie(CV), CV))
            gn = by_dom(cn, lift(eqI, "%s = %s" % (OV, Ie(CV)), [ce.H, cn.H]), cn.st("simpld", [mf], "%s e. dom M'" % Ie(CV)), Ie(CV))
            return p.st("pm2.61dan", [gy, gn], "( %s -> %s )" % (ce.H, G))
        gI = from_rn(p, cI, OV, xV, "r'", NF, Ie, CV, prI, G)
        gI2 = join(cI2, DE, "ran %s" % MPI, gD, gI, split(cI2, DE, "ran %s" % MPI))
        cK = Ctx(p, (cA.t, "%s e. ran %s" % (OV, MPK)))
        chK = ch2 + [cA.H, cK.H]

        def prK(ce, chx):
            ch = chK + chx
            eqK = ce.get("%s = %s" % (OV, Ks(CV)))
            jM = ce.get("%s e. %s" % (CV, Mm))
            ON = "%s e. N" % Os(CV)
            cy = Ctx(p, (ce.t, ON))
            elr = p.st("elrab", [p.st("!cong", [], "( e1 = %s -> ( %s e. N <-> %s ) )" % (CV, Os("e1"), ON))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (CV, ORC, CV, Mm, ON))
            jO = cy.st("mpbird", [cy.st("jca", [lift(jM, "%s e. %s" % (CV, Mm), [ce.H, cy.H]), cy.get(ON)], "( %s e. %s /\\ %s )" % (CV, Mm, ON)), cy.st("a1i", [elr], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (CV, ORC, CV, Mm, ON))],
                         "%s e. %s" % (CV, ORC))
            rm = ran_mem(p, cy, MPKO, ORC, CV, jO)
            on = cy.st("eqeltrd", [lift(eqK, "%s = %s" % (OV, Ks(CV)), [ce.H, cy.H]), rm], "%s e. ran %s" % (OV, MPKO))
            gy = cy.st("a1d", [cy.st("sseldd", [lift(koYN, "ran %s C_ %s" % (MPKO, YN), ch + [cy.H]), on], "%s e. %s" % (OV, YN))], G)
            cn = Ctx(p, (ce.t, "-. %s" % ON))
            kd = cn.st("mpd", [cn.get("-. %s" % ON), rsp_at(p, cn, "j1", CV, Mm, lambda j: "( -. %s e. N -> %s e. dom M' )" % (Os(j), Ks(j)), lift(g(MCD), MCD, ch + [cn.H]), lift(jM, "%s e. %s" % (CV, Mm), [ce.H, cn.H]))],
                       "%s e. dom M'" % Ks(CV))
            gn = by_dom(cn, lift(eqK, "%s = %s" % (OV, Ks(CV)), [ce.H, cn.H]), kd, Ks(CV))
            return p.st("pm2.61dan", [gy, gn], "( %s -> %s )" % (ce.H, G))
        gK = from_rn(p, cK, OV, xV, "r'", Mm, Ks, CV, prK, G)
        gA = join(cA, YI2, "ran %s" % MPK, gI2, gK, split(cA, YI2, "ran %s" % MPK))
        return join(c2, YC2, "ran %s" % MPR, gA, gR, split(c2, YC2, "ran %s" % MPR))
    yz = ral_intro(p, c, "o", OV, YRD, GZ, pyz)
    KRF = {}
    for (k_, v_) in zip(leaves(KRA_t), [g(MDQ), tmo, nmt, yz, yrdP, ynP]):
        KRF[k_] = v_
    assert leaves(KRA_t)[1] == "A. o e. dom M' ( M' ` o ) e. KEx" and leaves(KRA_t)[2] == "A. o e. dom M' %s" % NM("( M' ` o )", YN)

    def restored(c2, ch2, w, wK, nmw):
        """( c2.H -> NM ( restored w , YN ) ) from w e. KEx and NM ( w , YRD )"""
        f = {k_: lift(v_, k_, ch2) for k_, v_ in KRF.items()}
        f["%s e. KEx" % w] = wK
        kr = kasm.apply(p, c2, "krstnm", KRH(w), KRP(w), f)
        return c2.st("mpd", [nmw, kr], NM(TRp(w), YN))
    # the new entries' types and the rules' sides and types mention only names in YN
    HFb = lambda e: NM(Ae(e), YN)

    def phf(c2):
        ch2 = [c.H, c2.H]
        eN = c2.get("%s e. N" % CV)
        nmy = rsp_at(p, c2, "e", CV, "N", lambda e: NM(Ae(e), YNEW), c2.get(NMAN), eN)
        fF = c2.st("sseldd", [c2.get(H_NS), eN], "%s e. %s" % (CV, NF))
        bd = rsp_at(p, c2, "e", CV, NF, k45d.BDF, c2.get(k45d.FORM), fF)
        aK = c2.st("simp1d", [bd], "%s e. KEx" % Ae(CV))
        return knmss_at(p, c2, Ae(CV), aK, lift(ynewP, KYNPW_C, ch2), lift(ynP, "%s e. %s" % (YN, PM), ch2), lift(ynewYN, "%s C_ %s" % (YNEW, YN), ch2), nmy, Y=YNEW, M=YN)
    hf = ral_intro(p, c, "e", CV, "N", HFb, phf)
    HCb = lambda j: NM('( C" ` %s )' % j, YN)

    def phc(c2):
        ch2 = [c.H, c2.H]
        jO = c2.get("%s e. %s" % (CV, ORC))
        nmy = rsp_at(p, c2, "j1", CV, ORC, lambda j: NM('( C" ` %s )' % j, YNEW), c2.get(CNM), jO)
        cK = rsp_at(p, c2, "j1", CV, ORC, lambda j: '( C" ` %s ) e. KEx' % j, c2.get(CJK), jO)
        return knmss_at(p, c2, '( C" ` %s )' % CV, cK, lift(ynewP, KYNPW_C, ch2), lift(ynP, "%s e. %s" % (YN, PM), ch2), lift(ynewYN, "%s C_ %s" % (YNEW, YN), ch2), nmy, Y=YNEW, M=YN)
    hc = ral_intro(p, c, "j", CV, ORC, HCb, phc)
    HRb = lambda e: NM(TRp(KRTe(e)), YN)

    def phr(c2):
        ch2 = [c.H, c2.H]
        fF = c2.get("%s e. %s" % (CV, NF))
        rK = rsp_at(p, c2, "t1", CV, NF, lambda t: "%s e. KEx" % KRTe(t), c2.get(RTK), fF)
        nr = rsp_at(p, c2, "e", CV, NF, lambda e: NM(KRTe(e), YRD), lift(nmra, NMRAD, ch2), fF)
        return restored(c2, ch2, KRTe(CV), rK, nr)
    hr = ral_intro(p, c, "e", CV, NF, HRb, phr)
    zf = k52a.zfs(p, c)
    HLb = lambda j: "( %s /\\ %s /\\ %s )" % (NM(TRp(RLj(j)), YN), NM(TRp(RHj(j)), YN), NM(TRp(RYj(j)), YN))

    def phl(c2):
        ch2 = [c.H, c2.H]
        jM = c2.get("%s e. %s" % (CV, Mm))
        kcs = k52a.rule_kc(p, c2, ch2, zf, CV, jM)
        nb = rsp_at(p, c2, "j", CV, Mm, RLBD, lift(nmla, NMLAD, ch2), jM)
        out = []
        for (X, kc, r_) in ((RLj(CV), kcs[0], "simp1d"), (RHj(CV), kcs[1], "simp2d"), (RYj(CV), kcs[2], "simp3d")):
            xK = c2.st("simpld", [kc], "%s e. KEx" % X)
            out.append(restored(c2, ch2, X, xK, c2.st(r_, [nb], NM(X, YRD))))
        return c2.st("3jca", out, HLb(CV))
    hl = ral_intro(p, c, "j", CV, Mm, HLb, phl)
    GF3 = lambda a, b, r: "( %s /\\ %s /\\ %s )" % (NM(a, YN), NM(b, YN), NM(r, YN))
    (NXs, nx), (NZs, nz) = new_entries(p, c, CV, hf, HFb, hc, HCb, hr, HRb, hl, HLb, lambda r: NM(r, YN), GF3)
    # the new names are declared in the extension
    def in_da(cc, n, rest, ent_x, which):
        E2 = "<. %s , %s >." % (n, rest)
        if which == "R":
            x1 = cc.st("syl", [ent_x, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (E2, XNR, E2, XN1))], "%s e. %s" % (E2, XN1))
        else:
            X2 = XNF if which == "F" else XNC
            u = cc.st("syl", [ent_x, p.st("elun1" if which == "F" else "elun2", [], "( %s e. %s -> %s e. %s )" % (E2, X2, E2, U2N))], "%s e. %s" % (E2, U2N))
            x1 = cc.st("syl", [u, p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (E2, U2N, E2, XN1))], "%s e. %s" % (E2, XN1))
        a1 = cc.st("syl", [x1, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (E2, XN1, E2, A1N))], "%s e. %s" % (E2, A1N))
        im = cc.st("opeldmd", [cc.st("a1i", [p.st("fvex", [], "%s e. _V" % n)], "%s e. _V" % n), cc.st("a1i", [p.st("opex", [], "%s e. _V" % rest)], "%s e. _V" % rest)], "( %s e. %s -> %s e. %s )" % (E2, A1N, n, DA))
        return cc.st("mpd", [a1, im], "%s e. %s" % (n, DA))

    def pdf(c2):
        return in_da(c2, Ie(CV), "<. L , %s >." % Ae(CV), k48c.ran_in(p, c2, "e", "N", EFn, CV, c2.get("%s e. N" % CV)), "F")

    def pdc(c2):
        return in_da(c2, Ks(CV), '<. L , ( C" ` %s ) >.' % CV, k48c.ran_in(p, c2, "j", ORC, ECn, CV, c2.get("%s e. %s" % (CV, ORC))), "C")

    def pdr(c2):
        return in_da(c2, "( R ` %s )" % CV, "<. %s , %s >." % (LR, TRp(KRTe(CV))), k48c.ran_in(p, c2, "e", NF, ERn, CV, c2.get("%s e. %s" % (CV, NF))), "R")
    rss = lambda MP, dom, v, body, prove: c.st("syl", [ral_intro(p, c, v, CV, dom, lambda x: "%s e. %s" % (body(x), DA), prove),
                                                       p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( A. %s e. %s %s e. %s -> ran %s C_ %s )" % (v, dom, body(v), DA, MP, DA))], "ran %s C_ %s" % (MP, DA))
    dmE = c.st("a1i", [p.st("ax-mp", [p.st("ssun1", [], "( 1st ` E ) C_ %s" % A1N), p.st("dmss", [], "( ( 1st ` E ) C_ %s -> %s C_ %s )" % (A1N, DE, DA))], "%s C_ %s" % (DE, DA))], "%s C_ %s" % (DE, DA))
    w1 = c.st("unssd", [dmE, rss(MPN, "N", TN, Ie, pdf)], "%s C_ %s" % (YNEW, DA))
    w2 = c.st("unssd", [w1, rss(MPKO, ORC, "r'", Ks, pdc)], "%s C_ %s" % (YN1, DA))
    wD = c.st("unssd", [w2, rss(MPR, NF, "r'", lambda e: "( R ` %s )" % e, pdr)], "%s C_ %s" % (YN, DA))
    x1V, x2V = sets(p, c, c.get("N e. _V"))
    KH = tinst(KSCPEXT_H, SBK)
    fk = {"%s e. ~P _om" % YN: ynP, "%s C_ %s" % (YN, DA): wD, "%s e. _V" % XN1: x1V, "%s e. _V" % XN2: x2V, NXs: nx, NZs: nz}
    assert set(leaves(KH)) == set(fk) | {"E e. KScp"}, [x[:100] for x in set(leaves(KH)) ^ (set(fk) | {"E e. KScp"})]
    kasm.apply(p, c, "kscpext", KH, KNDSCP_C, fk)
    p.done()


if __name__ == "__main__":
    gen_kscpext()
    gen_kmnmyr()
    gen_kndscp()
    open("k87m.msrc", "w").write("\n".join(kh.L) + "\n")
