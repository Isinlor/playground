#!/usr/bin/env python3
"""Step 4d (k87, eighth part): the value of an inductive type former depends
only on the values of the constants that the declaration's types mention
( kvinm , for the recorded blocks of a nested declaration, whose formers'
values Step 4c's model must give through ` KVi ` ): kfsnm, the constructor
fields with matching indices ( ` KFs ` ) depend only on the constants of
the constructors' field domains and result type arguments.  The contexts
avoid the bound variables of ` KFs ` 's and ` KVi ` 's bodies
( ` o ` , ` h ` , ` i ` , ` w ` , ` s ` , ` z ` ).  Writes k87h.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, up
from k13c import rsp_at
from k15b import dpr, R0, FS, FSbody, FIfun, VIbody, VI
from k15c import lw1o, PARt
from k15d import fd_of
from k16a import BD, DM
from k16d import CUl
from k19a import NM, PM
from k20a import NMS, kcunm_at, KVCNM_H, KVCNM
from k15b import VC
from k13c import ral_intro
from k41h import NF, Os
from k44m import grp
import kn4c
from kn4c import split_q, split_bin
del kh.L[:]

Dq = dpr("D")
Aa, Pp, Qq, Mm, Co, fo, uu = Dq["A"], Dq["P"], Dq["Q"], Dq["M"], Dq["C"], Dq["f"], Dq["u"]
BDo = lambda o: BD(Co(o), Pp)
ARG = lambda o, i: "( ( ( KBd ` %s ) ` ( %s +o %s ) ) KAg %s )" % (Co(o), Pp, fo(o), i)
G3b = lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (fo(o), BDo(o), KPS(BDo(o), fo(o)))
G3o = "A. o e. %s %s" % (Mm, G3b("o"))
G3r = "A. m' e. %s %s" % (Mm, G3b("m'"))
CNMr = "A. m' e. %s %s" % (Mm, NMS(BDo("m'"), fo("m'")))
ARGKr = "A. m' e. %s A. i1 e. %s %s e. KEx" % (Mm, Qq, ARG("m'", "i1"))
ARGNr = "A. m' e. %s A. i1 e. %s %s" % (Mm, Qq, NM(ARG("m'", "i1"), "Y"))
AGo = "A. o e. Y ( T ` o ) = ( U ` o )"
AG1 = "A. u1 e. Y ( T ` u1 ) = ( U ` u1 )"
KFSNM_H = (("S e. %s" % D1, "X e. %s" % D2), (("T e. %s" % D3, "U e. %s" % D3), ("Y e. %s" % PM, AG1)), (("D e. _V", "%s e. _om" % Qq), (G3r, CNMr), (ARGKr, ARGNr)))
KFSNM_C = "%s = %s" % (FS("D", "S", "T", "X"), FS("D", "S", "U", "X"))
NPQ = "( %s +o %s )" % (Pp, Qq)
KVINM_H = (("D e. _V", "T e. %s" % D3, "U e. %s" % D3), ("Y e. %s" % PM, AG1),
           (("%s e. _om" % Qq, "%s e. _om" % Mm), (G3r, CNMr, (ARGKr, ARGNr)), (("%s e. KEx" % Aa, "%s e. _om" % NPQ, KPS(Aa, NPQ)), NMS(Aa, NPQ))))
KVINM_C = "%s = %s" % (VI("D", "T"), VI("D", "U"))
_BVS = {"o", "h", "i", "w", "s", "z"}
assert not _BVS & set(tstr(KFSNM_H).split()) and not _BVS & set(tstr(KVINM_H).split())


def ag_o(p, c):
    """( c.H -> AGo ) from AG1"""
    cb = p.st("cbvralvw", [p.st("!cong", [], "( u1 = o -> ( ( T ` u1 ) = ( U ` u1 ) <-> ( T ` o ) = ( U ` o ) ) )")], "( %s <-> %s )" % (AG1, AGo))
    return c.st("sylib", [c.get(AG1), cb], AGo)


def gen_kfsnm():
    p = P("kfsnm", "The constructor fields with matching indices depend only on the values of the constants that the constructors' field domains and result type arguments mention.")
    c = Ctx(p, KFSNM_H)
    g = c.get
    sS, sX, sT, sU, sY, sD, sQ = g("S e. %s" % D1), g("X e. %s" % D2), g("T e. %s" % D3), g("U e. %s" % D3), g("Y e. %s" % PM), g("D e. _V"), g("%s e. _om" % Qq)
    ex = lambda lab, x: c.st("elexd", [lab], "%s e. _V" % x)

    def fsv(t, tl):
        return c.st("syl22anc", [sD, ex(sS, "S"), ex(tl, t), ex(sX, "X"),
                                 p.st("kfsval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( %s e. _V /\\ X e. _V ) ) -> %s = %s )" % (t, FS("D", "S", t, "X"), FSbody("D", "S", t, "X")))],
                    "%s = %s" % (FS("D", "S", t, "X"), FSbody("D", "S", t, "X")))
    fvT, fvU = fsv("T", sT), fsv("U", sU)
    PAR = PARt("X", Qq)
    par = c.st("syl2anc", [sX, sQ, p.st("kshncl", [], "( ( X e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, Qq, PAR, D2))], "%s e. %s" % (PAR, D2))
    ago = ag_o(p, c)
    KIt = lambda o, i, t: "( ( KI ` %s ) ` <. S , <. h , %s >. >. )" % (ARG(o, i), t)
    COND = lambda o, t: "A. i e. %s %s = ( X ` i )" % (Qq, KIt(o, "i", t))
    GO = lambda o, t: "if ( %s , 1o , (/) )" % COND(o, t)
    GF = lambda o, t: "( h e. %s |-> %s )" % (D2, GO(o, t))
    INN = lambda o, t: CUl(BDo(o), fo(o), GF(o, t), PAR, "S", t)
    assert FSbody("D", "S", "T", "X") == "LamL o e. %s %s" % (Mm, INN("o", "T"))

    def po(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, x: up(p, lab, x, ch2)
        oM = c2.get("o e. %s" % Mm)
        g3 = rsp_at(p, c2, "m'", "o", Mm, G3b, c2.get(G3r), oM)
        fO, bK, kp = c2.st("simp1d", [g3], "%s e. _om" % fo("o")), c2.st("simp2d", [g3], "%s e. KEx" % BDo("o")), c2.st("simp3d", [g3], KPS(BDo("o"), fo("o")))
        nm = rsp_at(p, c2, "m'", "o", Mm, lambda o: NMS(BDo(o), fo(o)), c2.get(CNMr), oM)
        c3 = Ctx(p, (c2.t, "h e. %s" % D2))
        c4 = Ctx(p, (c3.t, "i e. %s" % Qq))
        ch4 = [c2.H, c3.H, c4.H]
        oM4 = up(p, oM, "o e. %s" % Mm, ch4)
        iQ = c4.get("i e. %s" % Qq)
        ak = rsp_at(p, c4, "i1", "i", Qq, lambda i: "%s e. KEx" % ARG("o", i), rsp_at(p, c4, "m'", "o", Mm, lambda o: "A. i1 e. %s %s e. KEx" % (Qq, ARG(o, "i1")), c4.get(ARGKr), oM4), iQ)
        an = rsp_at(p, c4, "i1", "i", Qq, lambda i: NM(ARG("o", i), "Y"), rsp_at(p, c4, "m'", "o", Mm, lambda o: "A. i1 e. %s %s" % (Qq, NM(ARG(o, "i1"), "Y")), c4.get(ARGNr), oM4), iQ)
        HK = (("%s e. KEx" % ARG("o", "i"), "Y e. %s" % PM, NM(ARG("o", "i"), "Y")), ("S e. %s" % D1, "h e. %s" % D2), (("T e. %s" % D3, "U e. %s" % D3), AGo))
        ki = kasm.apply(p, c4, "kinmo", HK, "%s = %s" % (KIt("o", "i", "T"), KIt("o", "i", "U")),
                        {"%s e. KEx" % ARG("o", "i"): ak, NM(ARG("o", "i"), "Y"): an, AGo: up(p, ago, AGo, [c.H] + ch4)})
        bi = c4.st("eqeq1d", [ki], "( %s = ( X ` i ) <-> %s = ( X ` i ) )" % (KIt("o", "i", "T"), KIt("o", "i", "U")))
        rb = p.st("ralbidva", [bi], "( %s -> ( %s <-> %s ) )" % (c3.H, COND("o", "T"), COND("o", "U")))
        ib = c3.st("ifbid", [rb], "%s = %s" % (GO("o", "T"), GO("o", "U")))
        gq = p.st("mpteq2dva", [ib], "( %s -> %s = %s )" % (c2.H, GF("o", "T"), GF("o", "U")))
        k1 = c2.st("syl", [gq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (GF("o", "T"), GF("o", "U"), INN("o", "T"), CUl(BDo("o"), fo("o"), GF("o", "U"), PAR, "S", "T")))],
                   "%s = %s" % (INN("o", "T"), CUl(BDo("o"), fo("o"), GF("o", "U"), PAR, "S", "T")))
        c5 = Ctx(p, (c2.t, "h e. %s" % D2))
        vl = c5.st("a1i", [p.st("ifcli", [lw1o(p), p.st("lw0", [], "(/) e. LW")], "%s e. LW" % GO("o", "U"))], "%s e. LW" % GO("o", "U"))
        gfd = fd_of(p, c2, GF("o", "U"), "h", GO("o", "U"), vl)
        k2 = kcunm_at(p, c2, BDo("o"), bK, fo("o"), fO, kp, nm, GF("o", "U"), gfd, PAR, L2(par, "%s e. %s" % (PAR, D2)), "S", L2(sS, "S e. %s" % D1),
                      "T", L2(sT, "T e. %s" % D3), "U", L2(sU, "U e. %s" % D3), "Y", L2(sY, "Y e. %s" % PM), L2(ago, AGo))
        return c2.st("eqtrd", [k1, k2], "%s = %s" % (INN("o", "T"), INN("o", "U")))
    lam = p.st("lameq2dva", [po(Ctx(p, (c.t, "o e. %s" % Mm)))], "( %s -> %s = %s )" % (c.H, FSbody("D", "S", "T", "X"), FSbody("D", "S", "U", "X")))
    c.st("eqtr4d", [c.st("eqtrd", [fvT, lam], "%s = %s" % (FS("D", "S", "T", "X"), FSbody("D", "S", "U", "X"))), fvU], KFSNM_C)
    p.done()


def gen_kvinm():
    p = P("kvinm", "The value of the type former of an inductive declaration depends only on the values of the constants that the declaration's types mention.")
    c = Ctx(p, KVINM_H)
    g = c.get
    sD, sT, sU, sY = g("D e. _V"), g("T e. %s" % D3), g("U e. %s" % D3), g("Y e. %s" % PM)

    def viv(t, tl):
        return c.st("syl2anc", [sD, c.st("elexd", [tl], "%s e. _V" % t), p.st("kvival", [], "( ( D e. _V /\\ %s e. _V ) -> %s = %s )" % (t, VI("D", t), VIbody("D", t)))],
                    "%s = %s" % (VI("D", t), VIbody("D", t)))
    viT, viU = viv("T", sT), viv("U", sU)
    ago = ag_o(p, c)
    g3o = c.st("sylib", [g(G3r), p.st("cbvralvw", [p.st("!cong", [], "( m' = o -> ( %s <-> %s ) )" % (G3b("m'"), G3b("o")))], "( %s <-> %s )" % (G3r, G3o))], G3o)
    BODY = lambda s, t: CUl(Aa, NPQ, FIfun("D", s, t), R0, s, t)
    assert VIbody("D", "T") == "( s e. %s |-> %s )" % (D1, BODY("s", "T"))
    EVu = "( ( KEv ` %s ) ` s ) = (/)" % uu
    IFz = lambda t: "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (EVu, FS("D", "s", t, "z"), FS("D", "s", t, "z"))
    assert FIfun("D", "s", "T") == "( z e. %s |-> %s )" % (D2, IFz("T"))

    c2 = Ctx(p, (c.t, "s e. %s" % D1))
    ch2 = [c.H, c2.H]
    L2 = lambda lab, x: up(p, lab, x, ch2)
    sD2 = c2.get("s e. %s" % D1)
    c3 = Ctx(p, (c2.t, "z e. %s" % D2))
    m3 = {"S": "s", "X": "z"}
    fs = kasm.apply(p, c3, "kfsnm", tinst(KFSNM_H, m3), tinst(KFSNM_C, m3), {})
    ie = c3.st("syl", [fs, p.st("!cong", [], "( %s = %s -> %s = %s )" % (FS("D", "s", "T", "z"), FS("D", "s", "U", "z"), IFz("T"), IFz("U")))], "%s = %s" % (IFz("T"), IFz("U")))
    fi = p.st("mpteq2dva", [ie], "( %s -> %s = %s )" % (c2.H, FIfun("D", "s", "T"), FIfun("D", "s", "U")))
    MID = CUl(Aa, NPQ, FIfun("D", "s", "U"), R0, "s", "T")
    k1 = c2.st("syl", [fi, p.st("!cong", [], "( %s = %s -> %s = %s )" % (FIfun("D", "s", "T"), FIfun("D", "s", "U"), BODY("s", "T"), MID))], "%s = %s" % (BODY("s", "T"), MID))
    A1 = ("s e. %s" % D1, "U e. %s" % D3)
    A2 = (("D e. _V", "%s e. _om" % Qq, "%s e. _om" % Mm), G3o)
    fd = kasm.apply(p, c2, "kfifd", (A1, A2), "%s e. %s" % (FIfun("D", "s", "U"), FD), {G3o: L2(g3o, G3o)})
    r0 = c2.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    k2 = kcunm_at(p, c2, Aa, c2.get("%s e. KEx" % Aa), NPQ, c2.get("%s e. _om" % NPQ), c2.get(KPS(Aa, NPQ)), c2.get(NMS(Aa, NPQ)), FIfun("D", "s", "U"), fd, R0, r0,
                  "s", sD2, "T", c2.get("T e. %s" % D3), "U", c2.get("U e. %s" % D3), "Y", c2.get("Y e. %s" % PM), L2(ago, AGo))
    b = c2.st("eqtrd", [k1, k2], "%s = %s" % (BODY("s", "T"), BODY("s", "U")))
    m = p.st("mpteq2dva", [b], "( %s -> %s = %s )" % (c.H, VIbody("D", "T"), VIbody("D", "U")))
    c.st("eqtr4d", [c.st("eqtrd", [viT, m], "%s = %s" % (VI("D", "T"), VIbody("D", "U"))), viU], KVINM_C)
    p.done()


# ------------------------------------------------------------------ knrec
DE = "dom ( 1st ` E )"
MMa = "dom ( 2nd ` ( 2nd ` D ) )"
WB = lambda t: "( W\" ` %s )" % t
Iw = lambda t: dpr(WB(t))["I"]
CSw = lambda t: dpr(WB(t))["CS"]
cw = lambda t, j: dpr(WB(t))["c"](j)
RG = lambda X: "A. t1 e. %s ( -. t1 e. N -> %s )" % (NF, X)
RGC = lambda X: RG("A. d1 e. dom %s %s" % (CSw("t1"), X))
mD = lambda t: {"D": WB(t), "Y": DE}
V_LV = [l for l in kasm.leaves(KVINM_H) if "D" in l.split() and l != "D e. _V"]
C_LV = [l for l in kasm.leaves(KVCNM_H) if "J" in l.split()]
REC_V = [RG(tinst(l, mD("t1"))) for l in V_LV]
REC_C = [RGC(tinst(l, dict(mD("t1"), J="d1"))) for l in C_LV]
RECI = RG("%s e. %s" % (Iw("t1"), DE))
RECT = RG("( T ` %s ) = %s" % (Iw("t1"), VI(WB("t1"), "T")))
RECCN = RGC("%s e. %s" % (cw("t1", "d1"), DE))
RECTC = RGC("( T ` %s ) = %s" % (cw("t1", "d1"), VC(WB("t1"), "d1", "T")))
AGD = "A. o e. %s ( T ` o ) = ( U ` o )" % DE
OSb = lambda j: "%s e. %s" % (Os(j), NF)
OSN = "A. o e. %s %s" % (MMa, OSb("o"))
MDb = lambda j: "( -. %s e. N -> ( M ` %s ) e. dom %s )" % (Os(j), j, CSw(Os(j)))
MDOM = "A. m e. %s %s" % (MMa, MDb("m"))
assert OSN in kn4c.UF and MDOM in kn4c.UF
B9 = lambda t: "( -. %s e. N -> ( U ` %s ) = %s )" % (t, Iw(t), VI(WB(t), "U"))
S9 = "A. t1 e. %s %s" % (NF, B9("t1"))
S14 = "A. j1 e. %s %s" % (MMa, B9(Os("j1")))
B7 = lambda j: "( -. %s e. N -> ( U ` %s ) = %s )" % (Os(j), cw(Os(j), "( M ` %s )" % j), VC(WB(Os(j)), "( M ` %s )" % j, "U"))
S7 = "A. j1 e. %s %s" % (MMa, B7("j1"))
KNREC_H = grp(["T e. %s" % D3, "U e. %s" % D3, "%s e. %s" % (DE, PM), AGD, OSN, MDOM] + REC_V + [RECI, RECT] + REC_C + [RECCN, RECTC])
KNREC_C = tstr(grp([S9, S14, S7]))


def gen_knrec():
    p = P("knrec", "v1: Step 4c's model gives the recorded blocks' formers and constructors their canonical values, as the old model does, since it agrees with it on the old names, which the recorded blocks' types mention.")
    c = Ctx(p, KNREC_H)
    used = set(c.H.split()) | set(KNREC_C.split())
    TV, JV = [v for v in ("k1", "v1", "p1", "q1") if v not in used][:2]

    def at_t(cc, gl, tN, Q, t):
        """( cc.H -> X ( t ) ) from Q = RG ( X ( t1 ) ) , the guard gl : -. t e. N and tN : t e. NF in cc"""
        v, d, body = split_q(Q)
        g, X = split_bin(body, "->")
        bf = lambda u: "( -. %s e. N -> %s )" % (u, tsub(X, {"t1": u}))
        r = rsp_at(p, cc, "t1", t, NF, bf, cc.get(Q), tN)
        return cc.st("mpd", [gl, r], tsub(X, {"t1": t})), tsub(X, {"t1": t})

    def at_c(cc, lab, st, j, jl):
        """from ( cc.H -> A. d1 e. A X ( d1 ) ) the instance at j ( jl : j e. A )"""
        v, d, body = split_q(st)
        return rsp_at(p, cc, "d1", j, d, lambda u: tsub(body, {"d1": u}), lab, jl), tsub(body, {"d1": j})

    AG1D = "A. u1 e. %s ( T ` u1 ) = ( U ` u1 )" % DE
    cb = p.st("cbvralvw", [p.st("!cong", [], "( o = u1 -> ( ( T ` o ) = ( U ` o ) <-> ( T ` u1 ) = ( U ` u1 ) ) )")], "( %s <-> %s )" % (AGD, AG1D))
    ag1 = c.st("sylib", [c.get(AGD), cb], AG1D)

    def pt(c2):
        tN = c2.get("%s e. %s" % (TV, NF))
        G = "-. %s e. N" % TV
        c3 = Ctx(p, (c2.t, G))
        gl, tN3 = c3.get(G), up(p, tN, "%s e. %s" % (TV, NF), [c2.H, c3.H])
        facts = {}
        for l, Q in zip(V_LV, REC_V):
            lab, st = at_t(c3, gl, tN3, Q, TV)
            assert st == tinst(l, mD(TV))
            facts[st] = lab
        facts["%s e. _V" % WB(TV)] = c3.st("a1i", [p.st("fvex", [], "%s e. _V" % WB(TV))], "%s e. _V" % WB(TV))
        facts[AG1D] = up(p, ag1, AG1D, [c.H, c2.H, c3.H])
        vin = kasm.apply(p, c3, "kvinm", tinst(KVINM_H, mD(TV)), tinst(KVINM_C, mD(TV)), facts)
        iD, _ = at_t(c3, gl, tN3, RECI, TV)
        ag = rsp_at(p, c3, "o", Iw(TV), DE, lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), c3.get(AGD), iD)
        rt, _ = at_t(c3, gl, tN3, RECT, TV)
        e1 = c3.st("eqtr3d", [ag, rt], "( U ` %s ) = %s" % (Iw(TV), VI(WB(TV), "T")))
        e2 = c3.st("eqtrd", [e1, vin], "( U ` %s ) = %s" % (Iw(TV), VI(WB(TV), "U")))
        return p.st("ex", [e2], "( %s -> %s )" % (c2.H, B9(TV)))
    s9 = ral_intro(p, c, "t1", TV, NF, B9, pt)

    def pj14(c2):
        jM = c2.get("%s e. %s" % (JV, MMa))
        oN = rsp_at(p, c2, "o", JV, MMa, OSb, c2.get(OSN), jM)
        return rsp_at(p, c2, "t1", Os(JV), NF, B9, up(p, s9, S9, [c.H, c2.H]), oN)
    s14 = ral_intro(p, c, "j1", JV, MMa, lambda j: B9(Os(j)), pj14)

    def pj7(c2):
        jM = c2.get("%s e. %s" % (JV, MMa))
        oN = rsp_at(p, c2, "o", JV, MMa, OSb, c2.get(OSN), jM)
        G = "-. %s e. N" % Os(JV)
        c3 = Ctx(p, (c2.t, G))
        gl, oN3 = c3.get(G), up(p, oN, OSb(JV), [c2.H, c3.H])
        MJ = "( M ` %s )" % JV
        md = c3.st("mpd", [gl, rsp_at(p, c3, "m", JV, MMa, MDb, c3.get(MDOM), up(p, jM, "%s e. %s" % (JV, MMa), [c2.H, c3.H]))], "%s e. dom %s" % (MJ, CSw(Os(JV))))
        mJ = dict(mD(Os(JV)), J=MJ)
        facts = {}
        for l, Q in zip(C_LV, REC_C):
            lab, st = at_t(c3, gl, oN3, Q, Os(JV))
            lab2, st2 = at_c(c3, lab, st, MJ, md)
            assert st2 == tinst(l, mJ), (st2[:200], tinst(l, mJ)[:200])
            facts[st2] = lab2
        facts["%s e. _V" % WB(Os(JV))] = c3.st("a1i", [p.st("fvex", [], "%s e. _V" % WB(Os(JV)))], "%s e. _V" % WB(Os(JV)))
        vc = kasm.apply(p, c3, "kvcnm", tinst(KVCNM_H, mJ), tinst(KVCNM, mJ), facts)
        lab, st = at_t(c3, gl, oN3, RECCN, Os(JV))
        cD, _ = at_c(c3, lab, st, MJ, md)
        CK = cw(Os(JV), MJ)
        ag = rsp_at(p, c3, "o", CK, DE, lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), c3.get(AGD), cD)
        lab, st = at_t(c3, gl, oN3, RECTC, Os(JV))
        rt, _ = at_c(c3, lab, st, MJ, md)
        e1 = c3.st("eqtr3d", [ag, rt], "( U ` %s ) = %s" % (CK, VC(WB(Os(JV)), MJ, "T")))
        e2 = c3.st("eqtrd", [e1, vc], "( U ` %s ) = %s" % (CK, VC(WB(Os(JV)), MJ, "U")))
        return p.st("ex", [e2], "( %s -> %s )" % (c2.H, B7(JV)))
    s7 = ral_intro(p, c, "j1", JV, MMa, B7, pj7)
    kasm.build(p, c, grp([S9, S14, S7]), {S9: s9, S14: s14, S7: s7})
    p.done()


if __name__ == "__main__":
    gen_kfsnm()
    gen_kvinm()
    gen_knrec()
    open("k87h.msrc", "w").write("\n".join(kh.L) + "\n")
