#!/usr/bin/env python3
"""Step 4d (k88, second part): Step 4a records its block.  krec4a: the
model of an inductive declaration that passes Lean's checks (with the facts
of ` kindexag ` ) gives the declaration's block its record in the extended
environment, with the old declared names as the names the block's types
mention: the shape facts of ` kvinm ` and ` kvcnm ` from Lean's checks
( ` kbdex ` , ` kspex ` for the index arguments of the constructors' result
types), the former's and constructors' names declared by the new entries,
and the canonical values ( ` KVi ` at the new model by ` kvinm ` , since
the new model agrees with the old one on the old names).  Writes
k88b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D3, up
from k13c import ral_intro, rsp_at
from k15b import dpr, VI
from k16b import GC, GCo
from k16d import elnn_l
from k19a import PM
import k20c as K20
import k20d as K20D
import k21c as K21C
import k22a as A
from k44m import conj_split
from k48b import cbv_all
from k48c import ran_in
from k87h import V_LV, C_LV, KVINM_H, KVINM_C
from k88a import VDt, CDt, CDA, CNA, CVb, CVA, IVb, BODYt, BODY, RECd
del kh.L[:]

DE = "dom ( 1st ` E )"
EXT = K20.EXT
XI1, XI2 = K20.XI1, K20.XI2
X1 = "( ( 1st ` E ) u. %s )" % XI1
X2 = "( ( 2nd ` E ) u. %s )" % XI2
assert EXT == "<. %s , %s >." % (X1, X2)
DEX = "dom ( 1st ` %s )" % EXT
Dq = dpr("D")
Iq, Aq, Pq, Qq, CSq, MMq = Dq["I"], Dq["A"], Dq["P"], Dq["Q"], Dq["CS"], Dq["M"]
Cq, fq, cq = Dq["C"], Dq["f"], Dq["c"]
PAIR = "{ <. %s , <. L , %s >. >. , <. R , <. M , ( KRt ` D ) >. >. }" % (Iq, Aq)
ECn = lambda j: "<. %s , <. L , %s >. >." % (cq(j), Cq(j))
assert XI1 == "( %s u. ran ( j e. %s |-> %s ) )" % (PAIR, MMq, ECn("j"))
BU = K20D.BODYU("u")
AGT = "A. o e. %s ( T ` o ) = ( u ` o )" % DE
UIV = "( u ` %s ) = %s" % (Iq, VI("D", "T"))
UCV = "A. j e. %s ( u ` %s ) = ( KVc ` <. D , <. j , u >. >. )" % (MMq, cq("j"))
UR = "( u ` R ) = ( KVr ` <. D , <. T , u >. >. )"
BUt = (AGT, (UIV, UCV), UR)
assert tstr(BUt) == BU
KREC4A_H = (K21C.KINDXA_H, ("u e. %s" % D3, BUt))
KREC4A_C = RECd(DEX, "D", "u")
AL = leaves(A.ADM_t)
ARG = lambda j, i: "( ( ( KBd ` %s ) ` ( %s +o %s ) ) KAg %s )" % (Cq(j), Pq, fq(j), i)
NMf = lambda x: "( ( KNm ` %s ) ` %s ) = 1o" % (x, DE)
VL = [tinst(l, {"Y": DE}) for l in V_LV]
G3m = VL[2]
assert G3m.startswith("A. m' e. %s " % MMq)
G3b = lambda x: tsub(G3m[len("A. m' e. %s " % MMq):], {"m'": x})
G3O = "A. o e. %s %s" % (MMq, G3b("o"))
assert G3O in AL
CN4 = VL[3]
B4 = lambda x: tsub(CN4[len("A. m' e. %s " % MMq):], {"m'": x})
B6 = lambda x, i: "A. %s e. %s %s" % (i, Qq, NMf(ARG(x, i)))
assert VL[4] == "A. m' e. %s A. i1 e. %s %s e. KEx" % (MMq, Qq, ARG("m'", "i1")) and VL[5] == "A. m' e. %s %s" % (MMq, B6("m'", "i1"))
ADM22 = "A. j e. %s ( %s /\\ %s )" % (MMq, B4("j"), B6("j", "o"))
assert ADM22 in AL
NPQ = "( %s +o %s )" % (Pq, Qq)
assert VL[7] == "%s e. _om" % NPQ
CL5 = lambda j: "A. k e. ( %s +o %s ) %s" % (Pq, fq(j), NMf("( 1st ` ( 2nd ` ( ( KBd ` %s ) ` k ) ) )" % Cq(j)))
ADM24 = [l for l in AL if l.startswith("A. j e. %s ( %s /\\ " % (MMq, CL5("j")))]
assert len(ADM24) == 1
ADM24 = ADM24[0]
C24b = lambda j: tsub(ADM24[len("A. j e. %s " % MMq):], {"j": j})
CLs = [tinst(l, {"Y": DE, "J": "J"}) for l in C_LV]
assert CLs == ["J e. _om", "%s e. _om" % fq("J"), "%s e. KEx" % Cq("J"), "( %s +o %s ) e. _om" % (Pq, fq("J")), conj_split(conj_split(GCo("J"))[1])[1], CL5("J")]


def gen_krec4a(name="krec4a", H=KREC4A_H, desc="The model of an inductive declaration that passes Lean's checks gives the declaration's block its record in the extended environment."):
    """krec4a ; with H without the recursor's value ( UR ) , k102a's krec4a0"""
    p = P(name, desc)
    c = Ctx(p, H)
    g = c.get
    used = set(c.H.split()) | set(KREC4A_C.split())
    JV = [v for v in ("k1", "v1", "p1", "q1", "z1", "x1") if v not in used][0]
    om = lambda x: "%s e. _om" % x
    tD = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    npq = c.st("syl2anc", [g(om(Pq)), g(om(Qq)), p.st("nnacl", [], "( ( %s /\\ %s ) -> %s )" % (om(Pq), om(Qq), om(NPQ)))], om(NPQ))
    MD = "dom %s" % CSq
    lift = lambda lab, x, ch: up(p, lab, x, ch)

    def gc_at(c2, j, jl, ch):
        """the parts of GC at constructor j : C e. KEx , f e. _om , the binders , the index arguments' applications"""
        gcj = rsp_at(p, c2, "j'", j, MD, GCo, lift(g(GC), GC, ch), jl)
        a, b = conj_split(GCo(j))
        b1, b2, b3 = conj_split(b)
        cK = c2.st("simpld", [c2.st("simpld", [gcj], a)], "%s e. KEx" % Cq(j))
        fO = c2.st("simprd", [c2.st("simpld", [gcj], a)], om(fq(j)))
        k5 = c2.st("simp2d", [c2.st("simprd", [gcj], b)], b2)
        ks = c2.st("simp3d", [c2.st("simprd", [gcj], b)], b3)
        pf = c2.st("syl2anc", [lift(g(om(Pq)), om(Pq), ch), fO, p.st("nnacl", [], "( ( %s /\\ %s ) -> ( %s +o %s ) e. _om )" % (om(Pq), om(fq(j)), Pq, fq(j)))], "( %s +o %s ) e. _om" % (Pq, fq(j)))
        return cK, fO, k5, ks, pf

    # the shape facts of the block at the old names
    vf = {}
    for l in VL:
        if l in AL:
            vf[l] = g(l)
    vf[G3m] = cbv_all(p, c, g(G3O), MD, G3b, "o", "m'")
    vf[CN4] = ral_intro(p, c, "m'", JV, MD, B4, lambda c2: c2.st("simpld", [rsp_at(p, c2, "j", JV, MD, lambda j: "( %s /\\ %s )" % (B4(j), B6(j, "o")), c2.get(ADM22), c2.get("%s e. %s" % (JV, MD)))], B4(JV)))

    def pak(c2):
        ch = [c.H, c2.H]
        cK, fO, k5, ks, pf = gc_at(c2, JV, c2.get("%s e. %s" % (JV, MD)), ch)
        X = "( ( KBd ` %s ) ` ( %s +o %s ) )" % (Cq(JV), Pq, fq(JV))
        bd = c2.st("syl3anc", [cK, pf, k5, p.st("kbdex", [], "( ( %s e. KEx /\\ ( %s +o %s ) e. _om /\\ %s ) -> %s e. KEx )" % (Cq(JV), Pq, fq(JV), conj_split(conj_split(GCo(JV))[1])[1], X))], "%s e. KEx" % X)
        B3 = conj_split(conj_split(GCo(JV))[1])[2]
        AKo = "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, X)
        sx = c2.st("syl3anc", [bd, lift(g(om(Qq)), om(Qq), ch), ks, p.st("kspex", [], "( ( %s e. KEx /\\ %s /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ %s ) )" % (X, om(Qq), B3, X, Qq, AKo))],
                   "( ( %s KSp %s ) e. KEx /\\ %s )" % (X, Qq, AKo))
        return cbv_all(p, c2, c2.st("simprd", [sx], AKo), Qq, lambda i: "%s e. KEx" % ARG(JV, i), "o", "i1")
    vf[VL[4]] = ral_intro(p, c, "m'", JV, MD, lambda j: "A. i1 e. %s %s e. KEx" % (Qq, ARG(j, "i1")), pak)

    def pan(c2):
        b = c2.st("simprd", [rsp_at(p, c2, "j", JV, MD, lambda j: "( %s /\\ %s )" % (B4(j), B6(j, "o")), c2.get(ADM22), c2.get("%s e. %s" % (JV, MD)))], B6(JV, "o"))
        return cbv_all(p, c2, b, Qq, lambda i: NMf(ARG(JV, i)), "o", "i1")
    vf[VL[5]] = ral_intro(p, c, "m'", JV, MD, lambda j: B6(j, "i1"), pan)
    vf[VL[7]] = npq
    assert set(vf) == set(VL)
    vd = kasm.build(p, c, VDt("D", DE), vf)

    def pcd(c2):
        ch = [c.H, c2.H]
        jl = c2.get("%s e. %s" % (JV, MD))
        cK, fO, k5, ks, pf = gc_at(c2, JV, jl, ch)
        n5 = c2.st("simpld", [rsp_at(p, c2, "j", JV, MD, C24b, c2.get(ADM24), jl)], CL5(JV))
        fs = dict(zip([tinst(l, {"J": JV}) for l in CLs], [elnn_l(p, c2, JV, jl, MD, c2.get(om(MD))), fO, cK, pf, k5, n5]))
        return kasm.build(p, c2, CDt("D", JV, DE), fs)
    cda = ral_intro(p, c, "d1", JV, MD, lambda j: tstr(CDt("D", j, DE)), pcd)
    # the extension's first component and its names
    mV = p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) e. _V")], "%s e. _V" % MD)
    rn = lambda X: p.st("rnex", [p.st("mptex", [mV], "%s e. _V" % X[4:])], "%s e. _V" % X)
    RNC = XI1[len("( %s u. " % PAIR):-2]
    x1V = p.st("unex", [p.st("prex", [], "%s e. _V" % PAIR), rn(RNC)], "%s e. _V" % XI1)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % X1)
    b1V = p.st("unex", [p.st("fvex", [], "( 2nd ` E ) e. _V"), rn(XI2)], "%s e. _V" % X2)
    o1 = p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EXT, X1))
    e1 = p.st("sseqtrri", [p.st("ssun1", [], "( 1st ` E ) C_ %s" % X1), o1], "( 1st ` E ) C_ ( 1st ` %s )" % EXT)
    deX = c.st("a1i", [p.st("ax-mp", [e1, p.st("dmss", [], "( ( 1st ` E ) C_ ( 1st ` %s ) -> %s C_ %s )" % (EXT, DE, DEX))], "%s C_ %s" % (DE, DEX))], "%s C_ %s" % (DE, DEX))

    def in_dex(cc, n, rest, ent_xi1):
        ent = "<. %s , %s >." % (n, rest)
        a = cc.st("syl", [ent_xi1, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, XI1, ent, X1))], "%s e. %s" % (ent, X1))
        b = cc.st("eleqtrrd", [a, cc.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXT, X1))], "%s e. ( 1st ` %s )" % (ent, EXT))
        im = cc.st("opeldmd", [cc.st("a1i", [p.st("fvex", [], "%s e. _V" % n)], "%s e. _V" % n), cc.st("a1i", [p.st("opex", [], "%s e. _V" % rest)], "%s e. _V" % rest)], "( %s e. ( 1st ` %s ) -> %s e. %s )" % (ent, EXT, n, DEX))
        return cc.st("mpd", [b, im], "%s e. %s" % (n, DEX))
    EI = "<. %s , <. L , %s >. >." % (Iq, Aq)
    pi = p.st("prid1", [p.st("opex", [], "%s e. _V" % EI)], "%s e. %s" % (EI, PAIR))
    ix = c.st("a1i", [p.st("ax-mp", [pi, p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (EI, PAIR, EI, XI1))], "%s e. %s" % (EI, XI1))], "%s e. %s" % (EI, XI1))
    iD = in_dex(c, Iq, "<. L , %s >." % Aq, ix)

    def pcn(c2):
        r = ran_in(p, c2, "j", MD, ECn, JV, c2.get("%s e. %s" % (JV, MD)))
        x = c2.st("syl", [r, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ECn(JV), RNC, ECn(JV), XI1))], "%s e. %s" % (ECn(JV), XI1))
        return in_dex(c2, cq(JV), "<. L , %s >." % Cq(JV), x)
    cna = ral_intro(p, c, "d1", JV, MD, lambda j: "%s e. %s" % (cq(j), DEX), pcn)
    # the canonical values at the new model
    AG1 = "A. u1 e. %s ( T ` u1 ) = ( u ` u1 )" % DE
    ag1 = cbv_all(p, c, g(AGT), DE, lambda o: "( T ` %s ) = ( u ` %s )" % (o, o), "o", "u1")
    fk = dict(vf)
    fk.update({"T e. %s" % D3: tD, AG1: ag1})
    sb = {"U": "u", "Y": DE}
    vin = kasm.apply(p, c, "kvinm", tinst(KVINM_H, sb), tinst(KVINM_C, sb), fk)
    iv = c.st("eqtrd", [g(UIV), vin], IVb("D", "u"))
    cva = cbv_all(p, c, g(UCV), MD, lambda j: CVb("D", j, "u"), "j", "d1")
    bd = kasm.build(p, c, BODYt(DEX, "D", "u", DE), {"%s C_ %s" % (DE, DEX): deX, tstr(VDt("D", DE)): vd, CDA("D", DE): cda, "%s e. %s" % (Iq, DEX): iD, CNA("D", DEX): cna,
                                                      IVb("D", "u"): iv, CVA("D", "u"): cva})
    c.st("syl2anc", [g("%s e. %s" % (DE, PM)), bd, p.st("rspcev", [p.st("!cong", [], "( y0 = %s -> ( %s <-> %s ) )" % (DE, BODY(DEX, "D", "u", "y0"), BODY(DEX, "D", "u", DE)))],
                                                        "( ( %s e. %s /\\ %s ) -> %s )" % (DE, PM, BODY(DEX, "D", "u", DE), KREC4A_C))], KREC4A_C)
    p.done()


if __name__ == "__main__":
    gen_krec4a()
    open("k88b.msrc", "w").write("\n".join(kh.L) + "\n")
