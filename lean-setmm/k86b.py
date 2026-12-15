#!/usr/bin/env python3
"""Step 4d (k86, second part): the entries of the original formers and
constructors in the nested environment ( ` kynpw ` and ` kagyn ` are in
k82c ).  kncty: at a level
valuation, the value of an original constructor ` J ` lies in its declared
type ` ( C" ` J ) ` at ` T' ` at every tail ( kontyp at ` U ` , ` kinmo ` with
the declared type's names, ` kdefcl0 ` by its closedness ); kncent: the same
for every original constructor and level valuation, from a context that
mentions neither.  knfent: the entries of the original formers, from their
entries at ` U ` .  Writes k86b.msrc."""
import kh
from kh import P
from kind import Ctx, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16c import KIl
from k19a import NM
from k41h import NF, Mm, Ks, Ie, Ae
from k44m import grp
from k70c import KONTYP_H, KONTYP_C
from k81c import YNEW, TN
from k82a import ORC, VALJ
from k82b import G_C
from k82c import H_NS, PM, RANN, MPN, KYNPW_H, KYNPW_C, KAGYN_H, KAGYN_C, AGb
import kquant
del kh.L[:]


MKT = {"W": 'W"', "V": 'V"', "R": 'R"', "Y": 'Y"', "X": '( C" ` J )', "S": "s"}
KTL = leaves(tinst(KONTYP_H, MKT))
JM = "J e. %s" % Mm
JO = "J e. %s" % ORC
assert JM in KTL and "s e. %s" % D1 in KTL
SC = "k0"
assert SC not in G_C.split()
G_C1 = tsub(G_C, {"s": SC})
CJ = '( C" ` J )'
NMC = NM(CJ, YNEW)
CLC = CL(CJ, "(/)")
ZR = "Z = %s" % R0
_LC = []
for _l in [l for l in KTL if l != JM] + [JO, G_C1, NMC, CLC, ZR, "T' e. %s" % D3] + leaves(KYNPW_H) + leaves(KAGYN_H):
    if _l not in _LC:
        _LC.append(_l)
KNCTY_H = grp(_LC)
KNCb = lambda j, s_, f_: "( ( T' ` %s ) ` %s ) e. %s" % (Ks(j), s_, KIl('( C" ` %s )' % j, f_, s_, "T'"))
KNCTY_C = "A. f e. %s %s" % (D2, KNCb("J", "s", "f"))
VC1 = lambda j: "( %s e. %s |-> %s )" % (SC, D1, tsub(VALJ(j), {"s": SC}))
assert G_C1 == "A. j e. %s ( T' ` %s ) = %s" % (ORC, Ks("j"), VC1("j"))


def gen_kncty():
    p = P("kncty", "v1: at a level valuation, the value of an original constructor of a nested block lies in its declared type at the new model, at every tail.")
    c = Ctx(p, KNCTY_H)
    g = c.get
    used = set(c.H.split()) | set(KNCTY_C.split())
    GS = [v for v in ("y1", "z1", "x1", "v1", "p1", "q1") if v not in used][0]
    jO = g(JO)
    jM = c.st("syl", [jO, p.st("elrabi", [], "( %s -> %s )" % (JO, JM))], JM)
    TYC = "%s e. %s" % (VALJ("J"), KIl(CJ, "Z", "s", "U"))
    assert tinst(KONTYP_C, MKT) == TYC
    ty = kasm.apply(p, c, "kontyp", tinst(KONTYP_H, MKT), TYC, {JM: jM})
    gc = rsp_at(p, c, "j", "J", ORC, lambda j: "( T' ` %s ) = %s" % (Ks(j), VC1(j)), g(G_C1), jO)
    VJ = VALJ("J")
    vex = p.st("fvex", [], "%s e. _V" % VJ)
    fvm = p.st("fvmpt", [p.st("!cong", [], "( %s = s -> %s = %s )" % (SC, tsub(VJ, {"s": SC}), VJ)), p.st("eqid", [], "%s = %s" % (VC1("J"), VC1("J"))), vex],
               "( s e. %s -> ( %s ` s ) = %s )" % (D1, VC1("J"), VJ))
    fv = c.st("syl", [g("s e. %s" % D1), fvm], "( %s ` s ) = %s" % (VC1("J"), VJ))
    TK = "( ( T' ` %s ) ` s )" % Ks("J")
    e1 = c.st("eqtrd", [c.st("fveq1d", [gc], "%s = ( %s ` s )" % (TK, VC1("J"))), fv], "%s = %s" % (TK, VJ))
    m1 = c.st("eqeltrd", [e1, ty], "%s e. %s" % (TK, KIl(CJ, "Z", "s", "U")))
    m2, M2 = rw(p, c, m1, "%s e. %s" % (TK, KIl(CJ, "Z", "s", "U")), g(ZR), "Z", R0)
    assert M2 == "%s e. %s" % (TK, KIl(CJ, R0, "s", "U"))
    yp = kasm.apply(p, c, "kynpw", KYNPW_H, KYNPW_C, {})
    ag = kasm.apply(p, c, "kagyn", KAGYN_H, KAGYN_C, {})
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    cK = g("%s e. KEx" % CJ)
    sD, uD, tD = g("s e. %s" % D1), g("U e. %s" % D3), g("T' e. %s" % D3)
    H1 = "( %s e. KEx /\\ %s e. %s /\\ %s )" % (CJ, YNEW, PM, NMC)
    H2 = "( s e. %s /\\ %s e. %s )" % (D1, R0, D2)
    H3 = "( ( U e. %s /\\ T' e. %s ) /\\ %s )" % (D3, D3, KAGYN_C)
    EQK = "%s = %s" % (KIl(CJ, R0, "s", "U"), KIl(CJ, R0, "s", "T'"))
    km = c.st("syl3anc", [c.st("3jca", [cK, yp, g(NMC)], H1), c.st("jca", [sD, r0], H2), c.st("jca", [c.st("jca", [uD, tD], "( U e. %s /\\ T' e. %s )" % (D3, D3)), ag], H3),
                          p.st("kinmo", [], "( ( %s /\\ %s /\\ %s ) -> %s )" % (H1, H2, H3, EQK))], EQK)
    m3 = c.st("eleqtrd", [m2, km], "%s e. %s" % (TK, KIl(CJ, R0, "s", "T'")))

    def pf(c2):
        gD = c2.get("%s e. %s" % (GS, D2))
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        HY = "( ( %s e. KEx /\\ s e. %s /\\ T' e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ %s )" % (CJ, D1, D3, R0, D2, GS, D2, CLC)
        h = c2.st("3jca", [c2.st("3jca", [L(cK, "%s e. KEx" % CJ), L(sD, "s e. %s" % D1), L(tD, "T' e. %s" % D3)], "( %s e. KEx /\\ s e. %s /\\ T' e. %s )" % (CJ, D1, D3)),
                           c2.st("jca", [L(r0, "%s e. %s" % (R0, D2)), gD], "( %s e. %s /\\ %s e. %s )" % (R0, D2, GS, D2)), L(g(CLC), CLC)], HY)
        EQT = "%s = %s" % (KIl(CJ, R0, "s", "T'"), KIl(CJ, GS, "s", "T'"))
        kd = c2.st("syl", [h, p.st("kdefcl0", [], "( %s -> %s )" % (HY, EQT))], EQT)
        return c2.st("eleqtrd", [L(m3, "%s e. %s" % (TK, KIl(CJ, R0, "s", "T'"))), kd], KNCb("J", "s", GS))
    ral_intro(p, c, "f", GS, D2, lambda f_: KNCb("J", "s", f_), pf)
    p.done()


NCT_C, SPEC_C = kquant.quantify(leaves(KNCTY_H), {}, [JO, "s e. %s" % D1], JDOM=ORC)
KNCENT_H = grp(NCT_C)
KNCE = lambda j: "A. s e. %s A. f e. %s %s" % (D1, D2, KNCb(j, "s", "f"))
KNCENT_C = "A. j e. %s %s" % (ORC, KNCE("j"))


def gen_kncent():
    p = P("kncent", "v1: the entries of the original constructors of a nested block hold at the new model ` T' ` .")
    c = Ctx(p, KNCENT_H)
    assert "s" not in c.H.split()
    used = set(c.H.split()) | set(KNCENT_C.split()) | set(KNCTY_C.split())
    JV = [v for v in ("j0", "d0", "d1", "e0", "l1") if v not in used][0]

    def pj(c3):
        jD = c3.get("%s e. %s" % (JV, ORC))

        def ps(c4):
            sD = c4.get("s e. %s" % D1)
            jD4 = up(p, jD, "%s e. %s" % (JV, ORC), [c3.H, c4.H])
            facts = kquant.supply(p, c4, SPEC_C, {}, sD, JV, jD4, JDOM=ORC)
            facts["%s e. %s" % (JV, ORC)] = jD4
            facts["s e. %s" % D1] = sD
            mj = {"J": JV}
            return kasm.apply(p, c4, "kncty", tinst(KNCTY_H, mj), tinst(KNCTY_C, mj), facts)
        return ral_intro(p, c3, "s", "s", D1, lambda s_: "A. f e. %s %s" % (D2, KNCb(JV, s_, "f")), ps)
    ral_intro(p, c, "j", JV, ORC, KNCE, pj)
    p.done()


UFT = "A. e e. N A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s" % (D1, D2, Ie("e"), KIl(Ae("e"), "f", "s", "U"))
NMA = "A. e e. N %s" % NM(Ae("e"), YNEW)
FF5 = [l for l in leaves(KONTYP_H) if l.startswith("A. e e. %s ( %s e. KEx /\\ " % (NF, Ae("e")))]
assert len(FF5) == 1
FF5 = FF5[0]
FF5B = FF5[len("A. e e. %s " % NF):]
_LF = []
for _l in [UFT, NMA, FF5, "U e. %s" % D3, "T' e. %s" % D3] + leaves(KYNPW_H) + leaves(KAGYN_H):
    if _l not in _LF:
        _LF.append(_l)
KNFENT_H = grp(_LF)
KNFb = lambda e, s_, f_: "( ( T' ` %s ) ` %s ) e. %s" % (Ie(e), s_, KIl(Ae(e), f_, s_, "T'"))
KNFE = lambda e: "A. s e. %s A. f e. %s %s" % (D1, D2, KNFb(e, "s", "f"))
KNFENT_C = "A. e e. N %s" % KNFE("e")


def gen_knfent():
    p = P("knfent", "The entries of the original formers of a nested block hold at the new model ` T' ` .")
    c = Ctx(p, KNFENT_H)
    g = c.get
    used = set(c.H.split()) | set(KNFENT_C.split())
    EV = [v for v in ("q1", "p1", "v1", "y1", "g1", "h1") if v not in used][0]
    GS = [v for v in ("y1", "z1", "x1", "v1", "p1") if v not in used and v != EV][0]
    ZS = [v for v in ("k1", "m0", "l1", "p0", "x0") if v not in used and v not in (EV, GS)][0]
    yp = kasm.apply(p, c, "kynpw", KYNPW_H, KYNPW_C, {})
    ag = kasm.apply(p, c, "kagyn", KAGYN_H, KAGYN_C, {})
    UB = lambda s_, f_: "( ( U ` %s ) ` %s ) e. %s" % (Ie(EV), s_, KIl(Ae(EV), f_, s_, "U"))
    UFB = lambda e: "A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s" % (D1, D2, Ie(e), KIl(Ae(e), "f", "s", "U"))

    def pe(c3):
        ch3 = [c.H, c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        eN = c3.get("%s e. N" % EV)
        eF = c3.st("sseldd", [c3.get(H_NS), eN], "%s e. %s" % (EV, NF))
        ff = rsp_at(p, c3, "e", EV, NF, lambda e: tinst(FF5B, {"e": e}), c3.get(FF5), eF)
        aK = c3.st("simp1d", [ff], "%s e. KEx" % Ae(EV))
        nm = rsp_at(p, c3, "e", EV, "N", lambda e: NM(Ae(e), YNEW), c3.get(NMA), eN)
        uf = rsp_at(p, c3, "e", EV, "N", UFB, c3.get(UFT), eN)
        I = Ie(EV)
        er = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % I), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPN, MPN))], "( %s e. _V -> ( %s e. %s <-> E. %s e. N %s = %s ) )" % (I, I, RANN, TN, I, Ie(TN)))],
                   "( %s e. %s <-> E. %s e. N %s = %s )" % (I, RANN, TN, I, Ie(TN)))
        rc = p.st("rspcev", [p.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (TN, EV, I, Ie(TN), I, I))], "( ( %s e. N /\\ %s = %s ) -> E. %s e. N %s = %s )" % (EV, I, I, TN, I, Ie(TN)))
        ex = c3.st("syl2anc", [eN, c3.st("a1i", [p.st("eqid", [], "%s = %s" % (I, I))], "%s = %s" % (I, I)), rc], "E. %s e. N %s = %s" % (TN, I, Ie(TN)))
        iR = c3.st("sylibr", [ex, er], "%s e. %s" % (I, RANN))
        iY = c3.st("syl", [iR, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (I, RANN, I, YNEW))], "%s e. %s" % (I, YNEW))
        ua = rsp_at(p, c3, "o", I, YNEW, AGb, L3(ag, KAGYN_C), iY)

        def ps(c4):
            sD = c4.get("%s e. %s" % (ZS, D1))
            BS = "A. f e. %s %s" % (D2, UB(ZS, "f"))
            us = rsp_at(p, c4, "s", ZS, D1, lambda v: "A. f e. %s %s" % (D2, UB(v, "f")), up(p, uf, UFB(EV), [c3.H, c4.H]), sD)

            def pf(c5):
                ch5 = [c.H, c3.H, c4.H, c5.H]
                L5 = lambda lab, st: up(p, lab, st, ch5)
                gD = c5.get("%s e. %s" % (GS, D2))
                sD5 = up(p, sD, "%s e. %s" % (ZS, D1), [c4.H, c5.H])
                u1 = rsp_at(p, c5, "f", GS, D2, lambda f_: UB(ZS, f_), up(p, us, BS, [c4.H, c5.H]), gD)
                VU, VT = "( ( U ` %s ) ` %s )" % (I, ZS), "( ( T' ` %s ) ` %s )" % (I, ZS)
                e1 = c5.st("fveq1d", [up(p, ua, AGb(I), [c3.H, c4.H, c5.H])], "%s = %s" % (VU, VT))
                m1 = c5.st("eqeltrrd", [e1, u1], "%s e. %s" % (VT, KIl(Ae(EV), GS, ZS, "U")))
                A_ = Ae(EV)
                H1 = "( %s e. KEx /\\ %s e. %s /\\ %s )" % (A_, YNEW, PM, NM(A_, YNEW))
                H2 = "( %s e. %s /\\ %s e. %s )" % (ZS, D1, GS, D2)
                H3 = "( ( U e. %s /\\ T' e. %s ) /\\ %s )" % (D3, D3, KAGYN_C)
                EQK = "%s = %s" % (KIl(A_, GS, ZS, "U"), KIl(A_, GS, ZS, "T'"))
                aK5 = up(p, aK, "%s e. KEx" % A_, [c3.H, c4.H, c5.H])
                nm5 = up(p, nm, NM(A_, YNEW), [c3.H, c4.H, c5.H])
                km = c5.st("syl3anc", [c5.st("3jca", [aK5, L5(yp, KYNPW_C), nm5], H1), c5.st("jca", [sD5, gD], H2),
                                       c5.st("jca", [c5.st("jca", [L5(g("U e. %s" % D3), "U e. %s" % D3), L5(g("T' e. %s" % D3), "T' e. %s" % D3)], "( U e. %s /\\ T' e. %s )" % (D3, D3)), L5(ag, KAGYN_C)], H3),
                                       p.st("kinmo", [], "( ( %s /\\ %s /\\ %s ) -> %s )" % (H1, H2, H3, EQK))], EQK)
                return c5.st("eleqtrd", [m1, km], KNFb(EV, ZS, GS))
            return ral_intro(p, c4, "f", GS, D2, lambda f_: KNFb(EV, ZS, f_), pf)
        return ral_intro(p, c3, "s", ZS, D1, lambda s_: "A. f e. %s %s" % (D2, KNFb(EV, s_, "f")), ps)
    ral_intro(p, c, "e", EV, "N", KNFE, pe)
    p.done()


if __name__ == "__main__":
    gen_kncty()
    gen_kncent()
    gen_knfent()
    open("k86b.msrc", "w").write("\n".join(kh.L) + "\n")
