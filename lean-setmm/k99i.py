#!/usr/bin/env python3
"""v2 copy of Step 4d (k86, second part): the entries of the original formers and
constructors in the nested environment ( ` kynpw ` and ` kagyn ` are in
k82c ).  knctyw: at a level
valuation, the value of an original constructor ` J ` lies in its declared
type ` ( C" ` J ) ` at ` T' ` at every tail ( kontypw at ` U ` , ` kinmo ` with
the declared type's names, ` kdefcl0 ` by its closedness ); kncentw: the same
for every original constructor and level valuation, from a context that
mentions neither.  knfent: the entries of the original formers, from their
entries at ` U ` .  Writes k99i.msrc."""
import kh
import k92b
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
from k94b import KONTYP_H, KONTYP_C
from knamesw import QM
from k97h import YNEW, TN
from k97i import ORC, VALJ
from k97j import G_C
from k82c import H_NS, PM, RANN, MPN, KYNPW_H, KYNPW_C, KAGYN_H, KAGYN_C, AGb
import kquantw
del kh.L[:]

KTW = k92b.KTW


MKT0 = {"W": 'W"', "V": 'V"', "R": 'R"', "Y": 'Y"', "P": '( C" ` J )', "S": "s", "B": 'S"'}
MKT = dict(MKT0, Q=tinst(QM, MKT0))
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


def gen_knctyw():
    p = P("knctyw", "v2: at a level valuation, the value of an original constructor of a nested block lies in its declared type at the new model, at every tail.")
    c = Ctx(p, KNCTY_H)
    g = c.get
    used = set(c.H.split()) | set(KNCTY_C.split())
    GS = [v for v in ("y1", "z1", "x1", "v1", "p1", "q1") if v not in used][0]
    jO = g(JO)
    jM = c.st("syl", [jO, p.st("elrabi", [], "( %s -> %s )" % (JO, JM))], JM)
    TYC = "%s e. %s" % (VALJ("J"), KIl(CJ, "Z", "s", "U"))
    assert tinst(KONTYP_C, MKT) == TYC
    ty = kasm.apply(p, c, "kontypw", tinst(KONTYP_H, MKT), TYC, {JM: jM})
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


NCT_C, SPEC_C = kquantw.quantify(leaves(KNCTY_H), {}, [JO, "s e. %s" % D1], JDOM=ORC)
KNCENT_H = grp(NCT_C)
KNCE = lambda j: "A. s e. %s A. f e. %s %s" % (D1, D2, KNCb(j, "s", "f"))
KNCENT_C = "A. j e. %s %s" % (ORC, KNCE("j"))


def gen_kncentw():
    p = P("kncentw", "v2: the entries of the original constructors of a nested block hold at the new model ` T' ` .")
    c = Ctx(p, KNCENT_H)
    assert "s" not in c.H.split()
    used = set(c.H.split()) | set(KNCENT_C.split()) | set(KNCTY_C.split())
    JV = [v for v in ("j0", "d0", "d1", "e0", "l1") if v not in used][0]

    def pj(c3):
        jD = c3.get("%s e. %s" % (JV, ORC))

        def ps(c4):
            sD = c4.get("s e. %s" % D1)
            jD4 = up(p, jD, "%s e. %s" % (JV, ORC), [c3.H, c4.H])
            facts = kquantw.supply(p, c4, SPEC_C, {}, sD, JV, jD4, JDOM=ORC)
            facts["%s e. %s" % (JV, ORC)] = jD4
            facts["s e. %s" % D1] = sD
            mj = {"J": JV}
            return kasm.apply(p, c4, "knctyw", tinst(KNCTY_H, mj), tinst(KNCTY_C, mj), facts)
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


if __name__ == "__main__":
    gen_knctyw()
    gen_kncentw()
    open("k99i.msrc", "w").write("\n".join(kh.L) + "\n")
