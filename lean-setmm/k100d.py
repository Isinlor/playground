#!/usr/bin/env python3
"""v2 copy of Step 4d (k87, seventh part): the minor premises' facts of the nested
step's final context.  knhmrw: ` KTw ` maps a recursive field's auxiliary
target former's value at Step 4c's model into its value at the restored
constant values ` V ` ( ` khmvw ` at every level valuation ); knhcw: the
constructor fact ` HC ` at every level valuation and constructor
( ` khcw ` , written with the per-constructor maps ` H' ` , ` F' ` , ` K' ` ,
` O' ` ); knpcfw: the minor premises' binder facts ` A1 ` , ` A2 ` , ` B1 ` ,
` IHR ` , ` CD ` at every level valuation and constructor ( ` kpcfw ` , its
constructor fact written out with the minor premise and the counts ).
Writes k100d.msrc."""
import inspect
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, up, trep
from k13c import ral_intro, rsp_at
from k15b import R0
from k41h import Mm, NF, Fs, Ks, Os, MNRk, USp
from k41g import MNRF as MNRFx
from k44m import grp
from k95a import SGs
from k81b import KMMN
from k97h import SGN, YNEW
import knamesw
import kquantw
import kn4cw
from kn4cw import split_q, conj_parts
import k96b
import k96c
import k96d
import k97k
import k98k
from k87b import extract
from k13b import rw
from k95b import A1 as A1_, A2 as A2_, B1 as B1_, G2 as G2_
from k95c import PQ as PQ_, IHR as IHR_, CD as CD_
from k100c import sgn_in, SGNz, NEEDS
del kh.L[:]

KTW = k92b.KTW

DE = "dom ( 1st ` E )"
# the final names of the lemmas written in konto's and krmall0's names, and in kpcf's
ML_F = {k: tsub(v, {'Y"': DE}) for k, v in knamesw.MAPK1W.items() if k != "Q"}
ML_F.update({"S": SGN, "Z": R0, "L'": '( L" ` s )', 'Y"': DE})
ML_F["Q"] = tinst(knamesw.QM, ML_F)
ML_P = {"S": SGN, "Y": YNEW, "Z": R0, "W": KMMN}
ML_P.update(knamesw.MPCF)
assert SGNz("s") == SGN


def two(t, ML, jv):
    """t [ ML ] , then J := jv"""
    return tinst(tinst(t, ML), {"J": jv})


def supply2(p, c3, spec, ML, sD, jv=None, jD=None):
    """quantify's facts at the level valuation s and the constructor jv , the targets written in two steps"""
    facts = {}
    for l, ent in spec.items():
        kind, q = ent[0], ent[1]
        target = two(l, ML, jv) if jv else tinst(l, ML)
        lab, body = c3.get(q), q
        if "s" in kind:
            v, d, inner = split_q(body)
            assert (v, d) == ("s0", D1)
            lab = rsp_at(p, c3, "s0", "s", D1, lambda z, inner=inner: tsub(inner, {"s0": z}), lab, sD)
            body = tsub(inner, {"s0": "s"})
        if "J" in kind:
            v, d, inner = split_q(body)
            assert (v, d) == ("j1", Mm)
            lab = rsp_at(p, c3, "j1", jv, Mm, lambda z, inner=inner: tsub(inner, {"j1": z}), lab, jD)
            body = tsub(inner, {"j1": jv})
        assert body == target, (body[:300], target[:300])
        facts[target] = lab
    return facts


def chain(p, c, start, eqs):
    """the biconditionals ( cur <-> cur [ old := new ] ) for the equalities ( c.H -> old = new ) in turn"""
    cur, bis = start, []
    for el, old, new in eqs:
        nxt = trep(cur, old, new)
        assert nxt != cur, old
        b = c.st("syl", [el, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (old, new, cur, nxt))], "( %s <-> %s )" % (cur, nxt))
        bis.append((b, cur, nxt))
        cur = nxt
    return cur, bis


def sgeq(p, cc):
    """( cc.H -> SGN = SGs ) : the bound variable renamed"""
    SB = lambda x: "( ( KEv ` ( %s ` %s ) ) ` s )" % (USp, x)
    assert SGN == "( n1 e. _om |-> %s )" % SB("n1") and SGs == "( n e. _om |-> %s )" % SB("n")
    e = p.st("cbvmptv", [p.st("!cong", [], "( n1 = n -> %s = %s )" % (SB("n1"), SB("n")))], "%s = %s" % (SGN, SGs))
    return cc.st("a1i", [e], "%s = %s" % (SGN, SGs))


def fresh(c, extra, k):
    used = set(c.H.split()) | set(extra.split())
    return [v for v in ("k1", "v1", "p1", "q1", "y1", "c'", "f'", "g'", "l'") if v not in used][:k]


def qall(s, *vs):
    """strip the leading quantifiers over the variables vs : ( [ ( v , dom ) ] , body )"""
    pre, b = [], s
    for v in vs:
        x, d, b = split_q(b)
        assert x == v, (x, v)
        pre.append((x, d))
    return pre, b


# the per-constructor maps' definitions
H_J = lambda j: "( H' ` %s )" % j
HHx = lambda j: "( %s +o ( G\" ` %s ) )" % (Fs(j), j)
DEFH = "A. j1 e. %s %s = %s" % (Mm, H_J("j1"), HHx("j1"))
DEFF = "A. j1 e. %s ( F' ` j1 ) = %s" % (Mm, Fs("j1"))
DEFO = "A. j1 e. %s ( O' ` j1 ) = %s" % (Mm, Os("j1"))
DEFK = "A. j1 e. %s ( K' ` j1 ) = %s" % (Mm, Ks("j1"))
assert DEFH in NEEDS and DEFF in NEEDS
MMO = "%s e. _om" % Mm


def def_eqs(p, c3, jv):
    """[ ( label , named , written out ) ] at the constructor jv for H' , F' , K' , O' """
    jD = c3.get("%s e. %s" % (jv, Mm))
    out = []
    for D_, nm, ex in ((DEFH, H_J, HHx), (DEFF, lambda j: "( F' ` %s )" % j, Fs), (DEFK, lambda j: "( K' ` %s )" % j, Ks), (DEFO, lambda j: "( O' ` %s )" % j, Os)):
        lab = rsp_at(p, c3, "j1", jv, Mm, lambda j, nm=nm, ex=ex: "%s = %s" % (nm(j), ex(j)), c3.get(D_), jD)
        out.append((lab, nm(jv), ex(jv)))
    return out


# ------------------------------------------------------------------ knpcf's data
HC_L = k96c.PCt[2][1][1]
HMR_L = k96c.HMR
assert HC_L in k96d.PERJ and HMR_L in k96d.PERJ
MJ_ = k96d.mj("J")
PJL = [tinst(l, MJ_) for l in k96d.PERJ if l != HC_L]
PC_SKIP = {"s e. %s" % D1, "S e. %s" % D1, "S = %s" % SGs}
G_LV = [l for l in k96d.GLOB if l not in PC_SKIP]
assert len(G_LV) + len(PC_SKIP) == len(k96d.GLOB)
G_Q, G_SPEC = kquantw.quantify(G_LV, ML_P, set(), special={})
J_Q, J_SPEC = kquantw.quantify(PJL, ML_P, set(), special={}, JDOM=Mm)
HMRq = J_SPEC[tinst(HMR_L, MJ_)][1]
_y14 = [l for l in k96d.PERJ if l.startswith("A. e e. R ( ( B ` e ) e. _om /\\ ")]
assert len(_y14) == 1
Y14q = J_SPEC[tinst(_y14[0], MJ_)][1]
assert Y14q in NEEDS
PATHS = {"A1": (1, 0), "A2": (1, 1), "B1": (1, 2), "IHR": (2, 0, 1), "CD": (2, 1, 0), "HC": (2, 1, 1)}


def piece(t, path):
    for i in path:
        t = t[i]
    return t


COMPq = lambda nm, s, j: tsub(tinst(piece(k96b.PCt(j), PATHS[nm]), ML_P), {"s": s})
SQ = {nm: "A. s0 e. %s A. j1 e. %s %s" % (D1, Mm, COMPq(nm, "s0", "j1")) for nm in PATHS}
for _nm in PATHS:
    assert SQ[_nm] in NEEDS, _nm
S5 = SQ["HC"]

# ------------------------------------------------------------------ knhmr
KH_Q, KH_SPEC = kquantw.quantify(leaves(k97k.KHMV_H), ML_F, set(), special={}, JDOM=Mm)
assert not [1 for e in KH_SPEC.values() if "J" in e[0]]
KNHMR_H = grp(KH_Q + [Y14q])
KNHMR_C = HMRq


def gen_knhmrw():
    p = P("knhmrw", "v2: at every level valuation, ` KTw ` maps the value at Step 4c's model of a recursive field's target former, when auxiliary, into its value at the restored constant values.")
    c = Ctx(p, KNHMR_H)
    JV, EV = fresh(c, KNHMR_C, 2)
    assert "s" not in c.H.split()
    pre, inner = qall(HMRq, "s0", "j1", "e")
    BODY = lambda s, j, e: tsub(inner, {"s0": s, "j1": j, "e": e})
    GD = lambda j: "( G\" ` %s )" % j
    assert pre == [("s0", D1), ("j1", Mm), ("e", GD("j1"))]
    pre14, in14 = qall(Y14q, "j1", "e")
    B14 = lambda j, e: tsub(in14, {"j1": j, "e": e})
    HMT = tinst(k97k.HMTALL("V0"), ML_F)
    HMTb = lambda t: tinst(k97k.HMTb("V0", t), ML_F)
    assert HMT == "A. t e. %s %s" % (NF, HMTb("t"))
    TG = lambda j, e: "( KTg ` <. D , ( ( B\" ` %s ) ` %s ) >. )" % (j, e)

    def ps(c2):
        sD = c2.get("s e. %s" % D1)
        facts = supply2(p, c2, KH_SPEC, ML_F, sD)
        hv = kasm.apply(p, c2, "khmvw", tinst(k97k.KHMV_H, ML_F), tinst(k97k.KHMV_C, ML_F), facts)
        hmt = c2.st("simpld", [hv], HMT)

        def pj(c3):
            jD = c3.get("%s e. %s" % (JV, Mm))

            def pe(c4):
                eD = c4.get("%s e. %s" % (EV, GD(JV)))
                y1 = rsp_at(p, c4, "j1", JV, Mm, lambda j: "A. e e. %s %s" % (GD(j), B14(j, "e")), c4.get(Y14q), up(p, jD, "%s e. %s" % (JV, Mm), [c3.H, c4.H]))
                y2 = rsp_at(p, c4, "e", EV, GD(JV), lambda e: B14(JV, e), y1, eD)
                b = B14(JV, EV)
                x1, x2, x34 = conj_parts(b)
                x3, x4 = conj_parts(x34)
                TGD = "%s e. %s" % (TG(JV, EV), NF)
                assert x3 == TGD
                tg = extract(p, c4, y2, (x1, x2, (x3, x4)), x3)
                h = rsp_at(p, c4, "t", TG(JV, EV), NF, HMTb, up(p, hmt, HMT, [c2.H, c3.H, c4.H]), tg)
                hb = HMTb(TG(JV, EV))
                l, r = kn4cw.split_bin(hb, "/\\")
                assert l == BODY("s", JV, EV), (l[:300], BODY("s", JV, EV)[:300])
                return c4.st("simpld", [h], l)
            return ral_intro(p, c3, "e", EV, GD(JV), lambda e: BODY("s", JV, e), pe)
        return ral_intro(p, c2, "j1", JV, Mm, lambda j: "A. e e. %s %s" % (GD(j), BODY("s", j, "e")), pj)
    ral_intro(p, c, "s0", "s", D1, lambda z: "A. j1 e. %s A. e e. %s %s" % (Mm, GD("j1"), BODY(z, "j1", "e")), ps)
    p.done()


# ------------------------------------------------------------------ knhc
HCK_SKIP = {"J e. %s" % Mm, "s e. %s" % D1, "S = %s" % SGs, "Q = %s" % knamesw.QM}
assert HCK_SKIP <= set(leaves(k98k.KHCW_H))
HCK_Q, HCK_SPEC = kquantw.quantify(leaves(k98k.KHCW_H), ML_F, HCK_SKIP, special={}, JDOM=Mm)
KNHC_H = grp(HCK_Q + [DEFH, DEFF, DEFK, DEFO])
KNHC_C = S5


def gen_knhcw():
    p = P("knhcw", "v2: the constructor fact ` HC ` at every level valuation and constructor of the auxiliary block, written with the per-constructor maps.")
    c = Ctx(p, KNHC_H)
    JV, = fresh(c, KNHC_C, 1)
    assert "s" not in c.H.split()
    pre, inner = qall(S5, "s0", "j1")
    B5 = lambda s, j: tsub(inner, {"s0": s, "j1": j})

    def ps(c2):
        sD = c2.get("s e. %s" % D1)

        def pj(c3):
            jD = c3.get("%s e. %s" % (JV, Mm))
            sD3 = up(p, sD, "s e. %s" % D1, [c2.H, c3.H])
            facts = supply2(p, c3, HCK_SPEC, ML_F, sD3, jv=JV, jD=jD)
            facts[two("J e. %s" % Mm, ML_F, JV)] = jD
            facts["s e. %s" % D1] = sD3
            facts[two("S = %s" % SGs, ML_F, JV)] = sgeq(p, c3)
            QD3 = two("Q = %s" % knamesw.QM, ML_F, JV)
            facts[QD3] = c3.st("a1i", [p.st("eqid", [], QD3)], QD3)
            CX = two(k98k.KHCW_C, ML_F, JV)
            k = kasm.apply(p, c3, "khcw", two(k98k.KHCW_H, ML_F, JV), CX, facts)
            cur, bis = chain(p, c3, B5("s", JV), def_eqs(p, c3, JV))
            assert cur == CX, (cur[:400], CX[:400])
            lab = k
            for b, prev, nxt in reversed(bis):
                lab = c3.st("mpbird", [lab, b], prev)
            return lab
        return ral_intro(p, c2, "j1", JV, Mm, lambda j: B5("s", j), pj)
    ral_intro(p, c, "s0", "s", D1, lambda z: "A. j1 e. %s %s" % (Mm, B5(z, "j1")), ps)
    p.done()


# ------------------------------------------------------------------ kpcjn, kpcfn : kpcj and kpcf without the constructor fact
PCtN = tinst((G2_, (A1_, A2_, B1_), ((PQ_, IHR_), CD_, "O e. %s" % NF)), k96c.mJ)
_kh = k96c.KPCJ_H
assert _kh[2] == ((k96c.WPQ, HC_L), "%s e. %s" % (Os("J"), NF))
KPCJN_H = (_kh[0], _kh[1], (k96c.WPQ, "%s e. %s" % (Os("J"), NF)))
KPCJN_C = tstr(PCtN)
_src = inspect.getsource(k96c.gen_kpcjw)
_h1 = """    p = P("kpcjw", "v2: the facts about the minor premise of constructor ` J ` that the conversion of minor premises ( krcvn2 ) needs, from its description ( kmnrz ) and the models' agreement off the auxiliary names.")
"""
_h2 = """    p = P("kpcjnw", "v2: ` kpcj ` without the constructor fact: the facts about the minor premise of constructor ` J ` that the conversion of minor premises needs, from its description and the models' agreement off the auxiliary names.")
"""
for _a, _b in ((_h1, _h2), ("    c = Ctx(p, KPCJ_H)\n", "    c = Ctx(p, KPCJN_H)\n"), ("    kasm.build(p, c, PCt, leaves)\n", "    kasm.build(p, c, PCtN, leaves)\n"), ("def gen_kpcjw():", "def gen_kpcjnw():")):
    assert _src.count(_a) == 1, _a
    _src = _src.replace(_a, _b)
_ns = dict(vars(k96c))
_ns["KPCJN_H"], _ns["PCtN"] = KPCJN_H, PCtN
exec(_src, _ns)
gen_kpcjnw = _ns["gen_kpcjnw"]

PERJN = [l for l in k96d.PERJ if l != HC_L]
PJtN = lambda j: k96d.nest([tinst(l, k96d.mj(j)) for l in PERJN])
PJN = lambda j: tstr(PJtN(j))
KPCFN_H = (k96d.KPCF_H[0], ("%s e. _om" % Mm, "A. j e. %s %s" % (Mm, PJN("j")), "A. j e. %s %s" % (Mm, k96d.DEF("j"))))
PCtNj = lambda j: tinst((G2_, (A1_, A2_, B1_), ((PQ_, IHR_), CD_, "O e. %s" % NF)), k96b.PCm(j))
PCjN = lambda j: tstr(PCtNj(j))
KPCFN_C = "A. j e. %s %s" % (Mm, PCjN("j"))


def gen_kpcfnw():
    p = P("kpcfnw", "v2: ` kpcf ` without the constructor fact: the facts about every constructor's minor premise that the conversion of minor premises needs, from the per-constructor hypotheses of ` kpcjn ` .")
    c = Ctx(p, KPCFN_H)
    assert "j0" not in c.H.split()

    def leaf_labels(cc, t, lab, out):
        if isinstance(t, str):
            out[t] = lab
            return
        rules = ("simpld", "simprd") if len(t) == 2 else ("simp1d", "simp2d", "simp3d")
        for i, x in enumerate(t):
            leaf_labels(cc, x, cc.st(rules[i], [lab], tstr(x)), out)

    def pj(c2):
        jM = c2.get("j0 e. %s" % Mm)
        jO = c2.st("syl2anc", [jM, c2.get("%s e. _om" % Mm), p.st("elnn", [], "( ( j0 e. %s /\\ %s e. _om ) -> j0 e. _om )" % (Mm, Mm))], "j0 e. _om")
        lv = {"j0 e. _om": jO}
        leaf_labels(c2, PJtN("j0"), rsp_at(p, c2, "j", "j0", Mm, PJN, c2.get("A. j e. %s %s" % (Mm, PJN("j"))), jM), lv)
        df = {}
        leaf_labels(c2, k96d.DEFt("j0"), rsp_at(p, c2, "j", "j0", Mm, k96d.DEF, c2.get("A. j e. %s %s" % (Mm, k96d.DEF("j"))), jM), df)
        m = k96d.mj("j0")
        Hk, Ck = tinst(KPCJN_H, m), tinst(KPCJN_C, m)
        kp = kasm.apply(p, c2, "kpcjnw", Hk, Ck, lv)
        lab, cur = kp, Ck
        for old, new, key in ((MNRk("j0"), "( W ` j0 )", "( W ` j0 ) = %s" % MNRk("j0")), (k96d.HHj("j0"), "( H' ` j0 )", "( H' ` j0 ) = %s" % k96d.HHj("j0")),
                              (Fs("j0"), "( F' ` j0 )", "( F' ` j0 ) = %s" % Fs("j0")), (Os("j0"), "( O' ` j0 )", "( O' ` j0 ) = %s" % Os("j0")),
                              (Ks("j0"), "( K' ` j0 )", "( K' ` j0 ) = %s" % Ks("j0"))):
            e = c2.st("eqcomd", [df[key]], "%s = %s" % (old, new))
            lab, cur = rw(p, c2, lab, cur, e, old, new)
        assert cur == PCjN("j0"), [x for x in zip(cur.split(), PCjN("j0").split()) if x[0] != x[1]][:5]
        return lab
    ral_intro(p, c, "j", "j0", Mm, PCjN, pj)
    p.done()


# ------------------------------------------------------------------ knpcf
PC_Q = G_Q + [x for x in J_Q if x not in G_Q]
KNPCF_H = grp(PC_Q + [MMO, DEFH, DEFF, DEFK, DEFO])
OUTN = ["A1", "A2", "B1", "IHR", "CD"]
KNPCF_C = tstr(grp([SQ[nm] for nm in OUTN]))


def gen_knpcfw():
    p = P("knpcfw", "v2: the minor premises' binder facts at every level valuation and constructor of the auxiliary block ( ` kpcfn ` ).")
    c = Ctx(p, KNPCF_H)
    JV, JW = fresh(c, KNPCF_C, 2)
    assert "s" not in c.H.split()
    TOPT = lambda z: grp(["A. j1 e. %s %s" % (Mm, COMPq(nm, z, "j1")) for nm in OUTN])
    PJb = lambda j: tinst(PJN(j), ML_P)
    DEFb = lambda j: tinst(k96d.DEF(j), ML_P)
    PJALL = "A. j e. %s %s" % (Mm, PJb("j"))
    DEFALL = "A. j e. %s %s" % (Mm, DEFb("j"))
    assert tinst(KPCFN_H[1], ML_P) == (MMO, PJALL, DEFALL)

    def ps(c2):
        sD = c2.get("s e. %s" % D1)
        facts = supply2(p, c2, G_SPEC, ML_P, sD)
        facts["s e. %s" % D1] = sD
        facts[tinst("S e. %s" % D1, ML_P)] = sgn_in(p, c2, "s")
        facts[tinst("S = %s" % SGs, ML_P)] = sgeq(p, c2)

        def kmv(c3, jv):
            """( c3.H -> ( ( KMmn ` D ) ` jv ) = MNRk ( jv ) )"""
            jD = c3.get("%s e. %s" % (jv, Mm))
            jO = c3.st("syl2anc", [jD, c3.get(MMO), p.st("elnn", [], "( ( %s e. %s /\\ %s ) -> %s e. _om )" % (jv, Mm, MMO, jv))], "%s e. _om" % jv)
            mv = c3.st("syl", [c3.get("D e. _V"), p.st("kmmnval", [], "( D e. _V -> %s = %s )" % (KMMN, MNRFx))], "%s = %s" % (KMMN, MNRFx))
            f1 = c3.st("fveq1d", [mv], "( %s ` %s ) = ( %s ` %s )" % (KMMN, jv, MNRFx, jv))
            assert MNRFx == "( a' e. _om |-> %s )" % MNRk("a'")
            f2 = c3.st("syl", [jO, p.st("fvmpt", [p.st("!cong", [], "( a' = %s -> %s = %s )" % (jv, MNRk("a'"), MNRk(jv))), p.st("eqid", [], "%s = %s" % (MNRFx, MNRFx)), p.st("fvex", [], "%s e. _V" % MNRk(jv))],
                                         "( %s e. _om -> ( %s ` %s ) = %s )" % (jv, MNRFx, jv, MNRk(jv)))], "( %s ` %s ) = %s" % (MNRFx, jv, MNRk(jv)))
            return c3.st("eqtrd", [f1, f2], "( %s ` %s ) = %s" % (KMMN, jv, MNRk(jv)))

        def pdef(c3):
            eqs = def_eqs(p, c3, JV)
            f = {"%s = %s" % (nm, ex): lab for lab, nm, ex in eqs}
            f["( %s ` %s ) = %s" % (KMMN, JV, MNRk(JV))] = kmv(c3, JV)
            return kasm.build(p, c3, tinst(k96d.DEFt(JV), ML_P), f)
        defall = ral_intro(p, c2, "j", JV, Mm, DEFb, pdef)

        def ppj(c3):
            jD = c3.get("%s e. %s" % (JV, Mm))
            sD3 = up(p, sD, "s e. %s" % D1, [c2.H, c3.H])
            fj = supply2(p, c3, J_SPEC, ML_P, sD3, jv=JV, jD=jD)
            T = tinst(tinst(PJtN("J"), ML_P), {"J": JV})
            assert tstr(T) == PJb(JV)
            return kasm.build(p, c3, T, fj)
        pjall = ral_intro(p, c2, "j", JV, Mm, PJb, ppj)
        facts[PJALL] = pjall
        facts[DEFALL] = defall
        PCFs = tinst(KPCFN_C, ML_P)
        pcf = kasm.apply(p, c2, "kpcfnw", tinst(KPCFN_H, ML_P), PCFs, facts)
        PCb = lambda j: tinst(PCjN(j), ML_P)
        assert PCFs == "A. j e. %s %s" % (Mm, PCb("j"))
        outs = {}
        for nm in OUTN:
            def pc(c3, nm=nm):
                jD = c3.get("%s e. %s" % (JW, Mm))
                r = rsp_at(p, c3, "j", JW, Mm, PCb, up(p, pcf, PCFs, [c2.H, c3.H]), jD)
                return extract(p, c3, r, tinst(PCtNj(JW), ML_P), COMPq(nm, "s", JW))
            outs["A. j1 e. %s %s" % (Mm, COMPq(nm, "s", "j1"))] = ral_intro(p, c2, "j1", JW, Mm, lambda j, nm=nm: COMPq(nm, "s", j), pc)
        return kasm.build(p, c2, TOPT("s"), outs)
    top = ral_intro(p, c, "s0", "s", D1, lambda z: tstr(TOPT(z)), ps)
    TOP = "A. s0 e. %s %s" % (D1, tstr(TOPT("s0")))
    cc = Ctx(p, TOPT("s0"))
    res = {}
    for nm in OUTN:
        X = "A. j1 e. %s %s" % (Mm, COMPq(nm, "s0", "j1"))
        im = cc.get(X)
        ri = p.st("ralimi", [im], "( %s -> A. s0 e. %s %s )" % (TOP, D1, X))
        res[SQ[nm]] = c.st("syl", [top, ri], SQ[nm])
    kasm.build(p, c, grp([SQ[nm] for nm in OUTN]), res)
    p.done()


if __name__ == "__main__":
    for _g in (gen_knhmrw, gen_knhcw, gen_kpcjnw, gen_kpcfnw, gen_knpcfw):
        _g()
    open("k100d.msrc", "w").write("\n".join(kh.L) + "\n")
