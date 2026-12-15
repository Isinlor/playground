#!/usr/bin/env python3
"""Step 4c, M5 (k44, twentieth part): the left side of rule ` J ` of a
mutual block at a valuation ` W ` of its binders, with the recursor's
valuation ` z' ` built by ` kmiozz ` (k30v for a mutual block, at the owner
` O ( J ) ` of constructor ` J ` with the recursor named ` ( R ` O ( J ) ) ` ).
` kmiozix ` : the indices of ` z' ` are the values at ` W ` of the codomain's
index arguments ( ` kpvpos ` , ` kinmo ` , ` kilift ` , ` kiinsl ` );
` kmiovl ` : the value of the left side's body is the recursor's step at the
constructor's tree, its children and their values ` G ` ( ` kmvrbap ` ,
` kmvrbtr ` , ` kmvrbeq ` ); ` kmiogp ` : the children's values in the right
side's forms; ` kmiovt ` : the left side's body lies in the rule type's
body, whose motive is the owner's ( ` kmvrbpt ` , ` kmvgd4 ` ).
Writes k44t.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, trep, rw, eq_sub
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import PARt, BD, INSL, LIFT, SPA, RS
from k41h import Pp, Mm, NF, Cs, Fs
from k16c import XTl, KIl
import k16d
import k24m
import k41f
import k43a
import k43b
import k43d
import k43g as k24p
import k44a
import k44b
import k44g as k30g
import k44k
import k44m as k30o
import k44r as k30t
from k44r import SG, fJ, KIOG_L, Z0jZ, MV, rule_basics, OJ, TBO, Qq, NN, As, NFM, RO
from k41g import MTF, MNRF
from karith import Arith

Bs = k43b.Bs
USp = k44b.USp
KLO = UL = k44b.KLO
MNF = "( %s +o %s )" % (Mm, NF)
LO2m, IT2Lm = k44b._NS["LO2"], k44b._NS["IT2L"]
CJm = "<. 2o , <. %s , %s >. >." % (k43b.Ks("J"), USp)
MH = {"Z": "z'", "V": "H", "H": MTF, "G": MNRF, "E": OJ}
KSB = "( KSb ` <. %s , suc %s >. )" % (NF, OJ)
FMm = "( ( %s +o %s ) +o %s )" % (fJ, Mm, KSB)
MOm = "<. (/) , %s >." % FMm
assert k30t.k30n.SGj == k30t.k30f.SGj


class _K28o:
    """k28o's names at the owner"""
    RTG2 = TBO(k43d.RTG2)
    ZZ, X1, PR, X0 = TBO(k43b.ZZ), k43b.X1, k43b.PR, k43a.X0
    Ks = staticmethod(k43b.Ks)
    FRBx = TBO(k43d.FRBx)
    PZ, PZw, HH, CYZ = TBO(k43b.PZ), TBO(k43b.PZw), TBO(k43b.HH), TBO(k43b.CYZ)
    KVRBPT_H, KVRBPT_C = TBO(k43b.KMVRBPT_H), TBO(k43d.KMVRBPT_C)
    KVRCs, KVRC_H = TBO(k43b.KVRCs), TBO(k43b.KVRC_H)
    VRDb_H, D4Cb = TBO(k43b.VRDb_H), TBO(k43b.TB(k43a.D4C))
    MO = TBO(k43b.MOE)
    RECz = staticmethod(lambda w: tinst(k43b.RECz("w@"), {"E": OJ, "w@": w}))
    IMG = staticmethod(lambda v: tinst(k43b.IMG("v@"), {"E": OJ, "v@": v}))


k28o = _K28o
assert tinst(k44k.KHHG_C, MH) == "%s = H" % k28o.HH


grp = k30o.grp
RTG2 = k28o.RTG2
NR = TBO(k41f.NRm)
SPM = "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
CODt = BD(k44b.LFJ, fJ)
MAJt = k30t.MAJm
Bj = k24p.Bj
Gj = k24p.Gj
assert Bj == Bs("J")
ZXz = "z' e. %s" % XTl(RTG2, NR, R0, "s", "U")
ZZq = "%s = %s" % (k28o.ZZ, Z0jZ)
Z00 = "( z' ` (/) ) = %s" % MV
XSz = tinst(k30g.XS, {"E": OJ, "V": "H"})
KIOZ_L = KIOG_L + [ZXz, ZZq, Z00, XSz]
KIOZ_H = grp(KIOZ_L)
TOKZ = set(tstr(KIOZ_H).split())
WG = lambda e: KIl(e, "W", "s", "U")
ZIXb = lambda o: "( z' ` suc %s ) = %s" % (o, WG("( %s KAg %s )" % (CODt, o)))
ZIX = "A. o e. %s %s" % (Qq, ZIXb("o"))
ZCv = "( v e. _om |-> ( W ` if ( v e. %s , v , ( %s +o v ) ) ) )" % (fJ, NFM)


def fresh_ok(*vs):
    for v in vs:
        assert v not in TOKZ, v


def zcv_eq(p, c, f, fv):
    """( H -> ZCv = Z ) from FVZ and PRM , through the fresh variable fv"""
    import k44l as k30n
    g = c.get
    zD = g("Z e. %s" % D2)
    body = lambda v: "( W ` if ( %s e. %s , %s , ( %s +o %s ) ) )" % (v, fJ, v, NFM, v)
    ZCf = "( %s e. _om |-> %s )" % (fv, body(fv))
    ZF = "( %s e. _om |-> ( Z ` %s ) )" % (fv, fv)
    c2 = Ctx(p, (c.t, "%s e. _om" % fv))
    ch = [c.H, c2.H]
    L = lambda lab, st: up(p, lab, st, ch)
    vo = c2.get("%s e. _om" % fv)
    GOAL = "%s = ( Z ` %s )" % (body(fv), fv)
    # v e. fJ
    ca = Ctx(p, (c2.t, "%s e. %s" % (fv, fJ)))
    cha = ch + [ca.H]
    vf = ca.get("%s e. %s" % (fv, fJ))
    a1 = ca.st("fveq2d", [ca.st("iftrued", [vf], "if ( %s e. %s , %s , ( %s +o %s ) ) = %s" % (fv, fJ, fv, NFM, fv, fv))], "%s = ( W ` %s )" % (body(fv), fv))
    fz = rsp_at(p, ca, "o", fv, fJ, lambda o: "( Z ` %s ) = ( W ` %s )" % (o, o), up(p, g(k30n.FVZ), k30n.FVZ, cha), vf)
    ga = ca.st("eqtr4d", [a1, fz], GOAL)
    # v not in fJ : v = fJ + l
    cb = Ctx(p, (c2.t, "-. %s e. %s" % (fv, fJ)))
    chb = ch + [cb.H]
    Lb = lambda lab, st: up(p, lab, st, chb)
    nv = cb.get("-. %s e. %s" % (fv, fJ))
    b1 = cb.st("fveq2d", [cb.st("iffalsed", [nv], "if ( %s e. %s , %s , ( %s +o %s ) ) = ( %s +o %s )" % (fv, fJ, fv, NFM, fv, NFM, fv))], "%s = ( W ` ( %s +o %s ) )" % (body(fv), NFM, fv))
    fO3, vO3 = Lb(f["fO"], "%s e. _om" % fJ), Lb(vo, "%s e. _om" % fv)
    fon = cb.st("syl", [fO3, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (fJ, fJ))], "%s e. On" % fJ)
    von = cb.st("syl", [vO3, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (fv, fv))], "%s e. On" % fv)
    ss = cb.st("mpbird", [nv, cb.st("syl2anc", [fon, von, p.st("ontri1", [], "( ( %s e. On /\\ %s e. On ) -> ( %s C_ %s <-> -. %s e. %s ) )" % (fJ, fv, fJ, fv, fv, fJ))], "( %s C_ %s <-> -. %s e. %s )" % (fJ, fv, fv, fJ))], "%s C_ %s" % (fJ, fv))
    lv = "l"
    fresh_ok(lv)
    ex = cb.st("mpbid", [ss, cb.st("syl2anc", [fO3, vO3, p.st("nnawordex", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s C_ %s <-> E. %s e. _om ( %s +o %s ) = %s ) )" % (fJ, fv, fJ, fv, lv, fJ, lv, fv))],
                                         "( %s C_ %s <-> E. %s e. _om ( %s +o %s ) = %s )" % (fJ, fv, lv, fJ, lv, fv))], "E. %s e. _om ( %s +o %s ) = %s" % (lv, fJ, lv, fv))
    GB = "( W ` ( %s +o %s ) ) = ( Z ` %s )" % (NFM, fv, fv)
    c4 = Ctx(p, ((cb.t, "%s e. _om" % lv), "( %s +o %s ) = %s" % (fJ, lv, fv)))
    ch4 = chb + [tstr((cb.t, "%s e. _om" % lv)), c4.H]
    L4 = lambda lab, st: up(p, lab, st, ch4)
    jo, jd = c4.get("%s e. _om" % lv), c4.get("( %s +o %s ) = %s" % (fJ, lv, fv))
    PB = lambda j_: "( Z ` ( %s +o %s ) ) = ( W ` ( %s +o ( %s +o %s ) ) )" % (fJ, j_, fJ, NFM, j_)
    pr = rsp_at(p, c4, "j", lv, "_om", PB, L4(g(k30n.PRM), k30n.PRM), jo)
    A4 = Arith(p, c4, {fJ: L4(f["fO"], "%s e. _om" % fJ), Mm: L4(f["sM"], "%s e. _om" % Mm), NF: L4(f["sN"], "%s e. _om" % NF), lv: jo})
    ar = A4.eq("( %s +o ( %s +o %s ) )" % (fJ, NFM, lv), "( %s +o ( %s +o %s ) )" % (NFM, fJ, lv))
    q1 = c4.st("eqtrd", [pr, c4.st("fveq2d", [ar], "( W ` ( %s +o ( %s +o %s ) ) ) = ( W ` ( %s +o ( %s +o %s ) ) )" % (fJ, NFM, lv, NFM, fJ, lv))],
               "( Z ` ( %s +o %s ) ) = ( W ` ( %s +o ( %s +o %s ) ) )" % (fJ, lv, NFM, fJ, lv))
    q2, Q2 = rw(p, c4, q1, "( Z ` ( %s +o %s ) ) = ( W ` ( %s +o ( %s +o %s ) ) )" % (fJ, lv, NFM, fJ, lv), jd, "( %s +o %s )" % (fJ, lv), fv)
    q3 = c4.st("eqcomd", [q2], GB)
    rl = p.st("rexlimdva", [p.st("ex", [q3], "( %s -> ( ( %s +o %s ) = %s -> %s ) )" % (tstr((cb.t, "%s e. _om" % lv)), fJ, lv, fv, GB))],
              "( %s -> ( E. %s e. _om ( %s +o %s ) = %s -> %s ) )" % (cb.H, lv, fJ, lv, fv, GB))
    gb = cb.st("eqtrd", [b1, cb.st("mpd", [ex, rl], GB)], GOAL)
    gl = p.st("pm2.61dan", [ga, gb], "( %s -> %s )" % (c2.H, GOAL))
    m = p.st("mpteq2dva", [gl], "( %s -> %s = %s )" % (c.H, ZCf, ZF))
    zfn = c.st("syl", [c.st("syl", [zD, p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW"), p.st("ffn", [], "( Z : _om --> LW -> Z Fn _om )")], "Z Fn _om")
    zm = c.st("sylib", [zfn, p.st("dffn5", [], "( Z Fn _om <-> Z = %s )" % ZF)], "Z = %s" % ZF)
    cv = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = %s -> %s = %s )" % (fv, body("v"), body(fv)))], "%s = %s" % (ZCv, ZCf))], "%s = %s" % (ZCv, ZCf))
    return c.st("eqtr4d", [c.st("eqtrd", [cv, m], "%s = %s" % (ZCv, ZF)), zm], "%s = Z" % ZCv)


def gen_kmiozix():
    p = P("kmiozix", "At a valuation of the binders of rule ` J ` of a mutual block with the recursor's valuation ` z' ` at the constructor's tree: the indices of ` z' ` are the values of the rule's codomain's index arguments.")
    c = Ctx(p, KIOZ_H)
    g = c.get
    f = rule_basics(p, c)
    sS, sU, sT, sD, jM, sP, sM, sQ, sgd = f["sS"], f["sU"], f["sT"], f["sD"], f["jM"], f["sP"], f["sM"], f["sQ"], f["sgd"]
    fresh_ok("c", "d", "l")
    sY, agr = g("Y e. ~P _om"), g(k16d.AGR)
    sW, zD = g("W e. %s" % D2), g("Z e. %s" % D2)
    gcj = f["gcj"]
    NA = "( %s +o %s )" % (Pp, fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (k28o.Ks("J"), KPS(Cs("J"), NA), k16d.SPA_(Bs("J"), Qq)))
    spB = c.st("simp3d", [g2], k16d.SPA_(Bs("J"), Qq))
    lf = k44b.kmlfsp_at(p, c, NFM, Arith(p, c, {NF: f["sN"], Mm: sM}).mem(NFM), [sP, sQ, f["cK"], f["fO"], f["kpc"], spB])
    lo2 = c.st("simp2d", [lf], trep(LO2m, "L", NFM))
    IT2 = lambda o: trep(IT2Lm(o), "L", NFM)
    sp2 = c.st("simprd", [lo2], "A. o e. %s %s" % (Qq, IT2("o")))
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    pf = c.st("syl2anc", [sP, f["fO"], p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, fJ, NA))], "%s e. _om" % NA)
    bjK = c.st("syl3anc", [f["cK"], pf, f["kpc"], p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs("J"), NA, KPS(Cs("J"), NA), Bj))], "%s e. KEx" % Bj)
    xq = k30t.xcp_eq(p, c, f)
    shZ = c.st("eleqtrd", [g(k30t.SHX), xq], "%s e. %s" % (k30t.SHZg, k30t.XPz))
    spj = k30t.pjs_at(p, c, k24p.SPJ, g(k30t.PJS[k24p.SPJ]), shZ, k30t.SHZg, jM)
    SPJp = k30o.conj_split(k24p.SPJ)
    sj1, sj2 = c.st("simpld", [spj], SPJp[0]), c.st("simprd", [spj], SPJp[1])
    SPH = k30o.conj_split(SPJp[0])[0]
    assert SPH == SPA(Bj, NN)
    sph = c.st("simpld", [sj1], SPH)
    NMB = k30o.conj_split(SPJp[1])[1]
    nmb = c.st("simprd", [sj2], NMB)
    SHG = "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( %s ` k ) )" % (NN, NN, NN, Bj, Gj)
    shg = c.st("syl", [nn, p.st("kgsh", [], "( %s e. _om -> %s )" % (NN, SHG))], SHG)
    GKX = "A. k e. %s ( %s ` k ) e. KEx" % (NN, Gj)
    gkx = c.st("syl3anc", [bjK, nn, sph, p.st("kgkx", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (Bj, NN, SPH, GKX))], GKX)
    agK = c.st("simprd", [c.st("syl3anc", [bjK, nn, sph, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (Bj, NN, SPH, Bj, NN, NN, Bj))],
                                    "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (Bj, NN, NN, Bj))], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, Bj))
    gV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % Gj)], "%s e. _V" % Gj)
    qsN = c.st("syl2anc", [sQ, sP, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))
    zcv = zcv_eq(p, c, f, "d")
    ej = c.st("a1i", [f["ej"]], "%s = %s" % (k30t.k30n.SGj, SG))
    SRU = "( s e. %s /\\ W e. %s /\\ U e. %s )" % (D1, D2, D3)
    sru = c.st("3jca", [sS, sW, sU], SRU)
    sm1 = Arith(p, c, {NF: f["sN"], Mm: sM}).mem(NFM)
    X1 = k28o.X1
    IFq = lambda x: "( %s ` if ( %s e. %s , %s , ( %s +o %s ) ) )" % (X1, x, Qq, x, MNF, x)

    def pz(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        cQ = c2.get("c e. %s" % Qq)
        sQ2 = L(sQ, "%s e. _om" % Qq)
        co = c2.st("syl2anc", [cQ, sQ2, p.st("elnn", [], "( ( c e. %s /\\ %s e. _om ) -> c e. _om )" % (Qq, Qq))], "c e. _om")
        cN = c2.st("sseldd", [L(qsN, "%s C_ %s" % (Qq, NN)), cQ], "c e. %s" % NN)
        # z' at suc c is ZZ at c
        q1 = fvmpt_at(p, c2, "q'", k28o.ZZ, IFq, "c", co, p.st("fvex", [], "%s e. _V" % IFq("c")))
        q2 = c2.st("fveq2d", [c2.st("iftrued", [cQ], "if ( c e. %s , c , ( %s +o c ) ) = c" % (Qq, MNF))], "%s = ( %s ` c )" % (IFq("c"), X1))
        q3 = fvmpt_at(p, c2, "u'", X1, lambda x: "( z' ` ( 1o +o %s ) )" % x, "c", co, p.st("fvex", [], "( z' ` ( 1o +o c ) ) e. _V"))
        A = Arith(p, c2, {"c": co})
        q4 = c2.st("fveq2d", [A.eq("( 1o +o c )", "suc c")], "( z' ` ( 1o +o c ) ) = ( z' ` suc c )")
        zz = c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [q1, q2], "( %s ` c ) = ( %s ` c )" % (k28o.ZZ, X1)), q3], "( %s ` c ) = ( z' ` ( 1o +o c ) )" % k28o.ZZ), q4], "( %s ` c ) = ( z' ` suc c )" % k28o.ZZ)
        z0 = c2.st("fveq1d", [L(g(ZZq), ZZq)], "( %s ` c ) = ( %s ` c )" % (k28o.ZZ, Z0jZ))
        e1 = c2.st("eqtr3d", [zz, z0], "( z' ` suc c ) = ( %s ` c )" % Z0jZ)
        # kpvpos
        KPH = tinst(k24m.KPVPOS_H, {"S": SG, "R": "Z", "N": NN, "G": Gj, "B": Bj, "C": "c"})
        KPC = tsub(k24m.KPVPOS_C, {"S": SG, "R": "Z", "N": NN, "G": Gj, "B": Bj, "C": "c"})
        Bc = "( %s KAg c )" % Bj
        assert KPC == "( %s ` c ) = %s" % (Z0jZ, KIl(Bc, "Z", SG, "T")), KPC[:300]
        kp = kasm.apply(p, c2, "kpvpos", KPH, KPC, {"%s e. %s" % (SG, D1): L(sgd, "%s e. %s" % (SG, D1)), "Z e. %s" % D2: L(zD, "Z e. %s" % D2), "T e. %s" % D3: L(sT, "T e. %s" % D3),
                                                     "%s e. _om" % NN: L(nn, "%s e. _om" % NN), "%s e. _V" % Gj: L(gV, "%s e. _V" % Gj), SHG: L(shg, SHG), GKX: L(gkx, GKX), "c e. %s" % NN: cN})
        # kinmo : T and U agree on the argument
        bK = rsp_at(p, c2, "o", "c", NN, lambda o: "( %s KAg %s ) e. KEx" % (Bj, o), L(agK, "A. o e. %s ( %s KAg o ) e. KEx" % (NN, Bj)), cN)
        nmc = rsp_at(p, c2, "o", "c", NN, lambda o: "( ( KNm ` ( %s KAg %s ) ) ` Y ) = 1o" % (Bj, o), L(nmb, NMB), cN)
        KH = "( ( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o ) /\\ ( %s e. %s /\\ Z e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) )" % (Bc, Bc, SG, D1, D2, D3, D3, k16d.AGR)
        kh_ = c2.st("3jca", [c2.st("3jca", [bK, L(sY, "Y e. ~P _om"), nmc], "( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o )" % (Bc, Bc)),
                             c2.st("jca", [L(sgd, "%s e. %s" % (SG, D1)), L(zD, "Z e. %s" % D2)], "( %s e. %s /\\ Z e. %s )" % (SG, D1, D2)),
                             c2.st("jca", [c2.st("jca", [L(sT, "T e. %s" % D3), L(sU, "U e. %s" % D3)], "( T e. %s /\\ U e. %s )" % (D3, D3)), L(agr, k16d.AGR)], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, k16d.AGR))], KH)
        km = c2.st("syl", [kh_, p.st("kinmo", [], "( %s -> %s = %s )" % (KH, KIl(Bc, "Z", SG, "T"), KIl(Bc, "Z", SG, "U")))], "%s = %s" % (KIl(Bc, "Z", SG, "T"), KIl(Bc, "Z", SG, "U")))
        # the codomain's argument at W
        AGc = "( %s KAg c )" % CODt
        it = rsp_at(p, c2, "o", "c", Qq, IT2, L(sp2, "A. o e. %s %s" % (Qq, IT2("o"))), cQ)
        LIc = LIFT(INSL(Bc, USp), NFM, fJ)
        i3 = c2.st("fveq1d", [c2.st("fveq2d", [c2.st("simprd", [it], "%s = %s" % (AGc, LIc))], "( KI ` %s ) = ( KI ` %s )" % (AGc, LIc))], "%s = %s" % (WG(AGc), WG(LIc)))
        ibK = c2.st("syl2anc", [bK, c2.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO)), p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (Bc, USp, KLO, INSL(Bc, USp)))], "%s e. KEx" % INSL(Bc, USp))
        i4 = c2.st("syl3anc", [ibK, c2.st("jca", [L(sm1, "%s e. _om" % NFM), L(f["fO"], "%s e. _om" % fJ)], "( %s e. _om /\\ %s e. _om )" % (NFM, fJ)), L(sru, SRU),
                                  p.st("kilift", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ %s e. _om ) /\\ %s ) -> %s = %s )" % (INSL(Bc, USp), NFM, fJ, SRU, WG(LIc), KIl(INSL(Bc, USp), ZCv, "s", "U")))],
                   "%s = %s" % (WG(LIc), KIl(INSL(Bc, USp), ZCv, "s", "U")))
        i5, _ = rw(p, c2, i4, "%s = %s" % (WG(LIc), KIl(INSL(Bc, USp), ZCv, "s", "U")), L(zcv, "%s = Z" % ZCv), ZCv, "Z")
        SGj = k30t.k30n.SGj
        i6 = c2.st("syl3anc", [bK, c2.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, UL))], "%s e. %s" % (USp, UL)), c2.st("3jca", [L(sS, "s e. %s" % D1), L(zD, "Z e. %s" % D2), L(sU, "U e. %s" % D3)], "( s e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)),
                                  p.st("kiinsl", [], "( ( %s e. KEx /\\ %s e. %s /\\ ( s e. %s /\\ Z e. %s /\\ U e. %s ) ) -> %s = %s )" % (Bc, USp, UL, D1, D2, D3, KIl(INSL(Bc, USp), "Z", "s", "U"), KIl(Bc, "Z", SGj, "U")))],
                   "%s = %s" % (KIl(INSL(Bc, USp), "Z", "s", "U"), KIl(Bc, "Z", SGj, "U")))
        i7, _ = rw(p, c2, i6, "%s = %s" % (KIl(INSL(Bc, USp), "Z", "s", "U"), KIl(Bc, "Z", SGj, "U")), L(ej, "%s = %s" % (SGj, SG)), SGj, SG)
        w1 = c2.st("eqtrd", [c2.st("eqtrd", [i3, i5], "%s = %s" % (WG(AGc), KIl(INSL(Bc, USp), "Z", "s", "U"))), i7], "%s = %s" % (WG(AGc), KIl(Bc, "Z", SG, "U")))
        e2 = c2.st("eqtrd", [c2.st("eqtrd", [e1, kp], "( z' ` suc c ) = %s" % KIl(Bc, "Z", SG, "T")), km], "( z' ` suc c ) = %s" % KIl(Bc, "Z", SG, "U"))
        return c2.st("eqtr4d", [e2, w1], ZIXb("c"))
    ral_intro(p, c, "o", "c", Qq, ZIXb, pz)
    p.done()


# ------------------------------------------------------------------ kiovl : the left side's value
import k42n as k28n
import k44d as k30d
import k44e as k30e
import k44h as k30h
import k44k as k30l
import k44o as k30q
import k44s as k30u
from k44r import PHA, TRFA, CYZZ, LABZZ, TGXZ, SHZg, KIOG_H, KIOMV_C, FCxs
LABZ, BX = k30o.LABZ, k30o.BX
PZ, HH = k28o.PZ, k28o.HH
FGy0 = "LamL y e. %s ( A ` y )" % BX
LM = {"S": SG, "Z": PZ, "H": HH, "X": LABZ, "F": FGy0, "G": "G"}
LGLM = tinst(k30h.LG, LM)
GLM = "G = %s" % LGLM
KIOL_L = KIOZ_L + [GLM]
KIOL_H = grp(KIOL_L)
TOKL = set(tstr(KIOL_H).split())
LBr = tinst(k30e.APPt, {"C": CODt, "K": fJ, "M": MAJt, "R": RO, "E": OJ})
assert LBr in k44a.RLm
YBr = "<. 3o , <. %s , %s >. >." % (RS(CODt, Qq, MOm), MAJt)
assert YBr in k44a.RYm
KIOVL_C = "%s = %s" % (WG(LBr), k30u.VALf)


def pick(tok, n=1):
    import string
    cands = [x for x in list(string.ascii_lowercase) + [x + "'" for x in string.ascii_lowercase] if x not in tok]
    return cands[:n]


def left_basics(p, c, f):
    """CODt e. KEx , SPA ( CODt , Q ) , MAJt e. KEx , sp2 (k17d's kiota)"""
    sP, sQ, sM = f["sP"], f["sQ"], f["sM"]
    NA = "( %s +o %s )" % (Pp, fJ)
    g2 = c.st("simprd", [f["gcj"]], "( %s e. _om /\\ %s /\\ %s )" % (k28o.Ks("J"), KPS(Cs("J"), NA), k16d.SPA_(Bs("J"), Qq)))
    spB = c.st("simp3d", [g2], k16d.SPA_(Bs("J"), Qq))
    lf = k44b.kmlfsp_at(p, c, NFM, Arith(p, c, {NF: f["sN"], Mm: sM}).mem(NFM), [sP, sQ, f["cK"], f["fO"], f["kpc"], spB])
    lo1, lo2 = c.st("simp1d", [lf], trep(k44b.LO1, "L", NFM)), c.st("simp2d", [lf], trep(LO2m, "L", NFM))
    blK = c.st("simp3d", [lo1], "%s e. KEx" % CODt)
    IT2 = lambda o: trep(IT2Lm(o), "L", NFM)
    sp2 = c.st("simprd", [lo2], "A. o e. %s %s" % (Qq, IT2("o")))
    fv = pick(set(tstr(c.t).split()))[0]
    spaC = ral_intro(p, c, "o", fv, Qq, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (CODt, o),
                     lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", fv, Qq, IT2, up(p, sp2, "A. o e. %s %s" % (Qq, IT2("o")), [c.H, c2.H]), c2.get("%s e. %s" % (fv, Qq)))], "( 1st ` ( %s KSp %s ) ) = 3o" % (CODt, fv)))
    usK = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    cjK = c.st("syl2anc", [f["ksO"], usK, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (k28o.Ks("J"), USp, KLO, CJm))], "%s e. KEx" % CJm)
    K2 = "( ( %s +o %s ) +o %s )" % (fJ, Mm, NF)
    A = Arith(p, c, {fJ: f["fO"], Mm: sM, NF: f["sN"]})
    k2o = A.mem(K2)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KB = lambda h, cc, s_: "( ( KBa ` <. %s , %s >. ) ` %s )" % (h, cc, s_)
    kbe = lambda hl, h, cl, cc, sl, s_: c.st("syl3anc", [hl, cl, sl, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (h, cc, s_, KB(h, cc, s_)))], "%s e. KEx" % KB(h, cc, s_))
    in1 = kbe(cjK, CJm, sP, Pp, k2o, K2)
    majK = kbe(in1, KB(CJm, Pp, K2), f["fO"], fJ, z0, "(/)")
    assert KB(KB(CJm, Pp, K2), fJ, "(/)") == MAJt
    return dict(blK=blK, spaC=spaC, majK=majK, sp2=sp2, IT2=IT2)


def zsh_of(p, c, f):
    """( H -> A. v e. SPM ( z' ` ( suc Q +o v ) ) = ( W ` ( fJ +o v ) ) )"""
    g = c.get
    fv = pick(set(tstr(c.t).split()))[0]
    B = lambda v: "( z' ` ( suc %s +o %s ) ) = ( W ` ( %s +o %s ) )" % (Qq, v, fJ, v)

    def pr(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        vS = c2.get("%s e. %s" % (fv, SPM))
        A = Arith(p, c2, {Pp: L(f["sP"], "%s e. _om" % Pp), Mm: L(f["sM"], "%s e. _om" % Mm), NF: L(f["sN"], "%s e. _om" % NF)})
        so = A.mem(SPM)
        vo = c2.st("syl2anc", [vS, so, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (fv, SPM, SPM, fv))], "%s e. _om" % fv)
        a = rsp_at(p, c2, "v", fv, SPM, lambda v: "( z' ` ( suc %s +o %s ) ) = ( H ` %s )" % (Qq, v, v), L(g(XSz), XSz), vS)
        b = rsp_at(p, c2, "v", fv, "_om", lambda v: "( W ` ( %s +o %s ) ) = ( H ` %s )" % (fJ, v, v), L(g(k30o.WSH), k30o.WSH), vo)
        return c2.st("eqtr4d", [a, b], B(fv))
    return ral_intro(p, c, "v", fv, SPM, B, pr)


def gen_kmiovl():
    p = P("kmiovl", "At a valuation ` W ` of the binders of rule ` J ` of a mutual block: the value of the left side's body is the recursor's step at the constructor's tree, its children and their values ` G ` .")
    c = Ctx(p, KIOL_H)
    g = c.get
    f = rule_basics(p, c)
    sS, sU, sT, sD, jM, sP, sM, sQ, sgd = f["sS"], f["sU"], f["sT"], f["sD"], f["jM"], f["sP"], f["sM"], f["sQ"], f["sgd"]
    lb = left_basics(p, c, f)
    zsh = zsh_of(p, c, f)
    zix = kasm.apply(p, c, "kmiozix", KIOZ_H, ZIX, {})
    MAP = {"W": "W", "K": fJ, "C": CODt, "M": MAJt, "Z": "z'", "E": OJ, "R": RO}
    KAH = tinst(k30e.KVRBAP_H, MAP)
    fa = {"%s e. KEx" % CODt: lb["blK"], SPA(CODt, Qq): lb["spaC"], "%s e. KEx" % MAJt: lb["majK"], "%s e. _om" % fJ: f["fO"], tinst(k30e.ZSH, MAP): zsh, tinst(k30e.ZIX, MAP): zix}
    miss = kasm.missing(c, KAH, fa)
    assert not miss, [m_[:200] for m_ in miss]
    ap = kasm.apply(p, c, "kmvrbap", KAH, tinst(k30e.KVRBAP_C, MAP), fa)
    FRZ = "( %s ` z' )" % k28o.FRBx
    # the recursion at the constructor's tree
    mv = kasm.apply(p, c, "kmiomv", KIOG_H, KIOMV_C, {})
    mvz = c.st("simp1d", [mv], "%s = ( %s ` Z )" % (MV, FCxs))
    pha = g(PHA)
    tC = c.st("simp1d", [pha], "%s e. %s" % (TRFA, CYZZ))
    tCz, _ = rw(p, c, tC, "%s e. %s" % (TRFA, CYZZ), c.st("eqcomd", [g(ZZq)], "%s = %s" % (Z0jZ, k28o.ZZ)), Z0jZ, k28o.ZZ)
    cn = Ctx(p, (c.t, "-. %s" % k28o.PR))
    chn = [c.H, cn.H]
    x0 = cn.st("eqtrd", [cn.st("eqtrd", [up(p, g(Z00), Z00, chn), up(p, mvz, "%s = ( %s ` Z )" % (MV, FCxs), chn)], "( z' ` (/) ) = ( %s ` Z )" % FCxs),
                         cn.st("mpd", [cn.get("-. %s" % k28o.PR), cn.st("simp2d", [up(p, pha, PHA, chn)], "( -. %s -> ( %s ` Z ) = %s )" % (k28o.PR, FCxs, TRFA))], "( %s ` Z ) = %s" % (FCxs, TRFA))],
                 "( z' ` (/) ) = %s" % TRFA)
    X0T = "( -. %s -> ( z' ` (/) ) = %s )" % (k28o.PR, TRFA)
    x0i = p.st("ex", [x0], "( %s -> %s )" % (c.H, X0T))
    KTH = tinst(k30d.KVRBTR_H, {"W": TRFA, "E": OJ})
    tr = kasm.apply(p, c, "kmvrbtr", KTH, tinst(k30d.KVRBTR_C, {"W": TRFA, "E": OJ}), {"%s e. %s" % (TRFA, k28o.CYZ): tCz, X0T: x0i})
    # the context of the recursion at z'
    kc = kasm.apply(p, c, "kmvrbctx", k28o.KVRBPT_H, k28o.KVRCs, {})
    hh = kasm.apply(p, c, "kmhhg", tinst(k30l.KHHG_H, MH), "%s = H" % HH, {tinst(k30l.ZG, MH): g(XSz)})
    # PZ = SHZ
    pzq = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = w0 -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o w0 ) ) )" % (k28o.ZZ, Qq, k28o.ZZ, Qq))], "%s = %s" % (k28o.PZw, PZ))], "%s = %s" % (k28o.PZw, PZ))
    PW = tinst(k30t.TT["PW"], k30t.SUBZ)
    assert PW == PARt(Z0jZ, Qq)
    pz1 = c.st("syl", [g(ZZq), p.st("!cong", [], "( %s -> %s = %s )" % (ZZq, k28o.PZw, PW))], "%s = %s" % (k28o.PZw, PW))
    pws = c.st("simprd", [g(TGXZ)], "%s = %s" % (PW, SHZg))
    pzs = c.st("eqtrd", [c.st("eqtr3d", [pzq, pz1], "%s = %s" % (PZ, PW)), pws], "%s = %s" % (PZ, SHZg))
    # kvrbeq at the constructor's tree
    LBXg = "%s e. %s" % (LABZ, k28d_LB(SHZg))
    lb0 = c.st("simpld", [g(LABZZ)], LBXg)
    lbz, LBZ = rw(p, c, lb0, LBXg, c.st("eqcomd", [pzs], "%s = %s" % (SHZg, PZ)), SHZg, PZ)
    assert LBZ == tinst("X e. %s" % k28n.LBX0, LM)
    aM = g("A e. %s" % k30t.MBXZ)
    COv = k30t.MBXZ[2:k30t.MBXZ.index(" ^m ")]
    aF = c.st("syl", [aM, p.st("elmapi", [], "( A e. %s -> A : %s --> %s )" % (k30t.MBXZ, BX, COv))], "A : %s --> %s" % (BX, COv))
    TREESg = tinst(k28n.TREES, {"S": SG, "Z": SHZg})
    shD = c.st("simpld", [k30o.xtshr_b(p, c, Cs("J"), f["cK"], Pp, sP, k30t_kpcP(p, c, f), R0, f["r0"], SHZg, g(k30t.SHX), SG, sgd, "U", sU, bv="b")], "%s e. %s" % (SHZg, D2))
    kco = c.st("syl2anc", [c.st("3jca", [sgd, sT, sD], "( %s e. %s /\\ T e. %s /\\ D e. _V )" % (SG, D1, D3)), shD,
                           p.st("kmcoss", [], "( ( ( %s e. %s /\\ T e. %s /\\ D e. _V ) /\\ %s e. %s ) -> %s C_ %s )" % (SG, D1, D3, SHZg, D2, COv, TREESg))], "%s C_ %s" % (COv, TREESg))
    fv = pick(TOKL)[0]

    def pfp(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        ac = c2.st("ffvelcdmd", [L(aF, "A : %s --> %s" % (BX, COv)), c2.get("%s e. %s" % (fv, BX))], "( A ` %s ) e. %s" % (fv, COv))
        return c2.st("sseldd", [L(kco, "%s C_ %s" % (COv, TREESg)), ac], "( A ` %s ) e. %s" % (fv, TREESg))
    allT = ral_intro(p, c, "y", fv, BX, lambda y: "( A ` %s ) e. %s" % (y, TREESg), pfp)
    BRf = BX[2:BX.index(' " { ')]
    bxV = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % BRf), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BRf, BX))], "%s e. _V" % BX)
    PIg = "PiL y e. %s %s" % (BX, TREESg)
    fpg = c.st("sylancr", [bxV, allT, p.st("lamlpi", [], "( ( %s e. _V /\\ A. y e. %s ( A ` y ) e. %s ) -> %s e. %s )" % (BX, BX, TREESg, FGy0, PIg))], "%s e. %s" % (FGy0, PIg))
    pie, PIz = eq_sub(p, c, c.st("eqcomd", [pzs], "%s = %s" % (SHZg, PZ)), SHZg, PZ, PIg)
    FPIz = tinst(k28n.FPI, LM)
    assert "%s e. %s" % (FGy0, PIz) == FPIz
    fpz = c.st("eleqtrd", [fpg, pie], FPIz)
    KEH = tinst(k30h.KVRBEQ_H, LM)
    eq = kasm.apply(p, c, "kmvrbeq", KEH, tinst(k30h.KVRBEQ_C, LM), {k28o.KVRCs: kc, LBZ: lbz, FPIz: fpz})
    XF = "( %s LWm %s )" % (LABZ, FGy0)
    assert XF == TRFA
    RECZ = k28o.RECz(TRFA)
    assert tinst(k30h.RECW("( X LWm F )"), LM) == RECZ
    VXL = tinst(k30h.VALX, LM)
    e1 = c.st("eqtrd", [c.st("eqtrd", [ap, tr], "%s = %s" % (WG(LBr), RECZ)), eq], "%s = %s" % (WG(LBr), VXL))
    # to the f-forms
    X2 = LABZ[len("<. J , "):-3]
    o1 = c.st("syl2anc", [c.st("elexd", [jM], "J e. _V"), c.st("a1i", [p.st("ovex", [], "%s e. _V" % X2)], "%s e. _V" % X2),
                          p.st("op1stg", [], "( ( J e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = J )" % (X2, LABZ))], "( 1st ` %s ) = J" % LABZ)
    r1, R1 = rw(p, c, e1, "%s = %s" % (WG(LBr), VXL), o1, "( 1st ` %s )" % LABZ, "J")
    fy = p.st("lamlcbvfv", [], "%s = LamL d e. %s ( A ` d )" % (FGy0, BX))
    fb = p.st("ax-mp", [k30q.bx_eq(p), p.st("!cong", [], "( %s = %s -> LamL d e. %s ( A ` d ) = %s )" % (k30q.BXf, BX, k30q.BXf, "LamL d e. %s ( A ` d )" % BX))], "LamL d e. %s ( A ` d ) = LamL d e. %s ( A ` d )" % (k30q.BXf, BX))
    fg = c.st("a1i", [p.st("eqtr4i", [fy, fb], "%s = %s" % (FGy0, k30u.FG))], "%s = %s" % (FGy0, k30u.FG))
    r2, R2 = rw(p, c, r1, R1, fg, FGy0, k30u.FG)
    esf = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = f -> ( Z ` ( %s +o v ) ) = ( Z ` ( %s +o f ) ) )" % (fJ, fJ))], "%s = %s" % (SHZg, k30q.SHZf))], "%s = %s" % (SHZg, k30q.SHZf))
    r3, R3 = rw(p, c, r2, R2, c.st("eqtrd", [pzs, esf], "%s = %s" % (PZ, k30q.SHZf)), PZ, k30q.SHZf)
    r4, R4 = rw(p, c, r3, R3, hh, HH, "H")
    MBf, MBv = k30q.MLf[len("( f e. _om |-> "):-2], k30q.MLv[len("( v e. _om |-> "):-2]
    el = p.st("cbvmptv", [p.st("!cong", [], "( v = f -> %s = %s )" % (MBv, MBf))], "%s = %s" % (k30q.MLv, k30q.MLf))
    elf = c.st("a1i", [p.st("ax-mp", [el, p.st("!cong", [], "( %s = %s -> %s = %s )" % (k30q.MLv, k30q.MLf, LABZ, k30q.LABZf))], "%s = %s" % (LABZ, k30q.LABZf))], "%s = %s" % (LABZ, k30q.LABZf))
    r5, R5 = rw(p, c, r4, R4, elf, LABZ, k30q.LABZf)
    assert R5 == KIOVL_C, "final form"
    p.done()


def k28d_LB(z):
    import k42d as k28d
    return k28d.LB("D", SG, "T", z)


def k30t_kpcP(p, c, f):
    k30t.xcp_eq(p, c, f)
    return f["kpcP"]


# ------------------------------------------------------------------ kiogp : the children's values in the right side's forms
KIOGP_C = "( %s /\\ %s )" % (k30u.GPIf, k30u.GRECf)


def zctx(p, c, f):
    """kvrbctx at z' , HH = H , PZ = SHZ , FPI at the k28 names of z'"""
    g = c.get
    r = {}
    r["kc"] = kasm.apply(p, c, "kmvrbctx", k28o.KVRBPT_H, k28o.KVRCs, {})
    r["hh"] = kasm.apply(p, c, "kmhhg", tinst(k30l.KHHG_H, MH), "%s = H" % HH, {tinst(k30l.ZG, MH): g(XSz)})
    pzq = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = w0 -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o w0 ) ) )" % (k28o.ZZ, Qq, k28o.ZZ, Qq))], "%s = %s" % (k28o.PZw, PZ))], "%s = %s" % (k28o.PZw, PZ))
    PW = tinst(k30t.TT["PW"], k30t.SUBZ)
    pz1 = c.st("syl", [g(ZZq), p.st("!cong", [], "( %s -> %s = %s )" % (ZZq, k28o.PZw, PW))], "%s = %s" % (k28o.PZw, PW))
    pws = c.st("simprd", [g(TGXZ)], "%s = %s" % (PW, SHZg))
    r["pzs"] = c.st("eqtrd", [c.st("eqtr3d", [pzq, pz1], "%s = %s" % (PZ, PW)), pws], "%s = %s" % (PZ, SHZg))
    aM = g("A e. %s" % k30t.MBXZ)
    COv = k30t.MBXZ[2:k30t.MBXZ.index(" ^m ")]
    aF = c.st("syl", [aM, p.st("elmapi", [], "( A e. %s -> A : %s --> %s )" % (k30t.MBXZ, BX, COv))], "A : %s --> %s" % (BX, COv))
    TREESg = tinst(k28n.TREES, {"S": SG, "Z": SHZg})
    shD = c.st("simpld", [k30o.xtshr_b(p, c, Cs("J"), f["cK"], Pp, f["sP"], k30t_kpcP(p, c, f), R0, f["r0"], SHZg, g(k30t.SHX), SG, f["sgd"], "U", f["sU"], bv="b")], "%s e. %s" % (SHZg, D2))
    kco = c.st("syl2anc", [c.st("3jca", [f["sgd"], f["sT"], f["sD"]], "( %s e. %s /\\ T e. %s /\\ D e. _V )" % (SG, D1, D3)), shD,
                           p.st("kmcoss", [], "( ( ( %s e. %s /\\ T e. %s /\\ D e. _V ) /\\ %s e. %s ) -> %s C_ %s )" % (SG, D1, D3, SHZg, D2, COv, TREESg))], "%s C_ %s" % (COv, TREESg))
    fv = pick(set(tstr(c.t).split()))[0]

    def pfp(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        ac = c2.st("ffvelcdmd", [L(aF, "A : %s --> %s" % (BX, COv)), c2.get("%s e. %s" % (fv, BX))], "( A ` %s ) e. %s" % (fv, COv))
        return c2.st("sseldd", [L(kco, "%s C_ %s" % (COv, TREESg)), ac], "( A ` %s ) e. %s" % (fv, TREESg))
    allT = ral_intro(p, c, "y", fv, BX, lambda y: "( A ` %s ) e. %s" % (y, TREESg), pfp)
    BRf = BX[2:BX.index(' " { ')]
    r["bxV"] = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % BRf), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BRf, BX))], "%s e. _V" % BX)
    PIg = "PiL y e. %s %s" % (BX, TREESg)
    fpg = c.st("sylancr", [r["bxV"], allT, p.st("lamlpi", [], "( ( %s e. _V /\\ A. y e. %s ( A ` y ) e. %s ) -> %s e. %s )" % (BX, BX, TREESg, FGy0, PIg))], "%s e. %s" % (FGy0, PIg))
    r["spz"] = c.st("eqcomd", [r["pzs"]], "%s = %s" % (SHZg, PZ))
    pie, PIz = eq_sub(p, c, r["spz"], SHZg, PZ, PIg)
    r["FPIz"] = tinst(k28n.FPI, LM)
    r["fpz"] = c.st("eleqtrd", [fpg, pie], r["FPIz"])
    return r


def gen_kmiogp():
    p = P("kmiogp", "At a valuation ` W ` of the binders of rule ` J ` of a mutual block: the values ` G ` of the constructor's tree's children under the recursion of the recursor's value.")
    c = Ctx(p, KIOL_H)
    g = c.get
    f = rule_basics(p, c)
    r = zctx(p, c, f)
    TREESz, FSTz, MRELz = [tinst(x, LM) for x in (k28n.TREES, k28n.FST, k28n.MREL)]
    BRXz = tinst(k28d_BRX(), LM)
    RECz_ = lambda w: "( %s LWr <. %s , %s >. )" % (TREESz, FSTz, w)
    MRz = lambda w: "( %s \" { %s } )" % (MRELz, w)
    assert LGLM == "LamL x e. %s %s" % (BRXz, RECz_("( %s \" { x } )" % FGy0))
    fv = pick(TOKL)[0]
    FPIz, fpz = r["FPIz"], r["fpz"]

    def pgp(c2):
        ch = [c.H, c2.H]
        W_ = "( %s \" { %s } )" % (FGy0, fv)
        wT = c2.st("syl2anc", [up(p, fpz, FPIz, ch), c2.get("%s e. %s" % (fv, BRXz)), p.st("pilapp", [p.st("!cong", [], "( y = %s -> %s = %s )" % (fv, TREESz, TREESz))],
                                                                                                "( ( %s /\\ %s e. %s ) -> %s e. %s )" % (FPIz, fv, BRXz, W_, TREESz))], "%s e. %s" % (W_, TREESz))
        return kasm.apply(p, c2, "kmvrbrec", (k28o.KVRC_H, "%s e. %s" % (W_, TREESz)), "%s e. %s" % (RECz_(W_), MRz(W_)), {k28o.KVRCs: up(p, r["kc"], k28o.KVRCs, ch), "%s e. %s" % (W_, TREESz): wT})
    allG = ral_intro(p, c, fv, fv, BRXz, lambda i: "%s e. %s" % (RECz_("( %s \" { %s } )" % (FGy0, i)), MRz("( %s \" { %s } )" % (FGy0, i))), pgp)
    brV = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % BRXz[2:BRXz.index(' " { ')]), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BRXz[2:BRXz.index(' " { ')], BRXz))], "%s e. _V" % BRXz)
    LGd = "LamL %s e. %s %s" % (fv, BRXz, RECz_("( %s \" { %s } )" % (FGy0, fv)))
    PId = "PiL %s e. %s %s" % (fv, BRXz, MRz("( %s \" { %s } )" % (FGy0, fv)))
    gi = c.st("sylancr", [brV, allG, p.st("lamlpi", [], "( ( %s e. _V /\\ A. %s e. %s %s e. %s ) -> %s e. %s )" % (BRXz, fv, BRXz, RECz_("( %s \" { %s } )" % (FGy0, fv)), MRz("( %s \" { %s } )" % (FGy0, fv)), LGd, PId))], "%s e. %s" % (LGd, PId))
    lgc = p.st("lamlcbv", [p.st("!cong", [], "( x = %s -> %s = %s )" % (fv, RECz_("( %s \" { x } )" % FGy0), RECz_("( %s \" { %s } )" % (FGy0, fv))))], "%s = %s" % (LGLM, LGd))
    gl = c.st("eqtrd", [g(GLM), c.st("a1i", [lgc], "%s = %s" % (LGLM, LGd))], "G = %s" % LGd)
    gpd = c.st("eqeltrd", [gl, gi], "G e. %s" % PId)
    ge = c.st("syl", [gpd, p.st("pileta", [], "( G e. %s -> LamL i e. %s ( G \" { i } ) = G )" % (PId, BRXz))], "LamL i e. %s ( G \" { i } ) = G" % BRXz)
    MRb = lambda i: "( G \" { %s } ) e. %s" % (i, MRz("( %s \" { %s } )" % (FGy0, i)))

    fv2 = pick(TOKL, 2)[1]

    def pga(c2):
        ch = [c.H, c2.H]
        return c2.st("syl2anc", [up(p, gpd, "G e. %s" % PId, ch), c2.get("%s e. %s" % (fv2, BRXz)),
                                 p.st("pilapp", [p.st("!cong", [], "( %s = %s -> %s = %s )" % (fv, fv2, MRz("( %s \" { %s } )" % (FGy0, fv)), MRz("( %s \" { %s } )" % (FGy0, fv2))))],
                                      "( ( G e. %s /\\ %s e. %s ) -> ( G \" { %s } ) e. %s )" % (PId, fv2, BRXz, fv2, MRz("( %s \" { %s } )" % (FGy0, fv2))))], MRb(fv2))
    alli = ral_intro(p, c, "i", fv2, BRXz, MRb, pga)
    LGi = "LamL i e. %s ( G \" { i } )" % BRXz
    PIG = "PiL i e. %s %s" % (BRXz, MRz("( %s \" { i } )" % FGy0))
    gi2 = c.st("sylancr", [brV, alli, p.st("lamlpi", [], "( ( %s e. _V /\\ A. i e. %s %s ) -> %s e. %s )" % (BRXz, BRXz, MRb("i"), LGi, PIG))], "%s e. %s" % (LGi, PIG))
    gp = c.st("eqeltrrd", [ge, gi2], "G e. %s" % PIG)
    # to the f-forms
    fy = p.st("lamlcbvfv", [], "%s = LamL d e. %s ( A ` d )" % (FGy0, BX))
    fb = p.st("ax-mp", [k30q.bx_eq(p), p.st("!cong", [], "( %s = %s -> LamL d e. %s ( A ` d ) = %s )" % (k30q.BXf, BX, k30q.BXf, "LamL d e. %s ( A ` d )" % BX))], "LamL d e. %s ( A ` d ) = LamL d e. %s ( A ` d )" % (k30q.BXf, BX))
    fg = c.st("a1i", [p.st("eqtr4i", [fy, fb], "%s = %s" % (FGy0, k30u.FG))], "%s = %s" % (FGy0, k30u.FG))
    g1, G1 = rw(p, c, gp, "G e. %s" % PIG, fg, FGy0, k30u.FG)
    esf = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = f -> ( Z ` ( %s +o v ) ) = ( Z ` ( %s +o f ) ) )" % (fJ, fJ))], "%s = %s" % (SHZg, k30q.SHZf))], "%s = %s" % (SHZg, k30q.SHZf))
    g2, G2 = rw(p, c, g1, G1, c.st("eqtrd", [r["pzs"], esf], "%s = %s" % (PZ, k30q.SHZf)), PZ, k30q.SHZf)
    g3, G3 = rw(p, c, g2, G2, r["hh"], HH, "H")
    MBf, MBv = k30q.MLf[len("( f e. _om |-> "):-2], k30q.MLv[len("( v e. _om |-> "):-2]
    el = p.st("cbvmptv", [p.st("!cong", [], "( v = f -> %s = %s )" % (MBv, MBf))], "%s = %s" % (k30q.MLv, k30q.MLf))
    elf = c.st("a1i", [p.st("ax-mp", [el, p.st("!cong", [], "( %s = %s -> %s = %s )" % (k30q.MLv, k30q.MLf, LABZ, k30q.LABZf))], "%s = %s" % (LABZ, k30q.LABZf))], "%s = %s" % (LABZ, k30q.LABZf))
    g4, G4 = rw(p, c, g3, G3, elf, LABZ, k30q.LABZf)
    assert G4 == k30u.GPIf, "gpi form"
    # GREC
    GRb = lambda x: "( G \" { %s } ) = %s" % (x, k30o.REC1("( A ` %s )" % x))
    assert k30u.GRECf == "A. x e. %s %s" % (BX, GRb("x"))
    bxe = eq_sub(p, c, r["spz"], SHZg, PZ, BX)[0]

    def pgr(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        dB = c2.get("%s e. %s" % (fv, BX))
        dZ = c2.st("eleqtrd", [dB, L(bxe, "%s = %s" % (BX, BRXz))], "%s e. %s" % (fv, BRXz))
        a0 = c2.st("imaeq1d", [L(g(GLM), GLM)], "( G \" { %s } ) = ( %s \" { %s } )" % (fv, LGLM, fv))
        l1 = c2.st("syl", [dZ, p.st("lamlbeta", [p.st("!cong", [], "( x = %s -> %s = %s )" % (fv, RECz_("( %s \" { x } )" % FGy0), RECz_("( %s \" { %s } )" % (FGy0, fv))))],
                                     "( %s e. %s -> ( %s \" { %s } ) = %s )" % (fv, BRXz, LGLM, fv, RECz_("( %s \" { %s } )" % (FGy0, fv))))], "( %s \" { %s } ) = %s" % (LGLM, fv, RECz_("( %s \" { %s } )" % (FGy0, fv))))
        fb_ = c2.st("syl", [dB, p.st("lamlbeta", [p.st("!cong", [], "( y = %s -> ( A ` y ) = ( A ` %s ) )" % (fv, fv))], "( %s e. %s -> ( %s \" { %s } ) = ( A ` %s ) )" % (fv, BX, FGy0, fv, fv))], "( %s \" { %s } ) = ( A ` %s )" % (FGy0, fv, fv))
        l2 = c2.st("syl", [fb_, p.st("!cong", [], "( ( %s \" { %s } ) = ( A ` %s ) -> %s = %s )" % (FGy0, fv, fv, RECz_("( %s \" { %s } )" % (FGy0, fv)), RECz_("( A ` %s )" % fv)))], "%s = %s" % (RECz_("( %s \" { %s } )" % (FGy0, fv)), RECz_("( A ` %s )" % fv)))
        l3, R3 = eq_sub(p, c2, L(r["hh"], "%s = H" % HH), HH, "H", RECz_("( A ` %s )" % fv))
        l4, R4 = eq_sub(p, c2, L(r["pzs"], "%s = %s" % (PZ, SHZg)), PZ, SHZg, R3)
        assert R4 == k30o.REC1("( A ` %s )" % fv)
        e = c2.st("eqtrd", [a0, c2.st("eqtrd", [c2.st("eqtrd", [l1, l2], "( %s \" { %s } ) = %s" % (LGLM, fv, RECz_("( A ` %s )" % fv))), c2.st("eqtrd", [l3, l4], "%s = %s" % (RECz_("( A ` %s )" % fv), R4))],
                                                 "( %s \" { %s } ) = %s" % (LGLM, fv, R4))], GRb(fv))
        return e
    gr = ral_intro(p, c, "x", fv, BX, GRb, pgr)
    c.st("jca", [g4, gr], KIOGP_C)
    p.done()


def k28d_BRX():
    import k42d as k28d
    return k28d.BRX


# ------------------------------------------------------------------ kiovt : the typing
KIOVT_C = "%s e. %s" % (WG(LBr), WG(YBr))


def gen_kmiovt():
    p = P("kmiovt", "At a valuation ` W ` of the binders of rule ` J ` of a mutual block: the value of the left side's body lies in the value of the rule type's body.")
    c = Ctx(p, KIOZ_H)
    g = c.get
    f = rule_basics(p, c)
    sS, sU, sT, sD, jM, sP, sM, sQ, sgd = f["sS"], f["sU"], f["sT"], f["sD"], f["jM"], f["sP"], f["sM"], f["sQ"], f["sgd"]
    sW = g("W e. %s" % D2)
    lb = left_basics(p, c, f)
    zsh = zsh_of(p, c, f)
    zix = kasm.apply(p, c, "kmiozix", KIOZ_H, ZIX, {})
    MAP = {"W": "W", "K": fJ, "C": CODt, "M": MAJt, "Z": "z'", "E": OJ, "R": RO}
    KAH = tinst(k30e.KVRBAP_H, MAP)
    fa = {"%s e. KEx" % CODt: lb["blK"], SPA(CODt, Qq): lb["spaC"], "%s e. KEx" % MAJt: lb["majK"], "%s e. _om" % fJ: f["fO"], tinst(k30e.ZSH, MAP): zsh, tinst(k30e.ZIX, MAP): zix}
    ap = kasm.apply(p, c, "kmvrbap", KAH, tinst(k30e.KVRBAP_C, MAP), fa)
    FRZ = "( %s ` z' )" % k28o.FRBx
    pt = kasm.apply(p, c, "kmvrbpt", k28o.KVRBPT_H, k28o.KVRBPT_C, {})
    BV = KIl(BD(RTG2, NR), "z'", "s", "U")
    d4 = kasm.apply(p, c, "kmvgd4", k28o.VRDb_H, k28o.D4Cb, {})
    IM0 = k28o.IMG(k28o.X0)
    bv = c.st("simprd", [d4], "%s = %s" % (BV, IM0))
    t1 = c.st("eleqtrd", [pt, bv], "%s e. %s" % (FRZ, IM0))
    # the motive
    hh = kasm.apply(p, c, "kmhhg", tinst(k30l.KHHG_H, MH), "%s = H" % HH, {tinst(k30l.ZG, MH): g(XSz)})
    MI = "( %s +o %s )" % (Mm, KSB)
    assert k28o.MO == "( %s ` %s )" % (HH, MI)
    WM = "( W ` %s )" % FMm
    A0 = Arith(p, c, {fJ: f["fO"], Mm: sM, KSB: g("%s e. _om" % KSB)})
    m1 = c.st("fveq1d", [hh], "%s = ( H ` %s )" % (k28o.MO, MI))
    m2 = rsp_at(p, c, "v", MI, "_om", lambda v: "( W ` ( %s +o %s ) ) = ( H ` %s )" % (fJ, v, v), g(k30o.WSH), A0.mem(MI))
    m3 = c.st("fveq2d", [A0.eq("( %s +o %s )" % (fJ, MI), FMm)], "( W ` ( %s +o %s ) ) = %s" % (fJ, MI, WM))
    mo = c.st("eqtr4d", [m1, c.st("eqtr3d", [m3, m2], "%s = ( H ` %s )" % (WM, MI))], "%s = %s" % (k28o.MO, WM))
    t2, T2 = rw(p, c, t1, "%s e. %s" % (FRZ, IM0), mo, k28o.MO, WM)
    # the indices
    SRU = "( s e. %s /\\ W e. %s /\\ U e. %s )" % (D1, D2, D3)
    sru = c.st("3jca", [sS, sW, sU], SRU)
    IVt = "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (CODt, WG("( %s KAg w )" % CODt))
    ivD = c.st("syl2anc", [sru, c.st("a1i", [p.st("fvex", [], "%s e. _V" % CODt)], "%s e. _V" % CODt), p.st("kargsd2", [], "( ( %s /\\ %s e. _V ) -> %s e. %s )" % (SRU, CODt, IVt, D2))], "%s e. %s" % (IVt, D2))
    spxC = c.st("simprd", [c.st("syl3anc", [lb["blK"], sQ, lb["spaC"], p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (CODt, Qq, SPA(CODt, Qq), CODt, Qq, Qq, CODt))],
                                     "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (CODt, Qq, Qq, CODt))], "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, CODt))
    X1 = k28o.X1
    IFq = lambda x: "( %s ` if ( %s e. %s , %s , ( %s +o %s ) ) )" % (X1, x, Qq, x, MNF, x)
    fv = pick(TOKZ)[0]

    def piv(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        cQ = c2.get("%s e. %s" % (fv, Qq))
        co = c2.st("syl2anc", [cQ, L(sQ, "%s e. _om" % Qq), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (fv, Qq, Qq, fv))], "%s e. _om" % fv)
        AGc = "( %s KAg %s )" % (CODt, fv)
        i1 = fvmpt_at(p, c2, "w", IVt, lambda w: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (CODt, w, WG("( %s KAg %s )" % (CODt, w))), fv, co,
                      p.st("ifex", [p.st("fvex", [], "%s e. _V" % WG(AGc)), p.st("0ex", [], "(/) e. _V")], "if ( %s e. KEx , %s , (/) ) e. _V" % (AGc, WG(AGc))))
        agK = rsp_at(p, c2, "o", fv, Qq, lambda o: "( %s KAg %s ) e. KEx" % (CODt, o), L(spxC, "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, CODt)), cQ)
        i2 = c2.st("iftrued", [agK], "if ( %s e. KEx , %s , (/) ) = %s" % (AGc, WG(AGc), WG(AGc)))
        zx = rsp_at(p, c2, "o", fv, Qq, ZIXb, L(zix, ZIX), cQ)
        q1 = fvmpt_at(p, c2, "q'", k28o.ZZ, IFq, fv, co, p.st("fvex", [], "%s e. _V" % IFq(fv)))
        q2 = c2.st("fveq2d", [c2.st("iftrued", [cQ], "if ( %s e. %s , %s , ( %s +o %s ) ) = %s" % (fv, Qq, fv, MNF, fv, fv))], "%s = ( %s ` %s )" % (IFq(fv), X1, fv))
        q3 = fvmpt_at(p, c2, "u'", X1, lambda x: "( z' ` ( 1o +o %s ) )" % x, fv, co, p.st("fvex", [], "( z' ` ( 1o +o %s ) ) e. _V" % fv))
        A = Arith(p, c2, {fv: co})
        q4 = c2.st("fveq2d", [A.eq("( 1o +o %s )" % fv, "suc %s" % fv)], "( z' ` ( 1o +o %s ) ) = ( z' ` suc %s )" % (fv, fv))
        zz = c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [q1, q2], "( %s ` %s ) = ( %s ` %s )" % (k28o.ZZ, fv, X1, fv)), q3], "( %s ` %s ) = ( z' ` ( 1o +o %s ) )" % (k28o.ZZ, fv, fv)), q4],
                       "( %s ` %s ) = ( z' ` suc %s )" % (k28o.ZZ, fv, fv))
        iv = c2.st("eqtrd", [i1, i2], "( %s ` %s ) = %s" % (IVt, fv, WG(AGc)))
        return c2.st("eqtr4d", [iv, c2.st("eqtrd", [zz, zx], "( %s ` %s ) = %s" % (k28o.ZZ, fv, WG(AGc)))], "( %s ` %s ) = ( %s ` %s )" % (IVt, fv, k28o.ZZ, fv))
    pivt = ral_intro(p, c, "o", fv, Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (IVt, o, k28o.ZZ, o), piv)
    tgx = g(TGXZ)
    z0X = c.st("simpld", [tgx], "%s e. %s" % (Z0jZ, XTl(As, NN, R0, SG, "T")))
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    z0D = c.st("simpld", [k16d.xtshr_g(p, c, As, f["sA"], NN, nn, f["kpA"], R0, f["r0"], Z0jZ, z0X, SG, sgd, "T", sT)], "%s e. %s" % (Z0jZ, D2))
    zzD = c.st("eqeltrd", [g(ZZq), z0D], "%s e. %s" % (k28o.ZZ, D2))
    wmV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % WM)], "%s e. _V" % WM)
    kx = k16d.kawext_inst(p, c, Qq, sQ, k28o.ZZ, zzD, WM, wmV, IVt, ivD, pivt)
    AWZ, AWI = k13c_AW(WM, Qq, k28o.ZZ), k13c_AW(WM, Qq, IVt)
    t3, T3 = rw(p, c, t2, T2, c.st("eqcomd", [kx], "%s = %s" % (AWZ, AWI)), AWZ, AWI)
    t4, T4 = rw(p, c, t3, T3, g(Z00), k28o.X0, MV)
    # the type's body
    FM = FMm
    A = Arith(p, c, {fJ: f["fO"], Mm: sM, KSB: g("%s e. _om" % KSB)})
    MOt = MOm
    moK = c.st("syl", [A.mem(FM), p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (FM, MOt))], "%s e. KEx" % MOt)
    KR = "( %s e. KEx /\\ %s = %s )" % (k16a_RS(CODt, Qq, MOt), WG(k16a_RS(CODt, Qq, MOt)), k13c_AW(WG(MOt), Qq, IVt))
    kr = c.st("syl2anc", [c.st("jca", [sru, moK], "( %s /\\ %s e. KEx )" % (SRU, MOt)), c.st("3jca", [lb["blK"], sQ, lb["spaC"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CODt, Qq, SPA(CODt, Qq))),
                          p.st("kirs", [], "( ( ( %s /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (SRU, MOt, CODt, Qq, SPA(CODt, Qq), KR))], KR)
    rsv = c.st("simprd", [kr], "%s = %s" % (WG(k16a_RS(CODt, Qq, MOt)), k13c_AW(WG(MOt), Qq, IVt)))
    kbm = c.st("syl", [sru, p.st("kibt", [p.st("ovex", [], "%s e. _V" % FM)], "( %s -> %s = %s )" % (SRU, WG(MOt), WM))], "%s = %s" % (WG(MOt), WM))
    ym1 = c.st("eqtrd", [rsv, c.st("fveq2d", [c.st("opeq1d", [kbm], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (WG(MOt), Qq, IVt, WM, Qq, IVt))], "%s = %s" % (k13c_AW(WG(MOt), Qq, IVt), AWI))],
               "%s = %s" % (WG(k16a_RS(CODt, Qq, MOt)), AWI))
    RSM = k16a_RS(CODt, Qq, MOt)
    assert YBr == "<. 3o , <. %s , %s >. >." % (RSM, MAJt)
    from k16a import exl
    la = c.st("syl", [sru, p.st("kiat", [exl(p, RSM), exl(p, MAJt)], "( %s -> %s = ( %s \" { %s } ) )" % (SRU, WG(YBr), WG(RSM), WG(MAJt)))], "%s = ( %s \" { %s } )" % (WG(YBr), WG(RSM), MV))
    yb = c.st("eqtrd", [la, c.st("imaeq1d", [ym1], "( %s \" { %s } ) = ( %s \" { %s } )" % (WG(RSM), MV, AWI, MV))], "%s = ( %s \" { %s } )" % (WG(YBr), AWI, MV))
    assert T4 == "%s e. ( %s \" { %s } )" % (FRZ, AWI, MV), T4[-300:]
    c.st("eleqtrrd", [c.st("eqeltrd", [ap, t4], "%s e. ( %s \" { %s } )" % (WG(LBr), AWI, MV)), yb], KIOVT_C)
    p.done()


def k13c_AW(a, n, b):
    from k13c import AW
    return AW(a, n, b)


def k16a_RS(e, n, h):
    from k16a import RS
    return RS(e, n, h)


fvmpt_at = k16d.fvmpt_at




if __name__ == "__main__":
    gen_kmiozix()
    gen_kmiovl()
    gen_kmiogp()
    gen_kmiovt()
    open("k44t.msrc", "w").write("\n".join(kh.L) + "\n")
