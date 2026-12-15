#!/usr/bin/env python3
"""Step 4b (k33, the environment step), first part: the context of the
model of an environment extended by a declaration with recursive fields,
assembled from the hypotheses of the four typing lemmas ( ` kvibtyp ` ,
` kvcbtyp ` , ` kvrbtyp ` , ` kiotrf ` ): the level-independent ones as
they are, the per-constructor ones under ` A. j e. M ` , the ones that
depend on the level valuation under ` A. l' e. D1 ` .  Writes k33a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3
from k16b import Mm
import k24d
import k28m
import k28o
import k28p
import k30o
import k31a

grp = k30o.grp
LV = "l'"
CVJ = "j"


def _norm(l):
    return tsub(l, {"s": "S"})


def _collect():
    out = []
    for t in (k24d.KVIB_H, k28p.KVCB_H, k28o.KVRBTYP_H, tuple(k31a.KIOTRF_L), (k28m.UK,)):
        for l in leaves(t):
            n = _norm(l)
            if n not in out:
                out.append(n)
    return out


ALL = _collect()
DROP = {"S e. %s" % D1, "J e. %s" % Mm, "T e. %s" % D3}
HAS = lambda l, v: v in l.split()
L0 = [l for l in ALL if l not in DROP and not HAS(l, "S") and not HAS(l, "J")]
LJ = [l for l in ALL if l not in DROP and not HAS(l, "S") and HAS(l, "J")]
LS = [l for l in ALL if l not in DROP and HAS(l, "S") and not HAS(l, "J")]
LSJ = [l for l in ALL if l not in DROP and HAS(l, "S") and HAS(l, "J")]
for l in LJ + LSJ:
    assert CVJ not in l.split(), l[:100]
for l in LS + LSJ:
    assert LV not in l.split(), l[:100]
CJ = lambda ls, j: tstr(grp([tsub(l, {"J": j}) for l in ls]))
CSJ = lambda z: tstr(grp([tsub(l, {"S": z}) for l in LS] + ["A. %s e. %s %s" % (CVJ, Mm, tsub(CJ(LSJ, CVJ), {"S": z}))]))
PERJ = "A. %s e. %s %s" % (CVJ, Mm, CJ(LJ, CVJ))
SEMSR = "A. %s e. %s %s" % (LV, D1, CSJ(LV))
KINDR_L = ["T KMod E", "E e. KScp"] + L0 + [PERJ, SEMSR]
KINDR_H = grp(KINDR_L)



def split_tree(p, c, lab, t, out=None):
    """from ( c.H -> tstr(t) ) collect ( c.H -> leaf ) for every leaf of the tuple tree t"""
    out = {} if out is None else out
    if isinstance(t, str):
        out[t] = lab
        return out
    n = len(t)
    rules = ("simpld", "simprd") if n == 2 else ("simp1d", "simp2d", "simp3d")
    assert n in (2, 3)
    for i in range(n):
        split_tree(p, c, c.st(rules[i], [lab], tstr(t[i])), t[i], out)
    return out


from k13b import KPS, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM
from k16b import As, Is, Pp, Qq, Mm as Mm_, NN
from k16c import KIl
from k19a import NM, NMv, PM, knmtel_at, NTELR
from kind import CL
import k20c
import k16d
NMA = k16d.NMA
AGRt = "A. o e. Y ( T ` o ) = ( U ` o )"
KINDIR = "A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s" % (D1, D2, Is, KIl(As, "f", "s", "U"))


def nm_as_y(p, c):
    """( H -> NM(As, Y) ) from NMA and the sort at the end (k20c's nm_as at Y)"""
    from k15c import uu
    g = c.get
    sA, sP, sQ, yP = g("%s e. KEx" % As), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("Y e. ~P _om")
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    tel = knmtel_at(p, c, As, sA, NN, nn, g(KPS(As, NN)), "Y", yP)
    na = c.st("sylib", [g(NMA), p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( %s <-> %s ) )" % (NM(DM(As, "k"), "Y"), NM(DM(As, "o"), "Y")))],
                                              "( %s <-> A. o e. %s %s )" % (NMA, NN, NM(DM(As, "o"), "Y")))], "A. o e. %s %s" % (NN, NM(DM(As, "o"), "Y")))
    SH0 = k20c.SHI[0]
    sh = g(SH0)
    SRT = SH0.split(" = ", 1)[1]
    ns = c.st("syl", [yP, p.st("knmsv", [p.st("fvex", [], "%s e. _V" % uu)], "( Y e. %s -> %s = 1o )" % (PM, NMv(SRT, "Y")))], NM(SRT, "Y"))
    nb = c.st("mpbird", [ns, c.st("eqeq1d", [c.st("fveq1d", [c.st("fveq2d", [sh], "( KNm ` %s ) = ( KNm ` %s )" % (BD(As, NN), SRT))], "%s = %s" % (NMv(BD(As, NN), "Y"), NMv(SRT, "Y")))],
                                                 "( %s <-> %s )" % (NM(BD(As, NN), "Y"), NM(SRT, "Y")))], NM(BD(As, NN), "Y"))
    return c.st("mpbird", [c.st("jca", [na, nb], NTELR(As, "Y", NN)), tel], NM(As, "Y"))


def lev_facts(p, c, c2, z, zl):
    """in c2 (containing z e. D1): the level-dependent leaves at z, from SEMSR"""
    sem = rsp_at(p, c2, LV, z, D1, CSJ, up(p, c.get(SEMSR), SEMSR, [c.H, c2.H]), zl)
    t = grp([tsub(l, {"S": z}) for l in LS] + ["A. %s e. %s %s" % (CVJ, Mm, tsub(CJ(LSJ, CVJ), {"S": z}))])
    return split_tree(p, c2, sem, t)


def fin_sf2(p, c3, c4, v2, BZ, target, ZS, GS):
    """k20c's fin_sf with the level and tail variables ZS , GS"""
    r = p.st("ralrimivva", [v2], "( %s -> A. %s e. %s A. %s e. %s %s )" % (c3.H, ZS, D1, GS, D2, BZ(ZS, GS)))
    cv = p.st("cbvral2vw", [p.st("!cong", [], "( %s = s -> ( %s <-> %s ) )" % (ZS, BZ(ZS, GS), BZ("s", GS))), p.st("!cong", [], "( %s = f -> ( %s <-> %s ) )" % (GS, BZ("s", GS), BZ("s", "f")))],
              "( A. %s e. %s A. %s e. %s %s <-> %s )" % (ZS, D1, GS, D2, BZ(ZS, GS), target))
    return c3.st("sylib", [r, cv], target)


def gen_kindir():
    p = P("kindir", "The entry of the type former of a declaration with recursive fields holds at an assignment that gives it the value of ` KVib ` .")
    c = Ctx(p, KINDR_H)
    g = c.get
    tD = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    nA = nm_as_y(p, c)
    from k30y import pick
    ZS, GS = pick(set(tstr(c.t).split()) | set(KINDIR.split()), 2)
    c2 = Ctx(p, (c.t, ("%s e. %s" % (ZS, D1), "%s e. %s" % (GS, D2))))
    L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
    zl, gl = c2.get("%s e. %s" % (ZS, D1)), c2.get("%s e. %s" % (GS, D2))
    fx = lev_facts(p, c, c2, ZS, zl)
    fx["T e. %s" % D3] = L(tD, "T e. %s" % D3)
    fx["%s e. %s" % (ZS, D1)] = zl
    H_vi = tinst(k24d.KVIB_H, {"S": ZS})
    VIBz = "( ( KVib ` <. D , T >. ) ` %s )" % ZS
    CVI = "%s e. %s" % (VIBz, KIl(As, R0, ZS, "T"))
    vi = kasm.apply(p, c2, "kvibtyp", H_vi, CVI, fx)
    UIV = "( U ` %s ) = ( KVib ` <. D , T >. )" % Is
    ui = c2.st("fveq1d", [c2.get(UIV)], "( ( U ` %s ) ` %s ) = %s" % (Is, ZS, VIBz))
    v1 = c2.st("eqeltrd", [ui, vi], "( ( U ` %s ) ` %s ) e. %s" % (Is, ZS, KIl(As, R0, ZS, "T")))
    r0 = c2.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    sA, yP, uD = c2.get("%s e. KEx" % As), c2.get("Y e. ~P _om"), c2.get("U e. %s" % D3)
    KM = "( ( ( %s e. KEx /\\ Y e. %s /\\ %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) ) -> %s = %s )" % (
        As, PM, NM(As, "Y"), ZS, D1, R0, D2, D3, D3, AGRt, KIl(As, R0, ZS, "T"), KIl(As, R0, ZS, "U"))
    km = c2.st("syl3anc", [c2.st("3jca", [sA, yP, L(nA, NM(As, "Y"))], "( %s e. KEx /\\ Y e. %s /\\ %s )" % (As, PM, NM(As, "Y"))), c2.st("jca", [zl, r0], "( %s e. %s /\\ %s e. %s )" % (ZS, D1, R0, D2)),
                           c2.st("jca", [c2.st("jca", [L(tD, "T e. %s" % D3), uD], "( T e. %s /\\ U e. %s )" % (D3, D3)), c2.get(AGRt)], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGRt)), p.st("kinmo", [], KM)],
              "%s = %s" % (KIl(As, R0, ZS, "T"), KIl(As, R0, ZS, "U")))
    v2 = c2.st("eleqtrd", [v1, km], "( ( U ` %s ) ` %s ) e. %s" % (Is, ZS, KIl(As, R0, ZS, "U")))
    v3 = k20c.to_tail(p, c2, As, sA, c2.get(CL(As, "(/)")), ZS, zl, GS, gl, uD, v2, "( ( U ` %s ) ` %s )" % (Is, ZS))
    BZ = lambda z, g_: "( ( U ` %s ) ` %s ) e. %s" % (Is, z, KIl(As, g_, z, "U"))
    fin_sf2(p, c, c2, v3, BZ, KINDIR, ZS, GS)
    p.done()



from k16b import Cs, Ks
KINDCR = lambda j: "A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s" % (D1, D2, Ks(j), KIl(Cs(j), "f", "s", "U"))
KINDCRA = "A. j e. %s %s" % (Mm, KINDCR("j"))


def con_facts(p, c, c3, m):
    """in c3 (containing m e. M): the per-constructor level-independent leaves at m"""
    jl = c3.get("%s e. %s" % (m, Mm))
    al = rsp_at(p, c3, CVJ, m, Mm, lambda j: CJ(LJ, j), up(p, c.get(PERJ), PERJ, [c.H, c3.H]), jl)
    out = split_tree(p, c3, al, grp([tsub(l, {"J": m}) for l in LJ]))
    out["%s e. %s" % (m, Mm)] = jl
    return out


def lev_con_facts(p, c, c3, c4, f3, m, z, zl):
    """in c4 = c3 + z e. D1: the level leaves at z and the level-and-constructor leaves at z , m"""
    L4 = lambda lab, st: up(p, lab, st, [c3.H, c4.H])
    f = {k: L4(v, k) for k, v in f3.items()}
    sem = rsp_at(p, c4, LV, z, D1, CSJ, up(p, c.get(SEMSR), SEMSR, [c.H, c3.H, c4.H]), zl)
    t = grp([tsub(l, {"S": z}) for l in LS] + ["A. %s e. %s %s" % (CVJ, Mm, tsub(CJ(LSJ, CVJ), {"S": z}))])
    f.update(split_tree(p, c4, sem, t))
    aj = f["A. %s e. %s %s" % (CVJ, Mm, tsub(CJ(LSJ, CVJ), {"S": z}))]
    al = rsp_at(p, c4, CVJ, m, Mm, lambda j: tsub(CJ(LSJ, j), {"S": z}), aj, f["%s e. %s" % (m, Mm)])
    f.update(split_tree(p, c4, al, grp([tsub(l, {"J": m, "S": z}) for l in LSJ])))
    f["%s e. %s" % (z, D1)] = zl
    return f


def gen_kindcr():
    from k30y import pick
    from k24a import VCB
    p = P("kindcr", "The entries of the constructors of a declaration with recursive fields hold at an assignment that gives them the values of ` KVcb ` .")
    c = Ctx(p, KINDR_H)
    g = c.get
    tD = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    MV, ZS, GS = pick(set(tstr(c.t).split()) | set(KINDCRA.split()) | {"s", "f"}, 3)

    def prove(c3):
        f3 = con_facts(p, c, c3, MV)
        f3["T e. %s" % D3] = up(p, tD, "T e. %s" % D3, [c.H, c3.H])
        c4 = Ctx(p, (c3.t, ("%s e. %s" % (ZS, D1), "%s e. %s" % (GS, D2))))
        zl, gl = c4.get("%s e. %s" % (ZS, D1)), c4.get("%s e. %s" % (GS, D2))
        f = lev_con_facts(p, c, c3, c4, f3, MV, ZS, zl)
        CVC = "( %s ` %s ) e. %s" % (VCB("D", MV, "T", "U"), ZS, KIl(Cs(MV), R0, ZS, "U"))
        vc = kasm.apply(p, c4, "kvcbtyp", tinst(k28p.KVCB_H, {"S": ZS, "J": MV}), CVC, f)
        UKm = tsub(k28m.UK, {"J": MV})
        ue = c4.st("fveq1d", [f[UKm]], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (Ks(MV), ZS, VCB("D", MV, "T", "U"), ZS))
        v1 = c4.st("eqeltrd", [ue, vc], "( ( U ` %s ) ` %s ) e. %s" % (Ks(MV), ZS, KIl(Cs(MV), R0, ZS, "U")))
        CLC = "A. j' e. %s %s" % (Mm, CL(Cs("j'"), "(/)"))
        clm = rsp_at(p, c4, "j'", MV, Mm, lambda j: CL(Cs(j), "(/)"), up(p, g(CLC), CLC, [c.H, c3.H, c4.H]), f["%s e. %s" % (MV, Mm)])
        v2 = k20c.to_tail(p, c4, Cs(MV), f["%s e. KEx" % Cs(MV)], clm, ZS, zl, GS, gl, c4.get("U e. %s" % D3), v1, "( ( U ` %s ) ` %s )" % (Ks(MV), ZS))
        BZ = lambda z, g_: "( ( U ` %s ) ` %s ) e. %s" % (Ks(MV), z, KIl(Cs(MV), g_, z, "U"))
        return fin_sf2(p, c3, c4, v2, BZ, KINDCR(MV), ZS, GS)
    ral_intro(p, c, "j", MV, Mm, KINDCR, prove)
    p.done()



KRTR = "( KRtr ` D )"
KINDRR = "A. s e. %s A. f e. %s ( ( U ` R ) ` s ) e. %s" % (D1, D2, KIl(KRTR, "f", "s", "U"))


def rtr_facts(p, c, z, zl, tl):
    """( c.H -> KRtr D e. KEx ) and ( c.H -> CL ( KRtr D ) ) through kclrtr , krtgsh , krtrg at the level valuation z (for HD_t's S)"""
    import k30y
    import k27f
    cr = kasm.apply(p, c, "kclrtr", tinst(k30y.KCLRTR_H, {"S": z}), k30y.KCLRTR_C, {"%s e. %s" % (z, D1): zl, "T e. %s" % D3: tl})
    gg = c.st("simpld", [cr], k30y.TBg(k27f.GG))
    cl = c.st("simprd", [cr], CL(k30y.RTG2, "(/)"))
    kr2 = kasm.apply(p, c, "krtgsh", tinst(k27f.HDG_t, {"G": k30y.MNRF, "S": z}), k30y.TBg(k27f.KRTGSH_C), {k30y.TBg(k27f.GG): gg, "%s e. %s" % (z, D1): zl, "T e. %s" % D3: tl})
    r1 = c.st("simp1d", [kr2], "( %s e. KEx /\\ %s )" % (k30y.RTG2, KPS(k30y.RTG2, k27f.NR)))
    rK = c.st("simpld", [r1], "%s e. KEx" % k30y.RTG2)
    kr = c.st("syl", [c.get("D e. _V"), p.st("krtrg", [], "( D e. _V -> %s = %s )" % (KRTR, k30y.RTG2))], "%s = %s" % (KRTR, k30y.RTG2))
    krc = c.st("eqcomd", [kr], "%s = %s" % (k30y.RTG2, KRTR))
    from k13b import rw
    a, _ = rw(p, c, rK, "%s e. KEx" % k30y.RTG2, krc, k30y.RTG2, KRTR)
    b, _ = rw(p, c, cl, CL(k30y.RTG2, "(/)"), krc, k30y.RTG2, KRTR)
    return a, b


def gen_kindrr():
    from k30y import pick
    from k28a import VRB
    p = P("kindrr", "The entry of the recursor with induction hypotheses holds at an assignment that gives it the value of ` KVrb ` .")
    c = Ctx(p, KINDR_H)
    g = c.get
    tD = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    ZS, GS = pick(set(tstr(c.t).split()) | set(KINDRR.split()), 2)
    c4 = Ctx(p, (c.t, ("%s e. %s" % (ZS, D1), "%s e. %s" % (GS, D2))))
    zl, gl = c4.get("%s e. %s" % (ZS, D1)), c4.get("%s e. %s" % (GS, D2))
    f = lev_facts(p, c, c4, ZS, zl)
    f["T e. %s" % D3] = up(p, tD, "T e. %s" % D3, [c.H, c4.H])
    f["%s e. %s" % (ZS, D1)] = zl
    VR = "( %s ` %s )" % (VRB("D", "T", "U"), ZS)
    CVR = "%s e. %s" % (VR, KIl(KRTR, R0, ZS, "U"))
    vr = kasm.apply(p, c4, "kvrbtyp", tinst(k28o.KVRBTYP_H, {"s": ZS}), CVR, f)
    URb = "( U ` R ) = %s" % VRB("D", "T", "U")
    ue = c4.st("fveq1d", [c4.get(URb)], "( ( U ` R ) ` %s ) = %s" % (ZS, VR))
    v1 = c4.st("eqeltrd", [ue, vr], "( ( U ` R ) ` %s ) e. %s" % (ZS, KIl(KRTR, R0, ZS, "U")))
    rK, rC = rtr_facts(p, c4, ZS, zl, f["T e. %s" % D3])
    v2 = k20c.to_tail(p, c4, KRTR, rK, rC, ZS, zl, GS, gl, c4.get("U e. %s" % D3), v1, "( ( U ` R ) ` %s )" % ZS)
    BZ = lambda z, g_: "( ( U ` R ) ` %s ) e. %s" % (z, KIl(KRTR, g_, z, "U"))
    fin_sf2(p, c, c4, v2, BZ, KINDRR, ZS, GS)
    p.done()



RLj = lambda j: "( ( R KRlr D ) ` %s )" % j
RHj = lambda j: "( ( R KRhr D ) ` %s )" % j
RYj = lambda j: "( D KRyr %s )" % j
IOFj = lambda j, s_, f_: "( %s = %s /\\ %s e. %s )" % (KIl(RLj(j), f_, s_, "U"), KIl(RHj(j), f_, s_, "U"), KIl(RLj(j), f_, s_, "U"), KIl(RYj(j), f_, s_, "U"))
KINDLR = lambda j: "A. s e. %s A. f e. %s %s" % (D1, D2, IOFj(j, "s", "f"))
KINDLRA = "A. j e. %s %s" % (Mm, KINDLR("j"))


def gen_kindlr():
    from k30y import pick
    p = P("kindlr", "The iota rules of a declaration with recursive fields hold at an assignment that gives the type former, the constructors and the recursor with induction hypotheses their values.")
    c = Ctx(p, KINDR_H)
    g = c.get
    tD = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    MV, ZS = pick(set(tstr(c.t).split()) | set(KINDLRA.split()) | set(k31a.KIOTRF_C.split()) | {"s", "f"}, 2)

    def prove(c3):
        f3 = con_facts(p, c, c3, MV)
        f3["T e. %s" % D3] = up(p, tD, "T e. %s" % D3, [c.H, c3.H])
        c4 = Ctx(p, (c3.t, "%s e. %s" % (ZS, D1)))
        zl = c4.get("%s e. %s" % (ZS, D1))
        f = lev_con_facts(p, c, c3, c4, f3, MV, ZS, zl)
        mI = {"s": ZS, "J": MV}
        io = kasm.apply(p, c4, "kiotrf", tinst(k31a.KIOTRF_H, mI), tsub(k31a.KIOTRF_C, mI), f)
        assert tsub(k31a.KIOTRF_C, mI) == "A. f e. %s %s" % (D2, IOFj(MV, ZS, "f"))
        r = p.st("ralrimiva", [io], "( %s -> A. %s e. %s A. f e. %s %s )" % (c3.H, ZS, D1, D2, IOFj(MV, ZS, "f")))
        cv = p.st("cbvralvw", [p.st("!cong", [], "( %s = s -> ( A. f e. %s %s <-> A. f e. %s %s ) )" % (ZS, D2, IOFj(MV, ZS, "f"), D2, IOFj(MV, "s", "f")))],
                  "( A. %s e. %s A. f e. %s %s <-> %s )" % (ZS, D1, D2, IOFj(MV, ZS, "f"), KINDLR(MV)))
        return c3.st("sylib", [r, cv], KINDLR(MV))
    ral_intro(p, c, "j", MV, Mm, KINDLR, prove)
    p.done()



# ------------------------------------------------------------------ kindx1r , kindx2r , kindmodr
import inspect
import k20b
Y_ = "dom ( 1st ` E )"
XI1R = "( { <. %s , <. L , %s >. >. , <. R , <. M , %s >. >. } u. ran ( j e. %s |-> <. %s , <. L , %s >. >. ) )" % (Is, As, KRTR, Mm, Ks("j"), Cs("j"))
XI2R = "ran ( j e. %s |-> <. M , <. %s , <. %s , %s >. >. >. )" % (Mm, RLj("j"), RHj("j"), RYj("j"))
SEMXU1R = tinst(k20b.SEMX1, {"T": "U", "X": XI1R})
SEMXU2R = tinst(k20b.SEMX2, {"T": "U", "X": XI2R})
EXTR = "<. ( ( 1st ` E ) u. %s ) , ( ( 2nd ` E ) u. %s ) >." % (XI1R, XI2R)
KINDMR_H = tinst(KINDR_H, {"Y": Y_})


def _ns20():
    ns = dict(vars(k20c))
    ns.update(P=P, KINDI=KINDIR, KINDCA=KINDCRA, KINDC=KINDCR, KINDR=KINDRR, KRT=KRTR, XI1=XI1R, XI2=XI2R, SEMXU1=SEMXU1R, SEMXU2=SEMXU2R,
              KINDLA=KINDLRA, KINDL=KINDLR, RLj=RLj, KIND_H=KINDMR_H, EXT=EXTR)
    return ns


def gen_kindx1r():
    src = inspect.getsource(k20c.gen_kindx1).replace("def gen_kindx1():", "def gen_kindx1r():", 1)
    src = src.replace('P("kindx1", "The constant entries of a declaration hold', 'P("kindx1r", "The constant entries of a declaration with recursive fields hold', 1)
    ns = _ns20()
    exec(src, ns)
    ns["gen_kindx1r"]()


def gen_kindx2r():
    src = inspect.getsource(k20c.gen_kindx2).replace("def gen_kindx2():", "def gen_kindx2r():", 1)
    src = src.replace('P("kindx2", "The iota rules of a declaration,', 'P("kindx2r", "The iota rules of a declaration with recursive fields,', 1)
    old = 'EJ = lambda j: "<. M , <. %s , <. ( D KRh %s ) , ( D KRy %s ) >. >. >." % (RLj(j), j, j)'
    assert old in src
    src = src.replace(old, 'EJ = lambda j: "<. M , <. %s , <. %s , %s >. >. >." % (RLj(j), RHj(j), RYj(j))', 1)
    src = src.replace('"( D KRh %s )" % CV', 'RHj(CV)').replace('"( D KRy %s )" % CV', 'RYj(CV)')
    assert "KRh " not in src and "KRy " not in src
    ns = _ns20()
    ns.update(RHj=RHj, RYj=RYj)
    exec(src, ns)
    ns["gen_kindx2r"]()


def gen_kindmodr():
    src = inspect.getsource(k20c.gen_kindmod).replace("def gen_kindmod():", "def gen_kindmodr():", 1)
    src = src.replace('P("kindmod", "Under the semantic hypotheses,', 'P("kindmodr", "Under the semantic hypotheses of a declaration with recursive fields,', 1)
    for a, b in (('p.st("kindi"', 'p.st("kindir"'), ('p.st("kindc"', 'p.st("kindcr"'), ('p.st("kindr"', 'p.st("kindrr"'), ('p.st("kindl"', 'p.st("kindlr"'),
                 ('p.st("kindx1"', 'p.st("kindx1r"'), ('p.st("kindx2"', 'p.st("kindx2r"')):
        assert a in src, a
        src = src.replace(a, b, 1)
    src = src.replace("    assert k20b.KMODAGR_H[1][1] == AGRd\n", "")
    ns = _ns20()
    ns.update(AGRd="A. o e. %s ( T ` o ) = ( U ` o )" % Y_)
    exec(src, ns)
    ns["gen_kindmodr"]()


if __name__ == "__main__":
    gen_kindir()
    gen_kindcr()
    gen_kindrr()
    gen_kindlr()
    gen_kindx1r()
    gen_kindx2r()
    gen_kindmodr()
    open("k33a.msrc", "w").write("\n".join(kh.L) + "\n")
