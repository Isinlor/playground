#!/usr/bin/env python3
"""Step 4c, M5 (k48, first part): the model of an environment extended by
a mutual block, under semantic hypotheses ( k33a for a mutual block).  The
context is assembled from the hypotheses of the four typing lemmas
( ` kmvibtyp ` , ` kmvcbtyp ` , ` kmvrbtyp ` , ` kmiotrf ` ) with the
per-former facts ( k44v's ` EDp ` ) and the values of the constructors and
recursors at the assignment: the level-independent ones as they are, the
per-constructor ones under ` A. j e. M ` , the per-former ones under
` A. c" e. n ` , the ones that depend on the level valuation under
` A. l' e. D1 ` ; per-constructor facts that are a per-former fact at the
owner ` O ( J ) ` are taken from there, and ` ALLEp ` of ` kmiotrf ` is
assembled from the per-former facts.  The entries of the formers
( ` kmindir ` ), the constructors ( ` kmindcr ` ), the recursors
( ` kmindrr ` ) and the rules ( ` kmindlr ` ) hold at such an assignment
` U ` , so ` U ` is a model of the extended environment ( ` kmindx1r ` ,
` kmindx2r ` , ` kmindmodr ` ).  Writes k48a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM
from k16c import KIl
from k16d import elnn_l
from k19a import NM, NMv, PM, knmtel_at, NTELR
import k20b
import k20c
from k20c import ent_eq, subst_goal
from k33a import split_tree, fin_sf2
import k40a
import k40d
import k41g
import k41h
from k41h import Pp, NF, Mm, Cs, Ks, Os, Ie, Ae, Qe, USp
from k41f import KMRTGSH_H, KMRTGSH_C, R1, NRm, RTGm
import k42a
import k43b
import k43e
import k43g
import k44m
import k44v
import k45d
import k45f
from k45b import pick

grp, conj_split = k44m.grp, k44m.conj_split
LV = "l'"
CVJ = "j"
Y_ = "dom ( 1st ` E )"
OJ = Os("J")
UKm = "( U ` %s ) = %s" % (Ks("J"), k40a.MVC("D", "J", "T", "U"))
URm = "( U ` ( R ` E ) ) = %s" % k42a.MVRB("D", "E", "T", "U")
VIBC = "( %s ` S ) e. %s" % (k40a.MVI("D", "T", "E"), KIl(Ae("E"), R0, "S", "T"))
VCBC = k43g.KVCB_C
VRBC = k43e.KMVRBTYP_C
ALLEp = k44v.ALLEp


def _norm(l):
    return tsub(l, {"s": "S"})


def _collect():
    out = []
    for t in (k40d.KVIB_H, k43g.KVCB_H, k43e.KVT_H, tuple(k45f.KMIOTRF_L), (UKm,), (URm,), tuple(k44v.EDp)):
        for l in leaves(t):
            n = _norm(l)
            if n not in out:
                out.append(n)
    return out


ALL = _collect()
DROP = {"S e. %s" % D1, "J e. %s" % Mm, "T e. %s" % D3, "E e. %s" % NF, _norm(ALLEp)}
HAS = lambda l, v: v in l.split()
L0 = [l for l in ALL if l not in DROP and not HAS(l, "S") and not HAS(l, "J") and not HAS(l, "E")]
LE = [l for l in ALL if l not in DROP and not HAS(l, "S") and HAS(l, "E")]
LSE = [l for l in ALL if l not in DROP and HAS(l, "S") and HAS(l, "E")]
_INST = {tsub(x, {"E": OJ}) for x in LE + LSE + ["E e. %s" % NF]}
LJall = [l for l in ALL if l not in DROP and not HAS(l, "S") and HAS(l, "J")]
LSJall = [l for l in ALL if l not in DROP and HAS(l, "S") and HAS(l, "J")]
LJ = [l for l in LJall if l not in _INST]
LSJ = [l for l in LSJall if l not in _INST]
LS = [l for l in ALL if l not in DROP and HAS(l, "S") and not HAS(l, "J") and not HAS(l, "E")]
assert not LS, [x[:80] for x in LS]
assert not [l for l in ALL if HAS(l, "J") and HAS(l, "E")]
TOK = set()
for l in ALL:
    TOK |= set(l.split())
CVE = pick(TOK | {CVJ, LV, "s", "f", "U", "T", "E", "R", "Y"})[0]
assert CVE not in TOK
CJ = lambda ls, j: tstr(grp([tsub(l, {"J": j}) for l in ls]))
CE = lambda ls, e: tstr(grp([tsub(l, {"E": e}) for l in ls]))
SEMB = lambda z: tstr(grp(["A. %s e. %s %s" % (CVJ, Mm, tsub(CJ(LSJ, CVJ), {"S": z})), "A. %s e. %s %s" % (CVE, NF, tsub(CE(LSE, CVE), {"S": z}))]))
PERJ = "A. %s e. %s %s" % (CVJ, Mm, CJ(LJ, CVJ))
PERE = "A. %s e. %s %s" % (CVE, NF, CE(LE, CVE))
SEMSR = "A. %s e. %s %s" % (LV, D1, SEMB(LV))
for l in LJ + LSJ:
    assert CVJ not in l.split(), l[:100]
for l in LSJ + LSE:
    assert LV not in l.split(), l[:100]
KMINDR_L = ["T KMod E", "E e. KScp"] + L0 + [PERJ, PERE, SEMSR]
KMINDR_H = grp(KMINDR_L)
AGRt = "A. o e. Y ( T ` o ) = ( U ` o )"
assert AGRt in L0 and "U e. %s" % D3 in L0 and "Y e. ~P _om" in L0


def tD_of(p, c):
    return c.st("syl", [c.get("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)


def con_facts(p, c, c3, m):
    """in c3 (containing m e. M): the per-constructor level-independent leaves at m, and the per-former ones at its owner"""
    jl = c3.get("%s e. %s" % (m, Mm))
    al = rsp_at(p, c3, CVJ, m, Mm, lambda j: CJ(LJ, j), up(p, c.get(PERJ), PERJ, [c.H, c3.H]), jl)
    out = split_tree(p, c3, al, grp([tsub(l, {"J": m}) for l in LJ]))
    out["%s e. %s" % (m, Mm)] = jl
    OWN = k43b.OWN
    om = rsp_at(p, c3, "o", m, Mm, lambda o: "%s e. %s" % (Os(o), NF), up(p, c.get(OWN), OWN, [c.H, c3.H]), jl)
    OM = Os(m)
    ae = rsp_at(p, c3, CVE, OM, NF, lambda e: CE(LE, e), up(p, c.get(PERE), PERE, [c.H, c3.H]), om)
    out.update(split_tree(p, c3, ae, grp([tsub(l, {"E": OM}) for l in LE])))
    out["%s e. %s" % (OM, NF)] = om
    return out


def form_facts(p, c, c3, e):
    """in c3 (containing e e. n): the per-former level-independent leaves at e"""
    el = c3.get("%s e. %s" % (e, NF))
    ae = rsp_at(p, c3, CVE, e, NF, lambda x: CE(LE, x), up(p, c.get(PERE), PERE, [c.H, c3.H]), el)
    out = split_tree(p, c3, ae, grp([tsub(l, {"E": e}) for l in LE]))
    out["%s e. %s" % (e, NF)] = el
    return out


def lev_facts(p, c, c3, c4, f3, z, zl, m=None, e=None, oe=None):
    """in c4 = c3 + z e. D1: the level-and-constructor leaves at z , m and the level-and-former leaves at z , e ( oe : the owner of m )"""
    L4 = lambda lab, st: up(p, lab, st, [c3.H, c4.H])
    f = {k: L4(v, k) for k, v in f3.items()}
    sem = rsp_at(p, c4, LV, z, D1, SEMB, up(p, c.get(SEMSR), SEMSR, [c.H, c3.H, c4.H]), zl)
    AJ = "A. %s e. %s %s" % (CVJ, Mm, tsub(CJ(LSJ, CVJ), {"S": z}))
    AE = "A. %s e. %s %s" % (CVE, NF, tsub(CE(LSE, CVE), {"S": z}))
    aj, ae = c4.st("simpld", [sem], AJ), c4.st("simprd", [sem], AE)
    f[AE] = ae
    if m is not None:
        al = rsp_at(p, c4, CVJ, m, Mm, lambda j: tsub(CJ(LSJ, j), {"S": z}), aj, f["%s e. %s" % (m, Mm)])
        f.update(split_tree(p, c4, al, grp([tsub(l, {"J": m, "S": z}) for l in LSJ])))
    for x in [v for v in (e, oe) if v is not None]:
        ax = rsp_at(p, c4, CVE, x, NF, lambda y: tsub(CE(LSE, y), {"S": z}), ae, f["%s e. %s" % (x, NF)])
        f.update(split_tree(p, c4, ax, grp([tsub(l, {"E": x, "S": z}) for l in LSE])))
    f["%s e. %s" % (z, D1)] = zl
    return f


def allep_at(p, c, c4, chain, z, f):
    """( c4.H -> ALLEp at level z ) from the per-former leaves; chain: the hypotheses from c to c4"""
    A_ = tsub(_norm(ALLEp), {"S": z})
    PS = lambda x: tsub(_norm(k44v.PSIp(x)), {"S": z})
    assert A_ == "A. f' e. %s %s" % (NF, PS("f'"))
    tok = set(tstr(c4.t).split()) | set(A_.split())
    xv = pick(tok)[0]
    AE = "A. %s e. %s %s" % (CVE, NF, tsub(CE(LSE, CVE), {"S": z}))

    def pf(c5):
        xl = c5.get("%s e. %s" % (xv, NF))
        fx = {}
        ae = rsp_at(p, c5, CVE, xv, NF, lambda e: CE(LE, e), up(p, c.get(PERE), PERE, chain + [c5.H]), xl)
        fx.update(split_tree(p, c5, ae, grp([tsub(l, {"E": xv}) for l in LE])))
        se = rsp_at(p, c5, CVE, xv, NF, lambda e: tsub(CE(LSE, e), {"S": z}), up(p, f[AE], AE, [c4.H, c5.H]), xl)
        fx.update(split_tree(p, c5, se, grp([tsub(l, {"E": xv, "S": z}) for l in LSE])))
        fx["%s e. %s" % (xv, NF)] = xl
        T_ = grp([tsub(_norm(l), {"E": xv, "S": z}) for l in k44v.EDp])
        assert tstr(T_) == PS(xv)
        miss = kasm.missing(c5, T_, fx)
        assert not miss, [m_[:150] for m_ in miss]
        return kasm.build(p, c5, T_, fx)
    return ral_intro(p, c4, "f'", xv, NF, PS, pf)


# ------------------------------------------------------------------ the entries
KMINDI = lambda e: "A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s" % (D1, D2, Ie(e), KIl(Ae(e), "f", "s", "U"))
KMINDIA = "A. e e. %s %s" % (NF, KMINDI("e"))
KMINDC = lambda j: "A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s" % (D1, D2, Ks(j), KIl(Cs(j), "f", "s", "U"))
KMINDCA = "A. j e. %s %s" % (Mm, KMINDC("j"))
KRTe = lambda e: "( D KMrt %s )" % e
KMINDR = lambda e: "A. s e. %s A. f e. %s ( ( U ` ( R ` %s ) ) ` s ) e. %s" % (D1, D2, e, KIl(KRTe(e), "f", "s", "U"))
KMINDRA = "A. e e. %s %s" % (NF, KMINDR("e"))
RLj = lambda j: "( ( R KMrl D ) ` %s )" % j
RHj = lambda j: "( ( R KMrh D ) ` %s )" % j
RYj = lambda j: "( D KMry %s )" % j
IOFj = lambda j, s_, f_: "( %s = %s /\\ %s e. %s )" % (KIl(RLj(j), f_, s_, "U"), KIl(RHj(j), f_, s_, "U"), KIl(RLj(j), f_, s_, "U"), KIl(RYj(j), f_, s_, "U"))
KMINDL = lambda j: "A. s e. %s A. f e. %s %s" % (D1, D2, IOFj(j, "s", "f"))
KMINDLA = "A. j e. %s %s" % (Mm, KMINDL("j"))


def nm_as_e(p, c, f, e):
    """( H -> NM(A_e, Y) ) from the names of A_e's binder domains and the sort at its end (per-former leaves)"""
    A_, Q_ = Ae(e), Qe(e)
    NN = "( %s +o %s )" % (Pp, Q_)
    sA, sP, sQ, yP = f["%s e. KEx" % A_], c.get("%s e. _om" % Pp), f["%s e. _om" % Q_], c.get("Y e. ~P _om")
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Q_, NN))], "%s e. _om" % NN)
    tel = knmtel_at(p, c, A_, sA, NN, nn, f[KPS(A_, NN)], "Y", yP)
    NMA = "A. k e. %s %s" % (NN, NM(DM(A_, "k"), "Y"))
    na = c.st("sylib", [f[NMA], p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( %s <-> %s ) )" % (NM(DM(A_, "k"), "Y"), NM(DM(A_, "o"), "Y")))],
                                               "( %s <-> A. o e. %s %s )" % (NMA, NN, NM(DM(A_, "o"), "Y")))], "A. o e. %s %s" % (NN, NM(DM(A_, "o"), "Y")))
    uu = tsub(k40d.uu, {"E": e})
    SH = "%s = <. 1o , %s >." % (BD(A_, NN), uu)
    sh = f[SH]
    SRT = "<. 1o , %s >." % uu
    ns = c.st("syl", [yP, p.st("knmsv", [p.st("fvex", [], "%s e. _V" % uu)], "( Y e. %s -> %s = 1o )" % (PM, NMv(SRT, "Y")))], NM(SRT, "Y"))
    nb = c.st("mpbird", [ns, c.st("eqeq1d", [c.st("fveq1d", [c.st("fveq2d", [sh], "( KNm ` %s ) = ( KNm ` %s )" % (BD(A_, NN), SRT))], "%s = %s" % (NMv(BD(A_, NN), "Y"), NMv(SRT, "Y")))],
                                                 "( %s <-> %s )" % (NM(BD(A_, NN), "Y"), NM(SRT, "Y")))], NM(BD(A_, NN), "Y"))
    return c.st("mpbird", [c.st("jca", [na, nb], NTELR(A_, "Y", NN)), tel], NM(A_, "Y"))


def gen_kmindir():
    p = P("kmindir", "The entries of the formers of a mutual block hold at an assignment that gives them the values of ` KMvi ` .")
    c = Ctx(p, KMINDR_H)
    g = c.get
    tD = tD_of(p, c)
    MV, ZS, GS = pick(set(tstr(c.t).split()) | set(KMINDIA.split()) | {"s", "f", "e"}, 3)

    def prove(c3):
        f3 = form_facts(p, c, c3, MV)
        tD3 = up(p, tD, "T e. %s" % D3, [c.H, c3.H])
        c4 = Ctx(p, (c3.t, ("%s e. %s" % (ZS, D1), "%s e. %s" % (GS, D2))))
        zl, gl = c4.get("%s e. %s" % (ZS, D1)), c4.get("%s e. %s" % (GS, D2))
        f = lev_facts(p, c, c3, c4, f3, ZS, zl, e=MV)
        f["T e. %s" % D3] = up(p, tD3, "T e. %s" % D3, [c3.H, c4.H])
        mE = {"S": ZS, "E": MV}
        HV = tinst(k40d.KVIB_H, mE)
        miss = kasm.missing(c4, HV, f)
        assert not miss, [m_[:150] for m_ in miss]
        vi = kasm.apply(p, c4, "kmvibtyp", HV, tsub(VIBC, mE), f)
        UIV = "A. e e. %s ( U ` %s ) = %s" % (NF, Ie("e"), k40a.MVI("D", "T", "e"))
        ui0 = rsp_at(p, c4, "e", MV, NF, lambda e: "( U ` %s ) = %s" % (Ie(e), k40a.MVI("D", "T", e)), c4.get(UIV), f["%s e. %s" % (MV, NF)])
        VIBz = "( %s ` %s )" % (k40a.MVI("D", "T", MV), ZS)
        ui = c4.st("fveq1d", [ui0], "( ( U ` %s ) ` %s ) = %s" % (Ie(MV), ZS, VIBz))
        A_ = Ae(MV)
        v1 = c4.st("eqeltrd", [ui, vi], "( ( U ` %s ) ` %s ) e. %s" % (Ie(MV), ZS, KIl(A_, R0, ZS, "T")))
        r0 = c4.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
        nA = nm_as_e(p, c4, f, MV)
        sA, yP, uD = f["%s e. KEx" % A_], c4.get("Y e. ~P _om"), c4.get("U e. %s" % D3)
        KM = "( ( ( %s e. KEx /\\ Y e. %s /\\ %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) ) -> %s = %s )" % (
            A_, PM, NM(A_, "Y"), ZS, D1, R0, D2, D3, D3, AGRt, KIl(A_, R0, ZS, "T"), KIl(A_, R0, ZS, "U"))
        km = c4.st("syl3anc", [c4.st("3jca", [sA, yP, nA], "( %s e. KEx /\\ Y e. %s /\\ %s )" % (A_, PM, NM(A_, "Y"))), c4.st("jca", [zl, r0], "( %s e. %s /\\ %s e. %s )" % (ZS, D1, R0, D2)),
                               c4.st("jca", [c4.st("jca", [f["T e. %s" % D3], uD], "( T e. %s /\\ U e. %s )" % (D3, D3)), c4.get(AGRt)], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGRt)), p.st("kinmo", [], KM)],
                   "%s = %s" % (KIl(A_, R0, ZS, "T"), KIl(A_, R0, ZS, "U")))
        v2 = c4.st("eleqtrd", [v1, km], "( ( U ` %s ) ` %s ) e. %s" % (Ie(MV), ZS, KIl(A_, R0, ZS, "U")))
        CLA = "A. e e. %s %s" % (NF, CL(Ae("e"), "(/)"))
        cla = rsp_at(p, c4, "e", MV, NF, lambda e: CL(Ae(e), "(/)"), c4.get(CLA), f["%s e. %s" % (MV, NF)])
        v3 = k20c.to_tail(p, c4, A_, sA, cla, ZS, zl, GS, gl, uD, v2, "( ( U ` %s ) ` %s )" % (Ie(MV), ZS))
        BZ = lambda z, g_: "( ( U ` %s ) ` %s ) e. %s" % (Ie(MV), z, KIl(A_, g_, z, "U"))
        return fin_sf2(p, c3, c4, v3, BZ, KMINDI(MV), ZS, GS)
    ral_intro(p, c, "e", MV, NF, KMINDI, prove)
    p.done()


def gen_kmindcr():
    p = P("kmindcr", "The entries of the constructors of a mutual block hold at an assignment that gives them the values of ` KMvc ` .")
    c = Ctx(p, KMINDR_H)
    g = c.get
    tD = tD_of(p, c)
    MV, ZS, GS = pick(set(tstr(c.t).split()) | set(KMINDCA.split()) | {"s", "f"}, 3)

    def prove(c3):
        f3 = con_facts(p, c, c3, MV)
        f3["T e. %s" % D3] = up(p, tD, "T e. %s" % D3, [c.H, c3.H])
        c4 = Ctx(p, (c3.t, ("%s e. %s" % (ZS, D1), "%s e. %s" % (GS, D2))))
        zl, gl = c4.get("%s e. %s" % (ZS, D1)), c4.get("%s e. %s" % (GS, D2))
        f = lev_facts(p, c, c3, c4, f3, ZS, zl, m=MV, oe=Os(MV))
        mJ = {"S": ZS, "J": MV}
        CVC = tsub(VCBC, mJ)
        HC = tinst(k43g.KVCB_H, mJ)
        miss = kasm.missing(c4, HC, f)
        assert not miss, [m_[:150] for m_ in miss]
        vc = kasm.apply(p, c4, "kmvcbtyp", HC, CVC, f)
        UKmv = tsub(UKm, {"J": MV})
        VCz = "( %s ` %s )" % (k40a.MVC("D", MV, "T", "U"), ZS)
        ue = c4.st("fveq1d", [f[UKmv]], "( ( U ` %s ) ` %s ) = %s" % (Ks(MV), ZS, VCz))
        v1 = c4.st("eqeltrd", [ue, vc], "( ( U ` %s ) ` %s ) e. %s" % (Ks(MV), ZS, KIl(Cs(MV), R0, ZS, "U")))
        CLC = "A. j' e. %s %s" % (Mm, CL(Cs("j'"), "(/)"))
        clm = rsp_at(p, c4, "j'", MV, Mm, lambda j: CL(Cs(j), "(/)"), c4.get(CLC), f["%s e. %s" % (MV, Mm)])
        v2 = k20c.to_tail(p, c4, Cs(MV), f["%s e. KEx" % Cs(MV)], clm, ZS, zl, GS, gl, c4.get("U e. %s" % D3), v1, "( ( U ` %s ) ` %s )" % (Ks(MV), ZS))
        BZ = lambda z, g_: "( ( U ` %s ) ` %s ) e. %s" % (Ks(MV), z, KIl(Cs(MV), g_, z, "U"))
        return fin_sf2(p, c3, c4, v2, BZ, KMINDC(MV), ZS, GS)
    ral_intro(p, c, "j", MV, Mm, KMINDC, prove)
    p.done()


def rtr_facts(p, c, f, e, z, zl):
    """( c.H -> ( D KMrt e ) e. KEx ) and ( c.H -> CL ( ( D KMrt e ) , (/) ) ) through kmclrtr , kmrtgsh , kmrtrg"""
    mE = {"E": e, "S": z}
    KH = tinst(k45d.KMCLRTR_H, mE)
    fx = dict(f)
    miss = kasm.missing(c, KH, fx)
    assert not miss, [m_[:150] for m_ in miss]
    cr = kasm.apply(p, c, "kmclrtr", KH, tinst(k45d.KMCLRTR_C, mE), fx)
    SH = tinst(k45d.SHm, {"E": e})
    RT = tinst(k45d.TB2(RTGm), {"E": e})
    sh = c.st("simpld", [cr], SH)
    cl = c.st("simprd", [cr], CL(RT, "(/)"))
    kr2 = kasm.apply(p, c, "kmrtgsh", tinst(k45d.TB2(KMRTGSH_H), {"E": e}), tinst(k45d.TB2(KMRTGSH_C), {"E": e}), {SH: sh})
    r1 = c.st("simp1d", [kr2], tinst(k45d.TB2(R1), {"E": e}))
    rK = c.st("simpld", [r1], "%s e. KEx" % RT)
    eo = elnn_l(p, c, e, f["%s e. %s" % (e, NF)], NF, c.get("%s e. _om" % NF))
    kr = c.st("syl2anc", [c.get("D e. _V"), eo, p.st("kmrtrg", [], "( ( D e. _V /\\ %s e. _om ) -> %s = %s )" % (e, KRTe(e), RT))], "%s = %s" % (KRTe(e), RT))
    assert tinst(k41g.RTG2, {"E": e}) == RT
    krc = c.st("eqcomd", [kr], "%s = %s" % (RT, KRTe(e)))
    a, _ = rw(p, c, rK, "%s e. KEx" % RT, krc, RT, KRTe(e))
    b, _ = rw(p, c, cl, CL(RT, "(/)"), krc, RT, KRTe(e))
    return a, b


def gen_kmindrr():
    p = P("kmindrr", "The entries of the recursors of a mutual block hold at an assignment that gives them the values of ` KMvrb ` .")
    c = Ctx(p, KMINDR_H)
    g = c.get
    tD = tD_of(p, c)
    MV, ZS, GS = pick(set(tstr(c.t).split()) | set(KMINDRA.split()) | {"s", "f", "e"}, 3)

    def prove(c3):
        f3 = form_facts(p, c, c3, MV)
        tD3 = up(p, tD, "T e. %s" % D3, [c.H, c3.H])
        c4 = Ctx(p, (c3.t, ("%s e. %s" % (ZS, D1), "%s e. %s" % (GS, D2))))
        zl, gl = c4.get("%s e. %s" % (ZS, D1)), c4.get("%s e. %s" % (GS, D2))
        f = lev_facts(p, c, c3, c4, f3, ZS, zl, e=MV)
        f["T e. %s" % D3] = up(p, tD3, "T e. %s" % D3, [c3.H, c4.H])
        mE = {"s": ZS, "E": MV}
        HR = tinst(k43e.KVT_H, mE)
        miss = kasm.missing(c4, HR, f)
        assert not miss, [m_[:150] for m_ in miss]
        vr = kasm.apply(p, c4, "kmvrbtyp", HR, tsub(VRBC, mE), f)
        VR = "( %s ` %s )" % (k42a.MVRB("D", MV, "T", "U"), ZS)
        assert tsub(VRBC, mE) == "%s e. %s" % (VR, KIl(KRTe(MV), R0, ZS, "U"))
        ue = c4.st("fveq1d", [f[tsub(URm, {"E": MV})]], "( ( U ` ( R ` %s ) ) ` %s ) = %s" % (MV, ZS, VR))
        v1 = c4.st("eqeltrd", [ue, vr], "( ( U ` ( R ` %s ) ) ` %s ) e. %s" % (MV, ZS, KIl(KRTe(MV), R0, ZS, "U")))
        rK, rC = rtr_facts(p, c4, f, MV, ZS, zl)
        v2 = k20c.to_tail(p, c4, KRTe(MV), rK, rC, ZS, zl, GS, gl, c4.get("U e. %s" % D3), v1, "( ( U ` ( R ` %s ) ) ` %s )" % (MV, ZS))
        BZ = lambda z, g_: "( ( U ` ( R ` %s ) ) ` %s ) e. %s" % (MV, z, KIl(KRTe(MV), g_, z, "U"))
        return fin_sf2(p, c3, c4, v2, BZ, KMINDR(MV), ZS, GS)
    ral_intro(p, c, "e", MV, NF, KMINDR, prove)
    p.done()


def gen_kmindlr():
    p = P("kmindlr", "The iota rules of a mutual block hold at an assignment that gives the formers, the constructors and the recursors their values.")
    c = Ctx(p, KMINDR_H)
    g = c.get
    tD = tD_of(p, c)
    MV, ZS = pick(set(tstr(c.t).split()) | set(KMINDLA.split()) | set(k45f.KMIOTRF_C.split()) | {"s", "f"}, 2)

    def prove(c3):
        f3 = con_facts(p, c, c3, MV)
        f3["T e. %s" % D3] = up(p, tD, "T e. %s" % D3, [c.H, c3.H])
        c4 = Ctx(p, (c3.t, "%s e. %s" % (ZS, D1)))
        zl = c4.get("%s e. %s" % (ZS, D1))
        f = lev_facts(p, c, c3, c4, f3, ZS, zl, m=MV, oe=Os(MV))
        f[tsub(_norm(ALLEp), {"S": ZS})] = allep_at(p, c, c4, [c.H, c3.H, c4.H], ZS, f)
        mI = {"s": ZS, "J": MV}
        HI = tinst(k45f.KMIOTRF_H, mI)
        miss = kasm.missing(c4, HI, f)
        assert not miss, [m_[:150] for m_ in miss]
        io = kasm.apply(p, c4, "kmiotrf", HI, tsub(k45f.KMIOTRF_C, mI), f)
        assert tsub(k45f.KMIOTRF_C, mI) == "A. f e. %s %s" % (D2, IOFj(MV, ZS, "f"))
        r = p.st("ralrimiva", [io], "( %s -> A. %s e. %s A. f e. %s %s )" % (c3.H, ZS, D1, D2, IOFj(MV, ZS, "f")))
        cv = p.st("cbvralvw", [p.st("!cong", [], "( %s = s -> ( A. f e. %s %s <-> A. f e. %s %s ) )" % (ZS, D2, IOFj(MV, ZS, "f"), D2, IOFj(MV, "s", "f")))],
                  "( A. %s e. %s A. f e. %s %s <-> %s )" % (ZS, D1, D2, IOFj(MV, ZS, "f"), KMINDL(MV)))
        return c3.st("sylib", [r, cv], KMINDL(MV))
    ral_intro(p, c, "j", MV, Mm, KMINDL, prove)
    p.done()


# ------------------------------------------------------------------ kmindx1r , kmindx2r , kmindmodr
XIF = "ran ( e e. %s |-> <. %s , <. L , %s >. >. )" % (NF, Ie("e"), Ae("e"))
XIC = "ran ( j e. %s |-> <. %s , <. L , %s >. >. )" % (Mm, Ks("j"), Cs("j"))
XIR = "ran ( e e. %s |-> <. ( R ` e ) , <. M , %s >. >. )" % (NF, KRTe("e"))
XI1M = "( ( %s u. %s ) u. %s )" % (XIF, XIC, XIR)
XI2M = "ran ( j e. %s |-> <. M , <. %s , <. %s , %s >. >. >. )" % (Mm, RLj("j"), RHj("j"), RYj("j"))
SEMXU1M = tinst(k20b.SEMX1, {"T": "U", "X": XI1M})
SEMXU2M = tinst(k20b.SEMX2, {"T": "U", "X": XI2M})
EXTM = "<. ( ( 1st ` E ) u. %s ) , ( ( 2nd ` E ) u. %s ) >." % (XI1M, XI2M)
GOAL1, GOAL2 = k20c.GOAL1, k20c.GOAL2


def _rn_case(p, cq, ci, ENTv, exE, RN, v, dom, EJ, hyp_fn, hypA, n_fn, y_fn, LL, G, CV):
    """the case ENTv e. RN = ran ( v e. dom |-> EJ(v) ) : the goal G from hypA = A. v e. dom hyp_fn(v)"""
    cr = Ctx(p, (ci.t, "%s e. %s" % (ENTv, RN)))
    MP = RN[4:]
    el = p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> ( %s e. %s <-> E. %s e. %s %s = %s ) )" % (ENTv, ENTv, RN, v, dom, ENTv, EJ(v)))
    el2 = p.st("ax-mp", [exE, el], "( %s e. %s <-> E. %s e. %s %s = %s )" % (ENTv, RN, v, dom, ENTv, EJ(v)))
    cv = p.st("cbvrexvw", [p.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (v, CV, ENTv, EJ(v), ENTv, EJ(CV)))], "( E. %s e. %s %s = %s <-> E. %s e. %s %s = %s )" % (v, dom, ENTv, EJ(v), CV, dom, ENTv, EJ(CV)))
    ex = cr.st("sylib", [cr.st("sylib", [cr.get("%s e. %s" % (ENTv, RN)), el2], "E. %s e. %s %s = %s" % (v, dom, ENTv, EJ(v))), cv], "E. %s e. %s %s = %s" % (CV, dom, ENTv, EJ(CV)))
    cm = Ctx(p, (cr.t, "%s e. %s" % (CV, dom)))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENTv, EJ(CV))))
    eqs = ent_eq(p, ce, ce.get("%s = %s" % (ENTv, EJ(CV))), ["p", "q", "r"], [n_fn(CV), LL, y_fn(CV)])
    hc = rsp_at(p, ce, v, CV, dom, hyp_fn, ce.get(hypA), ce.get("%s e. %s" % (CV, dom)))
    g = subst_goal(p, ce, hc, GOAL1, ["p", "r"], [n_fn(CV), y_fn(CV)], [eqs[0], eqs[2]])
    return cr.st("mpd", [ex, p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENTv, EJ(CV), G))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cr.H, CV, dom, ENTv, EJ(CV), G))], G)


def gen_kmindx1r():
    p = P("kmindx1r", "The constant entries of a mutual block hold in a model of the entries of the formers, the constructors and the recursors.")
    c = Ctx(p, (KMINDIA, KMINDCA, KMINDRA))
    ENTv = "<. p , <. q , r >. >."
    exE = p.st("opex", [], "%s e. _V" % ENTv)
    CV = "k"
    for t_ in (KMINDIA, KMINDCA, KMINDRA, XI1M):
        assert CV not in t_.split()
    cq = Ctx(p, (c.t, ("p e. _om", "q e. _om", "r e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. %s" % (ENTv, XI1M)))
    G = GOAL1("p", "r")
    U2 = "( %s u. %s )" % (XIF, XIC)
    un = ci.st("sylib", [ci.get("%s e. %s" % (ENTv, XI1M)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENTv, XI1M, ENTv, U2, ENTv, XIR))], "( %s e. %s \\/ %s e. %s )" % (ENTv, U2, ENTv, XIR))
    cu = Ctx(p, (ci.t, "%s e. %s" % (ENTv, U2)))
    un2 = cu.st("sylib", [cu.get("%s e. %s" % (ENTv, U2)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENTv, U2, ENTv, XIF, ENTv, XIC))], "( %s e. %s \\/ %s e. %s )" % (ENTv, XIF, ENTv, XIC))
    gF = _rn_case(p, cq, cu, ENTv, exE, XIF, "e", NF, lambda e: "<. %s , <. L , %s >. >." % (Ie(e), Ae(e)), KMINDI, KMINDIA, Ie, Ae, "L", G, CV)
    gC = _rn_case(p, cq, cu, ENTv, exE, XIC, "j", Mm, lambda j: "<. %s , <. L , %s >. >." % (Ks(j), Cs(j)), KMINDC, KMINDCA, Ks, Cs, "L", G, CV)
    gU = cu.st("mpjaod", [p.st("ex", [gF], "( %s -> ( %s e. %s -> %s ) )" % (cu.H, ENTv, XIF, G)), p.st("ex", [gC], "( %s -> ( %s e. %s -> %s ) )" % (cu.H, ENTv, XIC, G)), un2], G)
    gR = _rn_case(p, cq, ci, ENTv, exE, XIR, "e", NF, lambda e: "<. ( R ` %s ) , <. M , %s >. >." % (e, KRTe(e)), KMINDR, KMINDRA, lambda e: "( R ` %s )" % e, KRTe, "M", G, CV)
    gi = ci.st("mpjaod", [p.st("ex", [gU], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENTv, U2, G)), p.st("ex", [gR], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENTv, XIR, G)), un], G)
    lab = p.st("ex", [gi], "( %s -> ( %s e. %s -> %s ) )" % (cq.H, ENTv, XI1M, G))
    BODY = "( %s e. %s -> %s )" % (ENTv, XI1M, GOAL1("p", "r"))
    p.st("ralrimivvva", [lab], "( %s -> A. p e. _om A. q e. _om A. r e. KEx %s )" % (c.H, BODY))
    assert "( %s -> A. p e. _om A. q e. _om A. r e. KEx %s )" % (c.H, BODY) == "( %s -> %s )" % (c.H, SEMXU1M)
    p.done()


def gen_kmindx2r():
    p = P("kmindx2r", "The iota rules of a mutual block, as definitional equalities, hold in a model of them.")
    c = Ctx(p, KMINDLA)
    ENTv = "<. q , <. a , <. b , r >. >. >."
    exE = p.st("opex", [], "%s e. _V" % ENTv)
    CV = "k"
    cq3 = Ctx(p, (c.t, ("q e. _om", "a e. KEx", "b e. KEx")))
    cq = Ctx(p, (cq3.t, "r e. KEx"))
    G = GOAL2("a", "b", "r")
    ci = Ctx(p, (cq.t, "%s e. %s" % (ENTv, XI2M)))
    EJ = lambda j: "<. M , <. %s , <. %s , %s >. >. >." % (RLj(j), RHj(j), RYj(j))
    MP = XI2M[4:]
    el = p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ENTv, ENTv, XI2M, Mm, ENTv, EJ("j")))
    el2 = p.st("ax-mp", [exE, el], "( %s e. %s <-> E. j e. %s %s = %s )" % (ENTv, XI2M, Mm, ENTv, EJ("j")))
    cv = p.st("cbvrexvw", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ENTv, EJ("j"), ENTv, EJ(CV)))], "( E. j e. %s %s = %s <-> E. %s e. %s %s = %s )" % (Mm, ENTv, EJ("j"), CV, Mm, ENTv, EJ(CV)))
    ex = ci.st("sylib", [ci.st("sylib", [ci.get("%s e. %s" % (ENTv, XI2M)), el2], "E. j e. %s %s = %s" % (Mm, ENTv, EJ("j"))), cv], "E. %s e. %s %s = %s" % (CV, Mm, ENTv, EJ(CV)))
    cm = Ctx(p, (ci.t, "%s e. %s" % (CV, Mm)))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENTv, EJ(CV))))
    eqs = ent_eq(p, ce, ce.get("%s = %s" % (ENTv, EJ(CV))), ["q", "a", "b", "r"], ["M", RLj(CV), RHj(CV), RYj(CV)])
    assert KMINDL(CV) == GOAL2(RLj(CV), RHj(CV), RYj(CV))
    hl = rsp_at(p, ce, "j", CV, Mm, KMINDL, ce.get(KMINDLA), ce.get("%s e. %s" % (CV, Mm)))
    g = subst_goal(p, ce, hl, GOAL2, ["a", "b", "r"], [RLj(CV), RHj(CV), RYj(CV)], eqs[1:])
    gi = ci.st("mpd", [ex, p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENTv, EJ(CV), G))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (ci.H, CV, Mm, ENTv, EJ(CV), G))], G)
    lab = p.st("ex", [gi], "( %s -> ( %s e. %s -> %s ) )" % (cq.H, ENTv, XI2M, G))
    r1 = p.st("ralrimiva", [lab], "( %s -> A. r e. KEx ( %s e. %s -> %s ) )" % (cq3.H, ENTv, XI2M, G))
    p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, SEMXU2M))
    p.done()


KMINDMR_H = tinst(KMINDR_H, {"Y": Y_})


def gen_kmindmodr():
    p = P("kmindmodr", "Under the semantic hypotheses of a mutual block, an assignment that agrees with a model of ` E ` on its names and gives the formers, the constructors and the "
          "recursors of the block their values is a model of ` E ` extended by the block's constants and iota rules.")
    c = Ctx(p, KMINDMR_H)
    mY = {"Y": Y_}
    ki = p.st("kmindir", [], "( %s -> %s )" % (c.H, KMINDIA))
    kc = p.st("kmindcr", [], "( %s -> %s )" % (c.H, KMINDCA))
    kr = p.st("kmindrr", [], "( %s -> %s )" % (c.H, KMINDRA))
    kl = p.st("kmindlr", [], "( %s -> %s )" % (c.H, KMINDLA))
    H3 = "( %s /\\ %s /\\ %s )" % (KMINDIA, KMINDCA, KMINDRA)
    sx1 = c.st("syl", [c.st("3jca", [ki, kc, kr], H3), p.st("kmindx1r", [], "( %s -> %s )" % (H3, SEMXU1M))], SEMXU1M)
    sx2 = c.st("syl", [kl, p.st("kmindx2r", [], "( %s -> %s )" % (KMINDLA, SEMXU2M))], SEMXU2M)
    AGRd = "A. o e. %s ( T ` o ) = ( U ` o )" % Y_
    assert k20b.KMODAGR_H[1][1] == AGRd
    ua = kasm.apply(p, c, "kmodagr", k20b.KMODAGR_H, "U KMod E", {})
    nV = p.st("dmex", [p.st("fvex", [], "( 1st ` D ) e. _V")], "%s e. _V" % NF)
    mV = p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` D ) ) e. _V")], "%s e. _V" % Mm)
    rn = lambda X, dV: p.st("rnex", [p.st("mptex", [dV], "%s e. _V" % X[4:])], "%s e. _V" % X)
    U2 = "( %s u. %s )" % (XIF, XIC)
    u2V = p.st("unex", [rn(XIF, nV), rn(XIC, mV)], "%s e. _V" % U2)
    x1V = p.st("unex", [u2V, rn(XIR, nV)], "%s e. _V" % XI1M)
    x2V = rn(XI2M, mV)
    EX1u = tsub(k20b.EX1, {"X": XI1M})
    H1 = tinst((("T KMod E", "X e. _V"), k20b.SEMX1), {"T": "U", "X": XI1M})
    k1 = kasm.apply(p, c, "kmodx1", H1, "U KMod %s" % EX1u, {"U KMod E": ua, "%s e. _V" % XI1M: c.st("a1i", [x1V], "%s e. _V" % XI1M), SEMXU1M: sx1})
    H2 = tinst((("T KMod E", "X e. _V"), k20b.SEMX2), {"T": "U", "E": EX1u, "X": XI2M})
    EX2u = tinst(k20b.EX2, {"E": EX1u, "X": XI2M})
    k2 = kasm.apply(p, c, "kmodx2", H2, "U KMod %s" % EX2u, {"U KMod %s" % EX1u: k1, "%s e. _V" % XI2M: c.st("a1i", [x2V], "%s e. _V" % XI2M), SEMXU2M: sx2})
    A1 = "( ( 1st ` E ) u. %s )" % XI1M
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = p.st("fvex", [], "( 2nd ` E ) e. _V")
    o1 = c.st("a1i", [p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EX1u, A1))], "( 1st ` %s ) = %s" % (EX1u, A1))
    o2 = c.st("a1i", [p.st("op2nd", [a1V, b1V], "( 2nd ` %s ) = ( 2nd ` E )" % EX1u)], "( 2nd ` %s ) = ( 2nd ` E )" % EX1u)
    st = "U KMod %s" % EX2u
    r1, st = rw(p, c, k2, st, o1, "( 1st ` %s )" % EX1u, A1)
    r2, st = rw(p, c, r1, st, o2, "( 2nd ` %s )" % EX1u, "( 2nd ` E )")
    assert st == "U KMod %s" % EXTM, st
    p.done()


if __name__ == "__main__":
    gen_kmindir()
    gen_kmindcr()
    gen_kmindrr()
    gen_kmindlr()
    gen_kmindx1r()
    gen_kmindx2r()
    gen_kmindmodr()
    open("k48a.msrc", "w").write("\n".join(kh.L) + "\n")
