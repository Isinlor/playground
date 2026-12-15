#!/usr/bin/env python3
"""Step 4a (k20, third part): the model of an environment extended by a
declaration.  Under the hypotheses of the typing lemmas, for all level
valuations, an assignment U that agrees with a model T of E on E's names
and gives the type former, the constructors and the recursor their values
is a model of E with the declaration's entries and iota rules: the type
former's entry ( kindi ), the constructors' ( kindc ), the recursor's
( kindr ), the rules ( kindl ), and kindmod .  Writes k20c.msrc."""
import kh
from kh import P, D1, D2, D3, IV, VS
from kind import Ctx, tstr, CL
from k13b import KPS, trep, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM
from k16b import HD_t, GC, GCo, Cs, Fs, Ks, Bs, Pp, Qq, Mm, As, Is, NN, USp
from k16c import KIl
from k15b import R0
import k15c as VI_
import k15d as VC_
import k16d as VR_
from k18b import CLH, vx, KCLRT_H
import k18d
import k20b
from k19a import NM, NMv, PM, knmtel_at, NTELR
from kasm import tsub, tinst, leaves, build, missing, apply

Y_ = "dom ( 1st ` E )"
ZS = "e'"          # the level valuation, quantified
GS = "g'"          # the tail, quantified
SEMHd = tinst(VR_.SEMH, {"Y": Y_})
UIV, KVCALL = SEMHd[0][0], SEMHd[0][1]
AGRd, NMAd = SEMHd[1][1], SEMHd[1][2]
NMJd, UNIFd, HLEs = SEMHd[2][0], SEMHd[2][1], SEMHd[2][2]
URd = "( U ` R ) = ( KVr ` <. D , <. T , U >. >. )"
SHI = VI_.G2b[2]
G3 = VI_.G3
UBs = VI_.G4
# per constructor shapes, with the canonical argument family
GJ = lambda j: "( c' e. _om |-> ( %s KAg ( KSb ` <. %s , suc c' >. ) ) )" % (Bs(j), NN)
SPNj = lambda j: tsub(VC_.KVC_H[2][0][1][1], {"J": j})
SPHj = lambda j: tsub(VC_.KVC_H[2][0][1][2], {"J": j})
SHPj = lambda j: tsub(VC_.SHP, {"J": j})
SHJ = "A. j e. %s ( %s /\\ %s /\\ %s )" % (Mm, SPNj("j"), SPHj("j"), SHPj("j"))
NMCj = lambda j: tsub(VC_.NMC, {"J": j, "Y": Y_})
NMGj = lambda j: tsub(VC_.NMG, {"J": j, "Y": Y_, "G": GJ(j)})
NMCG = "A. j e. %s ( %s /\\ %s )" % (Mm, NMCj("j"), NMGj("j"))
GKXj = lambda j: tsub(VC_.GKX, {"J": j, "G": GJ(j)})
TYPXj = lambda j, s: tsub(VC_.TYPX, {"J": j, "G": GJ(j), "S": s})
SEMB = lambda z: "( %s /\\ %s /\\ A. j e. %s ( %s /\\ %s ) )" % (tsub(UBs, {"S": z}), tsub(HLEs, {"S": z}), Mm, GKXj("j"), TYPXj("j", z))
SEMS = "A. l' e. %s %s" % (D1, SEMB("l'"))
KIND_H = (("T KMod E", "E e. KScp", ("U e. %s" % D3, "%s e. %s" % (Y_, PM))),
          ((HD_t[0], GC, "R e. _om"), (SHI, G3, SHJ), CLH),
          ((AGRd, (UIV, KVCALL), URd), (NMAd, NMJd, UNIFd), (NMCG, SEMS)))


def tD_of(p, c):
    return c.st("syl", [c.get("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)


def nm_as(p, c):
    """( H -> NM(As, Y) ) from the names of the binder domains and the sort at the end"""
    g = c.get
    sA, sP, sQ = g("%s e. KEx" % As), g("%s e. _om" % Pp), g("%s e. _om" % Qq)
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    yP = g("%s e. %s" % (Y_, PM))
    tel = knmtel_at(p, c, As, sA, NN, nn, g(KPS(As, NN)), Y_, yP)
    na = c.st("sylib", [g(NMAd), p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( %s <-> %s ) )" % (NM(DM(As, "k"), Y_), NM(DM(As, "o"), Y_)))],
                                                "( %s <-> A. o e. %s %s )" % (NMAd, NN, NM(DM(As, "o"), Y_)))], "A. o e. %s %s" % (NN, NM(DM(As, "o"), Y_)))
    sh = g(SHI[0])
    SRT = SHI[0].split(" = ", 1)[1]
    ns = c.st("syl", [yP, p.st("knmsv", [p.st("fvex", [], "%s e. _V" % VI_.uu)], "( %s e. %s -> %s = 1o )" % (Y_, PM, NMv(SRT, Y_)))], NM(SRT, Y_))
    nb = c.st("mpbird", [ns, c.st("eqeq1d", [c.st("fveq1d", [c.st("fveq2d", [sh], "( KNm ` %s ) = ( KNm ` %s )" % (BD(As, NN), SRT))], "%s = %s" % (NMv(BD(As, NN), Y_), NMv(SRT, Y_)))],
                                                 "( %s <-> %s )" % (NM(BD(As, NN), Y_), NM(SRT, Y_)))], NM(BD(As, NN), Y_))
    return c.st("mpbird", [c.st("jca", [na, nb], NTELR(As, Y_, NN)), tel], NM(As, Y_)), nn


def to_tail(p, c, X, Xl, clX, z, zl, g_, gl, ul, vlab, val):
    """from ( H -> val e. KI(X)(<z,<R0,U>>) ) get ( H -> val e. KI(X)(<z,<g,U>>) ) (X closed)"""
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    HY = "( ( %s e. KEx /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ %s )" % (X, z, D1, D3, R0, D2, g_, D2, CL(X, "(/)"))
    h = c.st("3jca", [c.st("3jca", [Xl, zl, ul], "( %s e. KEx /\\ %s e. %s /\\ U e. %s )" % (X, z, D1, D3)), c.st("jca", [r0, gl], "( %s e. %s /\\ %s e. %s )" % (R0, D2, g_, D2)), clX], HY)
    e = c.st("syl", [h, p.st("kdefcl0", [], "( %s -> %s = %s )" % (HY, KIl(X, R0, z, "U"), KIl(X, g_, z, "U")))], "%s = %s" % (KIl(X, R0, z, "U"), KIl(X, g_, z, "U")))
    return c.st("eleqtrd", [vlab, e], "%s e. %s" % (val, KIl(X, g_, z, "U")))


KINDI = "A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s" % (D1, D2, Is, KIl(As, "f", "s", "U"))


def gen_kindi():
    p = P("kindi", "The entry of the type former holds at an assignment that gives it the value of ` KVi ` .")
    c = Ctx(p, KIND_H)
    g = c.get
    tD = tD_of(p, c)
    nA, nn = nm_as(p, c)
    c2 = Ctx(p, (c.t, ("%s e. %s" % (ZS, D1), "%s e. %s" % (GS, D2))))
    L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
    zl, gl = c2.get("%s e. %s" % (ZS, D1)), c2.get("%s e. %s" % (GS, D2))
    sem = rsp_at(p, c2, "l'", ZS, D1, SEMB, c2.get(SEMS), zl)
    ub = c2.st("simp1d", [sem], tsub(UBs, {"S": ZS}))
    H_vi = tinst(VI_.KVI_H, {"S": ZS})
    CVI = "( ( KVi ` <. D , T >. ) ` %s ) e. %s" % (ZS, KIl(As, R0, ZS, "T"))
    vi = apply(p, c2, "kvityp", H_vi, CVI, {"T e. %s" % D3: L(tD, "T e. %s" % D3), tsub(UBs, {"S": ZS}): ub})
    ui = c2.st("fveq1d", [c2.get(UIV)], "( ( U ` %s ) ` %s ) = ( ( KVi ` <. D , T >. ) ` %s )" % (Is, ZS, ZS))
    v1 = c2.st("eqeltrd", [ui, vi], "( ( U ` %s ) ` %s ) e. %s" % (Is, ZS, KIl(As, R0, ZS, "T")))
    r0 = c2.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    sA, yP, uD = c2.get("%s e. KEx" % As), c2.get("%s e. %s" % (Y_, PM)), c2.get("U e. %s" % D3)
    KM = "( ( ( %s e. KEx /\\ %s e. %s /\\ %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) ) -> %s = %s )" % (
        As, Y_, PM, NM(As, Y_), ZS, D1, R0, D2, D3, D3, AGRd, KIl(As, R0, ZS, "T"), KIl(As, R0, ZS, "U"))
    km = c2.st("syl3anc", [c2.st("3jca", [sA, yP, L(nA, NM(As, Y_))], "( %s e. KEx /\\ %s e. %s /\\ %s )" % (As, Y_, PM, NM(As, Y_))), c2.st("jca", [zl, r0], "( %s e. %s /\\ %s e. %s )" % (ZS, D1, R0, D2)),
                           c2.st("jca", [c2.st("jca", [L(tD, "T e. %s" % D3), uD], "( T e. %s /\\ U e. %s )" % (D3, D3)), c2.get(AGRd)], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGRd)), p.st("kinmo", [], KM)],
              "%s = %s" % (KIl(As, R0, ZS, "T"), KIl(As, R0, ZS, "U")))
    v2 = c2.st("eleqtrd", [v1, km], "( ( U ` %s ) ` %s ) e. %s" % (Is, ZS, KIl(As, R0, ZS, "U")))
    v3 = to_tail(p, c2, As, sA, c2.get(CL(As, "(/)")), ZS, zl, GS, gl, uD, v2, "( ( U ` %s ) ` %s )" % (Is, ZS))
    BZ = lambda z, g_: "( ( U ` %s ) ` %s ) e. %s" % (Is, z, KIl(As, g_, z, "U"))
    r = p.st("ralrimivva", [v3], "( %s -> A. %s e. %s A. %s e. %s %s )" % (c.H, ZS, D1, GS, D2, BZ(ZS, GS)))
    cv = p.st("cbvral2vw", [p.st("!cong", [], "( %s = s -> ( %s <-> %s ) )" % (ZS, BZ(ZS, GS), BZ("s", GS))), p.st("!cong", [], "( %s = f -> ( %s <-> %s ) )" % (GS, BZ("s", GS), BZ("s", "f")))],
              "( A. %s e. %s A. %s e. %s %s <-> %s )" % (ZS, D1, GS, D2, BZ(ZS, GS), KINDI))
    c.st("sylib", [r, cv], KINDI)
    p.done()


# ------------------------------------------------------------------ the canonical argument family
GCF = lambda B, N: "( c' e. _om |-> ( %s KAg ( KSb ` <. %s , suc c' >. ) ) )" % (B, N)
SHGg = lambda B, N, G: "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( %s ` k ) )" % (N, N, N, B, G)


def gen_kgsh():
    p = P("kgsh", "The arguments of a spine of length ` N ` listed from the first: the argument ` k ` is the one at position ` o ` from the end when ` o + 1 + k = N ` .")
    G = GCF("B", "N")
    c = Ctx(p, (("N e. _om", ("o e. N", "k e. N")), "( o +o suc k ) = N"))
    nN, oN, kN, e = c.get("N e. _om"), c.get("o e. N"), c.get("k e. N"), c.get("( o +o suc k ) = N")
    ko = c.st("syl2anc", [kN, nN, p.st("elnn", [], "( ( k e. N /\\ N e. _om ) -> k e. _om )")], "k e. _om")
    oo = c.st("syl2anc", [oN, nN, p.st("elnn", [], "( ( o e. N /\\ N e. _om ) -> o e. _om )")], "o e. _om")
    sk = c.st("syl", [ko, p.st("peano2", [], "( k e. _om -> suc k e. _om )")], "suc k e. _om")
    BODY = lambda x: "( B KAg ( KSb ` <. N , suc %s >. ) )" % x
    f = c.st("syl", [ko, p.st("fvmpt", [p.st("!cong", [], "( c' = k -> %s = %s )" % (BODY("c'"), BODY("k"))), p.st("eqid", [], "%s = %s" % (G, G)), p.st("ovex", [], "%s e. _V" % BODY("k"))],
                              "( k e. _om -> ( %s ` k ) = %s )" % (G, BODY("k")))], "( %s ` k ) = %s" % (G, BODY("k")))
    cm = c.st("syl2anc", [oo, sk, p.st("nnacom", [], "( ( o e. _om /\\ suc k e. _om ) -> ( o +o suc k ) = ( suc k +o o ) )")], "( o +o suc k ) = ( suc k +o o )")
    nq = c.st("eqtr3d", [e, cm], "N = ( suc k +o o )")
    k1 = c.st("syl", [nq, p.st("!cong", [], "( N = ( suc k +o o ) -> ( KSb ` <. N , suc k >. ) = ( KSb ` <. ( suc k +o o ) , suc k >. ) )")], "( KSb ` <. N , suc k >. ) = ( KSb ` <. ( suc k +o o ) , suc k >. )")
    k2 = c.st("syl2anc", [sk, oo, p.st("ksbadd", [], "( ( suc k e. _om /\\ o e. _om ) -> ( KSb ` <. ( suc k +o o ) , suc k >. ) = o )")], "( KSb ` <. ( suc k +o o ) , suc k >. ) = o")
    ks = c.st("eqtrd", [k1, k2], "( KSb ` <. N , suc k >. ) = o")
    g1 = c.st("eqtrd", [f, c.st("oveq2d", [ks], "%s = ( B KAg o )" % BODY("k"))], "( %s ` k ) = ( B KAg o )" % G)
    g2 = c.st("eqcomd", [g1], "( B KAg o ) = ( %s ` k )" % G)
    g3 = p.st("ex", [g2], "( ( N e. _om /\\ ( o e. N /\\ k e. N ) ) -> ( ( o +o suc k ) = N -> ( B KAg o ) = ( %s ` k ) ) )" % G)
    p.st("ralrimivva", [g3], "( N e. _om -> %s )" % SHGg("B", "N", G))
    p.done()


KINDC = lambda j: "A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s" % (D1, D2, Ks(j), KIl(Cs(j), "f", "s", "U"))
KINDCA = "A. j e. %s %s" % (Mm, KINDC("j"))
CV = "m'"


def ctor_ctx(p, c, c3, kvc=True):
    """facts at constructor m' (in c3, which has m' e. Mm), then a context c4 with e' (and g' if wanted)"""
    jM = c3.get("%s e. %s" % (CV, Mm))
    gcj = rsp_at(p, c3, "j'", CV, Mm, GCo, c3.get(GC), jM)
    g1 = c3.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(CV), Fs(CV)))
    g2 = c3.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(CV), KPS(Cs(CV), "( %s +o %s )" % (Pp, Fs(CV))), "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (Qq, Bs(CV))))
    f = {}
    f["%s e. KEx" % Cs(CV)] = c3.st("simpld", [g1], "%s e. KEx" % Cs(CV))
    f["%s e. _om" % Fs(CV)] = c3.st("simprd", [g1], "%s e. _om" % Fs(CV))
    f[KPS(Cs(CV), "( %s +o %s )" % (Pp, Fs(CV)))] = c3.st("simp2d", [g2], KPS(Cs(CV), "( %s +o %s )" % (Pp, Fs(CV))))
    S3 = "( %s /\\ %s /\\ %s )" % (SPNj(CV), SPHj(CV), SHPj(CV))
    shj = rsp_at(p, c3, "j", CV, Mm, lambda j: "( %s /\\ %s /\\ %s )" % (SPNj(j), SPHj(j), SHPj(j)), c3.get(SHJ), jM)
    f[SPNj(CV)], f[SPHj(CV)], f[SHPj(CV)] = c3.st("simp1d", [shj], SPNj(CV)), c3.st("simp2d", [shj], SPHj(CV)), c3.st("simp3d", [shj], SHPj(CV))
    ncg = rsp_at(p, c3, "j", CV, Mm, lambda j: "( %s /\\ %s )" % (NMCj(j), NMGj(j)), c3.get(NMCG), jM)
    f[NMCj(CV)], f[NMGj(CV)] = c3.st("simpld", [ncg], NMCj(CV)), c3.st("simprd", [ncg], NMGj(CV))
    f[CL(Cs(CV), "(/)")] = rsp_at(p, c3, "j'", CV, Mm, lambda j: CL(Cs(j), "(/)"), c3.get(CLH[1]), jM)
    if kvc:
        f["kvc"] = rsp_at(p, c3, "j", CV, Mm, lambda j: "( U ` %s ) = ( KVc ` <. D , <. %s , U >. >. )" % (Ks(j), j), c3.get(KVCALL), jM)
    nn = c3.st("syl2anc", [c3.get("%s e. _om" % Pp), c3.get("%s e. _om" % Qq), p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    GG = GJ(CV)
    assert GG == GCF(Bs(CV), NN)
    f[SHGg(Bs(CV), NN, GG)] = c3.st("syl", [nn, p.st("kgsh", [], "( %s e. _om -> %s )" % (NN, SHGg(Bs(CV), NN, GG)))], SHGg(Bs(CV), NN, GG))
    f["%s e. _V" % GG] = c3.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % GG)], "%s e. _V" % GG)
    f["%s e. %s" % (CV, Mm)] = jM
    return f


def lev_ctx(p, c, c3, f3, with_g, tD=None):
    """context c4 = c3 with e' (and g'); facts lifted, plus the semantic hypotheses at e' and m'"""
    c4 = Ctx(p, (c3.t, ("%s e. %s" % (ZS, D1), "%s e. %s" % (GS, D2)) if with_g else "%s e. %s" % (ZS, D1)))
    L4 = lambda lab, st: up(p, lab, st, [c3.H, c4.H])
    f = {k: (L4(v, k) if k != "kvc" else v) for k, v in f3.items()}
    zl = c4.get("%s e. %s" % (ZS, D1))
    sem = rsp_at(p, c4, "l'", ZS, D1, SEMB, c4.get(SEMS), zl)
    semj = rsp_at(p, c4, "j", CV, Mm, lambda j: "( %s /\\ %s )" % (GKXj(j), TYPXj(j, ZS)), c4.st("simp3d", [sem], "A. j e. %s ( %s /\\ %s )" % (Mm, GKXj("j"), TYPXj("j", ZS))), f["%s e. %s" % (CV, Mm)])
    f[GKXj(CV)], f[TYPXj(CV, ZS)] = c4.st("simpld", [semj], GKXj(CV)), c4.st("simprd", [semj], TYPXj(CV, ZS))
    f[tsub(HLEs, {"S": ZS})] = c4.st("simp2d", [sem], tsub(HLEs, {"S": ZS}))
    f[tsub(UBs, {"S": ZS})] = c4.st("simp1d", [sem], tsub(UBs, {"S": ZS}))
    f["T e. %s" % D3] = up(p, tD if tD is not None else tD_of(p, c), "T e. %s" % D3, [c.H, c3.H, c4.H])
    return c4, L4, f


def fin_sf(p, c3, c4, v2, BZ, target):
    """from ( c4.H -> BZ(e', g') ) with c4 = c3 + (e', g') get ( c3.H -> target ) where target is BZ over s, f"""
    r = p.st("ralrimivva", [v2], "( %s -> A. %s e. %s A. %s e. %s %s )" % (c3.H, ZS, D1, GS, D2, BZ(ZS, GS)))
    cv = p.st("cbvral2vw", [p.st("!cong", [], "( %s = s -> ( %s <-> %s ) )" % (ZS, BZ(ZS, GS), BZ("s", GS))), p.st("!cong", [], "( %s = f -> ( %s <-> %s ) )" % (GS, BZ("s", GS), BZ("s", "f")))],
              "( A. %s e. %s A. %s e. %s %s <-> %s )" % (ZS, D1, GS, D2, BZ(ZS, GS), target))
    return c3.st("sylib", [r, cv], target)


def gen_kindc():
    p = P("kindc", "The entries of the constructors hold at an assignment that gives them the values of ` KVc ` .")
    c = Ctx(p, KIND_H)

    def prove(c3):
        f3 = ctor_ctx(p, c, c3)
        c4, L4, f = lev_ctx(p, c, c3, f3, True)
        GG = GJ(CV)
        H_vc = tinst(VC_.KVC_H, {"S": ZS, "J": CV, "G": GG, "Y": Y_})
        CVC = "( ( KVc ` <. D , <. %s , U >. >. ) ` %s ) e. %s" % (CV, ZS, KIl(Cs(CV), R0, ZS, "U"))
        vc = apply(p, c4, "kvctyp", H_vc, CVC, f)
        ue = c4.st("fveq1d", [L4(f3["kvc"], "( U ` %s ) = ( KVc ` <. D , <. %s , U >. >. )" % (Ks(CV), CV))], "( ( U ` %s ) ` %s ) = ( ( KVc ` <. D , <. %s , U >. >. ) ` %s )" % (Ks(CV), ZS, CV, ZS))
        v1 = c4.st("eqeltrd", [ue, vc], "( ( U ` %s ) ` %s ) e. %s" % (Ks(CV), ZS, KIl(Cs(CV), R0, ZS, "U")))
        v2 = to_tail(p, c4, Cs(CV), f["%s e. KEx" % Cs(CV)], f[CL(Cs(CV), "(/)")], ZS, c4.get("%s e. %s" % (ZS, D1)), GS, c4.get("%s e. %s" % (GS, D2)), c4.get("U e. %s" % D3), v1, "( ( U ` %s ) ` %s )" % (Ks(CV), ZS))
        BZ = lambda z, g_: "( ( U ` %s ) ` %s ) e. %s" % (Ks(CV), z, KIl(Cs(CV), g_, z, "U"))
        return fin_sf(p, c3, c4, v2, BZ, KINDC(CV))
    ral_intro(p, c, "j", CV, Mm, KINDC, prove)
    p.done()


IOFsf = lambda j, s_, f_: "( %s = %s /\\ %s e. %s )" % (KIl("( ( R KRl D ) ` %s )" % j, f_, s_, "U"), KIl("( D KRh %s )" % j, f_, s_, "U"), KIl("( ( R KRl D ) ` %s )" % j, f_, s_, "U"), KIl("( D KRy %s )" % j, f_, s_, "U"))
KINDL = lambda j: "A. s e. %s A. f e. %s %s" % (D1, D2, IOFsf(j, "s", "f"))
KINDLA = "A. j e. %s %s" % (Mm, KINDL("j"))


def gen_kindl():
    p = P("kindl", "The iota rules of the declaration hold at an assignment that gives the type former, the constructors and the recursor their values.")
    c = Ctx(p, KIND_H)

    def prove(c3):
        f3 = ctor_ctx(p, c, c3)
        c4, L4, f = lev_ctx(p, c, c3, f3, False)
        GG = GJ(CV)
        # the type former and constructors inside the rules sit at the instantiated levels
        SGe = tsub(VR_.SGp, {"S": ZS})
        SGje = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` %s ) )" % (USp, ZS)
        a = c4.st("syl2anc", [c4.get("%s e. %s" % (ZS, D1)), c4.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, VR_.UL))], "%s e. %s" % (USp, VR_.UL)),
                              p.st("kusucl", [], "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (ZS, D1, USp, VR_.UL, SGje, D1))], "%s e. %s" % (SGje, D1))
        bod = lambda v: "( ( KEv ` ( %s ` %s ) ) ` %s )" % (USp, v, ZS)
        ej = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> %s = %s )" % (bod("j"), bod("j'")))], "%s = %s" % (SGje, SGe))
        sgD = c4.st("eqeltrrd", [c4.st("a1i", [ej], "%s = %s" % (SGje, SGe)), a], "%s e. %s" % (SGe, D1))
        SGh = "( h' e. _om |-> %s )" % bod("h'")
        eh = p.st("cbvmptv", [p.st("!cong", [], "( h' = j' -> %s = %s )" % (bod("h'"), bod("j'")))], "%s = %s" % (SGh, SGe))
        sgH = c4.st("eqeltrd", [c4.st("a1i", [eh], "%s = %s" % (SGh, SGe)), sgD], "%s e. %s" % (SGh, D1))
        sem2 = rsp_at(p, c4, "l'", SGh, D1, SEMB, c4.get(SEMS), sgH)
        semj2 = rsp_at(p, c4, "j", CV, Mm, lambda j: "( %s /\\ %s )" % (GKXj(j), TYPXj(j, SGh)), c4.st("simp3d", [sem2], "A. j e. %s ( %s /\\ %s )" % (Mm, GKXj("j"), TYPXj("j", SGh))), f["%s e. %s" % (CV, Mm)])
        ty, _ = rw(p, c4, c4.st("simprd", [semj2], TYPXj(CV, SGh)), TYPXj(CV, SGh), c4.st("a1i", [eh], "%s = %s" % (SGh, SGe)), SGh, SGe)
        f[TYPXj(CV, SGe)] = ty
        H_io = tinst(k18d.KIOTAT_H, {"S": ZS, "J": CV, "G": GG, "Y": Y_})
        assert tsub(k18d.KIOTAF, {"S": ZS, "J": CV}) == "A. f e. %s %s" % (D2, IOFsf(CV, ZS, "f"))
        io = apply(p, c4, "kiotat", H_io, "A. f e. %s %s" % (D2, IOFsf(CV, ZS, "f")), f)
        r = p.st("ralrimiva", [io], "( %s -> A. %s e. %s A. f e. %s %s )" % (c3.H, ZS, D1, D2, IOFsf(CV, ZS, "f")))
        cv = p.st("cbvralvw", [p.st("!cong", [], "( %s = s -> ( A. f e. %s %s <-> A. f e. %s %s ) )" % (ZS, D2, IOFsf(CV, ZS, "f"), D2, IOFsf(CV, "s", "f")))],
                  "( A. %s e. %s A. f e. %s %s <-> %s )" % (ZS, D1, D2, IOFsf(CV, ZS, "f"), KINDL(CV)))
        return c3.st("sylib", [r, cv], KINDL(CV))
    ral_intro(p, c, "j", CV, Mm, KINDL, prove)
    p.done()


KRT = "( KRt ` D )"


def gen_krtex():
    p = P("krtex", "The recursor type of a declaration is an expression.")
    c = Ctx(p, HD_t)
    f = VR_.rt_facts(p, c)
    kr = c.st("syl", [c.get("D e. _V"), p.st("krtp", [], "( D e. _V -> %s = %s )" % (KRT, VR_.RTp))], "%s = %s" % (KRT, VR_.RTp))
    c.st("eqeltrd", [kr, f["rtK"]], "%s e. KEx" % KRT)
    p.done()


KINDR = "A. s e. %s A. f e. %s ( ( U ` R ) ` s ) e. %s" % (D1, D2, KIl(KRT, "f", "s", "U"))


def gen_kindr():
    p = P("kindr", "The entry of the recursor holds at an assignment that gives it the value of ` KVr ` .")
    c = Ctx(p, KIND_H)
    c4 = Ctx(p, (c.t, ("%s e. %s" % (ZS, D1), "%s e. %s" % (GS, D2))))
    zl, gl = c4.get("%s e. %s" % (ZS, D1)), c4.get("%s e. %s" % (GS, D2))
    sem = rsp_at(p, c4, "l'", ZS, D1, SEMB, c4.get(SEMS), zl)
    f = {"T e. %s" % D3: up(p, tD_of(p, c), "T e. %s" % D3, [c.H, c4.H]), tsub(HLEs, {"S": ZS}): c4.st("simp2d", [sem], tsub(HLEs, {"S": ZS}))}
    CVR = "( ( KVr ` <. D , <. T , U >. >. ) ` %s ) e. %s" % (ZS, KIl(KRT, R0, ZS, "U"))
    assert tsub(VR_.KRT, {}) == KRT
    vr = apply(p, c4, "kvrtyp", tinst(VR_.KVRTYP_H, {"S": ZS, "Y": Y_}), CVR, f)
    ue = c4.st("fveq1d", [c4.get(URd)], "( ( U ` R ) ` %s ) = ( ( KVr ` <. D , <. T , U >. >. ) ` %s )" % (ZS, ZS))
    v1 = c4.st("eqeltrd", [ue, vr], "( ( U ` R ) ` %s ) e. %s" % (ZS, KIl(KRT, R0, ZS, "U")))
    rk = apply(p, c4, "krtex", tinst(HD_t, {"S": ZS}), "%s e. KEx" % KRT, f)
    rc = apply(p, c4, "kclrt", tinst(KCLRT_H, {"S": ZS}), CL(KRT, "(/)"), f)
    v2 = to_tail(p, c4, KRT, rk, rc, ZS, zl, GS, gl, c4.get("U e. %s" % D3), v1, "( ( U ` R ) ` %s )" % ZS)
    fin_sf(p, c, c4, v2, lambda z, g_: "( ( U ` R ) ` %s ) e. %s" % (z, KIl(KRT, g_, z, "U")), KINDR)
    p.done()



# ------------------------------------------------------------------ the entries of the declaration
XI1 = "( { <. %s , <. L , %s >. >. , <. R , <. M , %s >. >. } u. ran ( j e. %s |-> <. %s , <. L , %s >. >. ) )" % (Is, As, KRT, Mm, Ks("j"), Cs("j"))
RLj = lambda j: "( ( R KRl D ) ` %s )" % j
XI2 = "ran ( j e. %s |-> <. M , <. %s , <. ( D KRh j ) , ( D KRy j ) >. >. >. )" % (Mm, RLj("j"))
SEMXU1 = tinst(k20b.SEMX1, {"T": "U", "X": XI1})
SEMXU2 = tinst(k20b.SEMX2, {"T": "U", "X": XI2})
GOAL1 = lambda n, y: "A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s" % (D1, D2, n, KIl(y, "f", "s", "U"))
GOAL2 = lambda a, b, r: "A. s e. %s A. f e. %s %s" % (D1, D2, tinst(k20b.MB2(a, b, r), {"T": "U"}))


def ent_eq(p, c, eqlab, xs, ys):
    """from ( H -> <. x1 , <. x2 , ... >. >. = <. y1 , <. y2 , ... >. >. ) (x's setvars) get the labels of xi = yi"""
    out = []
    lhs = lambda t: t[0] if len(t) == 1 else "<. %s , %s >." % (t[0], lhs(t[1:]))
    cur = eqlab
    for i in range(len(xs) - 1):
        L, R = lhs(xs[i:]), lhs(ys[i:])
        rest_x, rest_y = lhs(xs[i + 1:]), lhs(ys[i + 1:])
        vb = p.st("vex", [], "%s e. _V" % xs[i + 1]) if len(xs) - i == 2 else p.st("opex", [], "%s e. _V" % rest_x)
        both = c.st("sylib", [cur, p.st("opth", [p.st("vex", [], "%s e. _V" % xs[i]), vb], "( %s = %s <-> ( %s = %s /\\ %s = %s ) )" % (L, R, xs[i], ys[i], rest_x, rest_y))],
                    "( %s = %s /\\ %s = %s )" % (xs[i], ys[i], rest_x, rest_y))
        out.append(c.st("simpld", [both], "%s = %s" % (xs[i], ys[i])))
        cur = c.st("simprd", [both], "%s = %s" % (rest_x, rest_y))
    out.append(cur)
    return out


def subst_goal(p, c, have, goal_fn, args, vals, eqs):
    """from ( H -> goal_fn(vals) ) and ( H -> args_i = vals_i ) get ( H -> goal_fn(args) )"""
    cur = list(vals)
    lab = have
    for i in reversed(range(len(args))):
        new = list(cur)
        new[i] = args[i]
        cg = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (args[i], vals[i], goal_fn(*new), goal_fn(*cur)))
        lab = c.st("mpbird", [lab, c.st("syl", [eqs[i], cg], "( %s <-> %s )" % (goal_fn(*new), goal_fn(*cur)))], goal_fn(*new))
        cur = new
    return lab


def gen_kindx1():
    p = P("kindx1", "The constant entries of a declaration hold in a model of the entries of the type former, the constructors and the recursor.")
    c = Ctx(p, (KINDI, KINDCA, KINDR))
    ENTv = "<. p , <. q , r >. >."
    exE = p.st("opex", [], "%s e. _V" % ENTv)

    def prove(cq):
        ci = Ctx(p, (cq.t, "%s e. %s" % (ENTv, XI1)))
        L = lambda lab, st: up(p, lab, st, [c.H, cq.H, ci.H])
        PR = "{ <. %s , <. L , %s >. >. , <. R , <. M , %s >. >. }" % (Is, As, KRT)
        RN = "ran ( j e. %s |-> <. %s , <. L , %s >. >. )" % (Mm, Ks("j"), Cs("j"))
        G = GOAL1("p", "r")
        un = ci.st("sylib", [ci.get("%s e. %s" % (ENTv, XI1)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENTv, XI1, ENTv, PR, ENTv, RN))], "( %s e. %s \\/ %s e. %s )" % (ENTv, PR, ENTv, RN))
        # the pair
        cp = Ctx(p, (ci.t, "%s e. %s" % (ENTv, PR)))
        E1, E2 = "<. %s , <. L , %s >. >." % (Is, As), "<. R , <. M , %s >. >." % KRT
        pr = cp.st("sylib", [cp.get("%s e. %s" % (ENTv, PR)), p.st("elpr", [exE], "( %s e. %s <-> ( %s = %s \\/ %s = %s ) )" % (ENTv, PR, ENTv, E1, ENTv, E2))], "( %s = %s \\/ %s = %s )" % (ENTv, E1, ENTv, E2))
        cases = []
        for (Ei, n, LL, y, hyp) in ((E1, Is, "L", As, KINDI), (E2, "R", "M", KRT, KINDR)):
            ce = Ctx(p, (cp.t, "%s = %s" % (ENTv, Ei)))
            eqs = ent_eq(p, ce, ce.get("%s = %s" % (ENTv, Ei)), ["p", "q", "r"], [n, LL, y])
            g = subst_goal(p, ce, ce.get(hyp), GOAL1, ["p", "r"], [n, y], [eqs[0], eqs[2]])
            cases.append(p.st("ex", [g], "( %s -> ( %s = %s -> %s ) )" % (cp.H, ENTv, Ei, G)))
        gp = p.st("mpjaod", [cases[0], cases[1], pr], "( %s -> %s )" % (cp.H, G))
        # the constructors
        cr = Ctx(p, (ci.t, "%s e. %s" % (ENTv, RN)))
        EJ = lambda j: "<. %s , <. L , %s >. >." % (Ks(j), Cs(j))
        el = p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (RN[4:], RN[4:]))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ENTv, ENTv, RN, Mm, ENTv, EJ("j")))
        el2 = p.st("ax-mp", [exE, el], "( %s e. %s <-> E. j e. %s %s = %s )" % (ENTv, RN, Mm, ENTv, EJ("j")))
        cv = p.st("cbvrexvw", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ENTv, EJ("j"), ENTv, EJ(CV)))], "( E. j e. %s %s = %s <-> E. %s e. %s %s = %s )" % (Mm, ENTv, EJ("j"), CV, Mm, ENTv, EJ(CV)))
        ex = cr.st("sylib", [cr.st("sylib", [cr.get("%s e. %s" % (ENTv, RN)), el2], "E. j e. %s %s = %s" % (Mm, ENTv, EJ("j"))), cv], "E. %s e. %s %s = %s" % (CV, Mm, ENTv, EJ(CV)))
        cm = Ctx(p, (cr.t, "%s e. %s" % (CV, Mm)))
        ce = Ctx(p, (cm.t, "%s = %s" % (ENTv, EJ(CV))))
        eqs = ent_eq(p, ce, ce.get("%s = %s" % (ENTv, EJ(CV))), ["p", "q", "r"], [Ks(CV), "L", Cs(CV)])
        hc = rsp_at(p, ce, "j", CV, Mm, KINDC, ce.get(KINDCA), ce.get("%s e. %s" % (CV, Mm)))
        g = subst_goal(p, ce, hc, GOAL1, ["p", "r"], [Ks(CV), Cs(CV)], [eqs[0], eqs[2]])
        gr = cr.st("mpd", [ex, p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENTv, EJ(CV), G))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cr.H, CV, Mm, ENTv, EJ(CV), G))], G)
        gi = ci.st("mpjaod", [p.st("ex", [gp], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENTv, PR, G)), p.st("ex", [gr], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENTv, RN, G)), un], G)
        return p.st("ex", [gi], "( %s -> ( %s e. %s -> %s ) )" % (cq.H, ENTv, XI1, G))
    cq = Ctx(p, (c.t, ("p e. _om", "q e. _om", "r e. KEx")))
    lab = prove(cq)
    BODY = "( %s e. %s -> %s )" % (ENTv, XI1, GOAL1("p", "r"))
    r = p.st("ralrimivvva", [lab], "( %s -> A. p e. _om A. q e. _om A. r e. KEx %s )" % (c.H, BODY))
    assert "( %s -> A. p e. _om A. q e. _om A. r e. KEx %s )" % (c.H, BODY) == "( %s -> %s )" % (c.H, SEMXU1)
    p.done()



def gen_kindx2():
    p = P("kindx2", "The iota rules of a declaration, as definitional equalities, hold in a model of them.")
    c = Ctx(p, KINDLA)
    ENTv = "<. q , <. a , <. b , r >. >. >."
    exE = p.st("opex", [], "%s e. _V" % ENTv)
    cq3 = Ctx(p, (c.t, ("q e. _om", "a e. KEx", "b e. KEx")))
    cq = Ctx(p, (cq3.t, "r e. KEx"))
    G = GOAL2("a", "b", "r")
    ci = Ctx(p, (cq.t, "%s e. %s" % (ENTv, XI2)))
    EJ = lambda j: "<. M , <. %s , <. ( D KRh %s ) , ( D KRy %s ) >. >. >." % (RLj(j), j, j)
    MP = XI2[4:]
    el = p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ENTv, ENTv, XI2, Mm, ENTv, EJ("j")))
    el2 = p.st("ax-mp", [exE, el], "( %s e. %s <-> E. j e. %s %s = %s )" % (ENTv, XI2, Mm, ENTv, EJ("j")))
    cv = p.st("cbvrexvw", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ENTv, EJ("j"), ENTv, EJ(CV)))], "( E. j e. %s %s = %s <-> E. %s e. %s %s = %s )" % (Mm, ENTv, EJ("j"), CV, Mm, ENTv, EJ(CV)))
    ex = ci.st("sylib", [ci.st("sylib", [ci.get("%s e. %s" % (ENTv, XI2)), el2], "E. j e. %s %s = %s" % (Mm, ENTv, EJ("j"))), cv], "E. %s e. %s %s = %s" % (CV, Mm, ENTv, EJ(CV)))
    cm = Ctx(p, (ci.t, "%s e. %s" % (CV, Mm)))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENTv, EJ(CV))))
    eqs = ent_eq(p, ce, ce.get("%s = %s" % (ENTv, EJ(CV))), ["q", "a", "b", "r"], ["M", RLj(CV), "( D KRh %s )" % CV, "( D KRy %s )" % CV])
    assert KINDL(CV) == GOAL2(RLj(CV), "( D KRh %s )" % CV, "( D KRy %s )" % CV)
    hl = rsp_at(p, ce, "j", CV, Mm, KINDL, ce.get(KINDLA), ce.get("%s e. %s" % (CV, Mm)))
    g = subst_goal(p, ce, hl, GOAL2, ["a", "b", "r"], [RLj(CV), "( D KRh %s )" % CV, "( D KRy %s )" % CV], eqs[1:])
    gi = ci.st("mpd", [ex, p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENTv, EJ(CV), G))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (ci.H, CV, Mm, ENTv, EJ(CV), G))], G)
    lab = p.st("ex", [gi], "( %s -> ( %s e. %s -> %s ) )" % (cq.H, ENTv, XI2, G))
    BODY = "( %s e. %s -> %s )" % (ENTv, XI2, G)
    r1 = p.st("ralrimiva", [lab], "( %s -> A. r e. KEx %s )" % (cq3.H, BODY))
    r2 = p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, SEMXU2))
    p.done()



EXT = "<. ( ( 1st ` E ) u. %s ) , ( ( 2nd ` E ) u. %s ) >." % (XI1, XI2)


def gen_kindmod():
    p = P("kindmod", "Under the semantic hypotheses, an assignment that agrees with a model of ` E ` on its names and gives the type former, the constructors and the recursor of a declaration their values is a model of ` E ` extended by the declaration's constants and iota rules.")
    c = Ctx(p, KIND_H)
    ki = p.st("kindi", [], "( %s -> %s )" % (c.H, KINDI))
    kc = p.st("kindc", [], "( %s -> %s )" % (c.H, KINDCA))
    kr = p.st("kindr", [], "( %s -> %s )" % (c.H, KINDR))
    kl = p.st("kindl", [], "( %s -> %s )" % (c.H, KINDLA))
    H3 = "( %s /\\ %s /\\ %s )" % (KINDI, KINDCA, KINDR)
    sx1 = c.st("syl", [c.st("3jca", [ki, kc, kr], H3), p.st("kindx1", [], "( %s -> %s )" % (H3, SEMXU1))], SEMXU1)
    sx2 = c.st("syl", [kl, p.st("kindx2", [], "( %s -> %s )" % (KINDLA, SEMXU2))], SEMXU2)
    assert k20b.KMODAGR_H[1][1] == AGRd
    ua = apply(p, c, "kmodagr", k20b.KMODAGR_H, "U KMod E", {})
    MP1 = "( j e. %s |-> <. %s , <. L , %s >. >. )" % (Mm, Ks("j"), Cs("j"))
    mV = p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) e. _V")], "%s e. _V" % Mm)
    PR = "{ <. %s , <. L , %s >. >. , <. R , <. M , %s >. >. }" % (Is, As, KRT)
    x1V = p.st("unex", [p.st("prex", [], "%s e. _V" % PR), p.st("rnex", [p.st("mptex", [mV], "%s e. _V" % MP1)], "ran %s e. _V" % MP1)], "%s e. _V" % XI1)
    x2V = p.st("rnex", [p.st("mptex", [mV], "%s e. _V" % XI2[4:])], "%s e. _V" % XI2)
    EX1u = tsub(k20b.EX1, {"X": XI1})
    H1 = tinst((("T KMod E", "X e. _V"), k20b.SEMX1), {"T": "U", "X": XI1})
    k1 = apply(p, c, "kmodx1", H1, "U KMod %s" % EX1u, {"U KMod E": ua, "%s e. _V" % XI1: c.st("a1i", [x1V], "%s e. _V" % XI1), SEMXU1: sx1})
    H2 = tinst((("T KMod E", "X e. _V"), k20b.SEMX2), {"T": "U", "E": EX1u, "X": XI2})
    EX2u = tinst(k20b.EX2, {"E": EX1u, "X": XI2})
    k2 = apply(p, c, "kmodx2", H2, "U KMod %s" % EX2u, {"U KMod %s" % EX1u: k1, "%s e. _V" % XI2: c.st("a1i", [x2V], "%s e. _V" % XI2), SEMXU2: sx2})
    A1 = "( ( 1st ` E ) u. %s )" % XI1
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = p.st("fvex", [], "( 2nd ` E ) e. _V")
    o1 = c.st("a1i", [p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EX1u, A1))], "( 1st ` %s ) = %s" % (EX1u, A1))
    o2 = c.st("a1i", [p.st("op2nd", [a1V, b1V], "( 2nd ` %s ) = ( 2nd ` E )" % EX1u)], "( 2nd ` %s ) = ( 2nd ` E )" % EX1u)
    st = "U KMod %s" % EX2u
    r1, st = rw(p, c, k2, st, o1, "( 1st ` %s )" % EX1u, A1)
    r2, st = rw(p, c, r1, st, o2, "( 2nd ` %s )" % EX1u, "( 2nd ` E )")
    assert st == "U KMod %s" % EXT, st
    p.done()


if __name__ == "__main__":
    gen_kindi()
    gen_kgsh()
    gen_kindc()
    gen_kindl()
    gen_krtex()
    gen_kindr()
    gen_kindx1()
    gen_kindx2()
    gen_kindmod()
    open("k20c.msrc", "w").write("\n".join(kh.L) + "\n")
