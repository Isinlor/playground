#!/usr/bin/env python3
"""v2 (k101, first part): the semantic hypotheses of the conversion at a
former with a Step 4b container, from the container's admissibility.

kgenu: at a declaration with recursive fields that passes ` ADMR ` in a
scoped environment with a model ` T ` , at a level valuation ` S ` and an
assignment ` U ` that agrees with ` T ` on the environment's names and gives
the former its value (k36b's ` KLSJA_H ` ): at every constructor and every
parameter valuation reached at ` T ` , the blanking leaves of the
non-recursive fields ( ` SNR ` ) and the recursive fields' domains at
` KUt ` containing ` (/) ` ( ` SRC ` , both from klsjall ) and lying in
` 1o ` ( khr0 ); the parameter valuation is moved from ` T ` to ` U `
( kxtnm ) and from the former's binders to the constructor's ( kxtdm ).

kgensw: the same at every level valuation, constructor, parameter
valuation reached at ` T ` and assignment that agrees on the names ` Y `
with a model ` G ` , when ` G ` agrees with ` T ` on the environment's
names and gives the former its value: k100h's general forms of ` SNR ` ,
` SRC ` and ` SR1 ` with the record's witness ` T ` and the old model
` G ` ; and the parameter valuations reached at ` G ` and at ` T ` are the
same.  The leaves of k36b's ` KADM_H ` that ` ADMR ` leaves out are derived
as in k37b's kenvdstep.  Writes k101a.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from kpre import term_end
from k13b import up, KPS, trep
from k13c import ral_intro, rsp_at
from k19a import NM, PM
from k30o import grp
from k30y import pick
from k21a import As, Pp, Qq, NN, Mm, Cs, Fs, DM
from k16b import GC, GCo
from k16d import kxtdm_inst, kps_le_n
import k20c as K20
import k33a
import k35a
import k35c as K35C
import k35e
import k36a
import k36b
import k36c
import k37a
import k100h
del kh.L[:]

YE, EI, UTt, Is = k36a.YE, k36a.EI, k36a.UTt, k36a.Is
XTs = K35C.XTs
Z0 = k36b.Z0
LSJx = k36b.LSJx
YP = "%s e. %s" % (YE, PM)

# ------------------------------------------------------------------ the general forms' bodies
PRE_G, POST_G = k100h.GEN("@@").split("@@")
WT, STT = '( W" ` t1 )', '( S" ` t1 )'
GMAP = {"u1": "U", "l1": "S", "d1": "J", "z1": "Z"}
GBACK = dict((v, k) for k, v in GMAP.items())


def generic(gs):
    """the body of a general form, with the block D , the witness T , the assignment U , the level valuation S ,
    the constructor J and the parameter valuation Z"""
    assert gs.startswith(PRE_G) and gs.endswith(POST_G)
    b = gs[len(PRE_G):len(gs) - len(POST_G)]
    assert not set(b.split()) & {"D", "T", "U", "S", "J", "Z"}, b[:200]
    x = tsub(trep(trep(b, WT, "D"), STT, "T"), GMAP)
    assert not set(x.split()) & {"t1", "u1", "l1", "d1", "z1", 'W"', 'S"'}, x[:200]
    assert trep(trep(tsub(x, GBACK), "T", STT), "D", WT) == b
    return x


BG = [generic(gs) for gs in k100h.GENS]
assert len(BG) == 3
# the domain of the constructors and of the parameter valuations in the general forms
assert PRE_G.endswith("A. l1 e. %s A. d1 e. dom ( 2nd ` ( 2nd ` ( 2nd ` %s ) ) ) A. z1 e. %s A. u1 e. %s ( %s -> " % (
    D1, WT, XTs("( 2nd ` ( 1st ` %s ) )" % WT, "( 1st ` ( 1st ` ( 2nd ` %s ) ) )" % WT, "l1", Z0, STT), D3, k100h.AGU)), PRE_G[-500:]
assert Mm == "dom ( 2nd ` ( 2nd ` ( 2nd ` D ) ) )" and As == "( 2nd ` ( 1st ` D ) )" and Pp == "( 1st ` ( 1st ` ( 2nd ` D ) ) )", (Mm, As, Pp)

# klsjall's leaf at a constructor J and k35e's khr0, at a parameter valuation Z
L0 = LSJx[0]
SN_Z = tsub(k36b.k34d.SNR, {"Z": "Z", "Y": YE})
SR_Z = tsub(k36b.k24f.SRC, {"Z": "Z"})
assert L0 == "A. m e. %s ( %s /\\ %s )" % (XTs(Cs("J"), Pp, "S", Z0, "U"), tsub(SN_Z, {"Z": "m"}), tsub(SR_Z, {"Z": "m"})), L0[:300]
HRM = {"F": EI, "Y": YE}
KHR0S = tsub(k35e.KHR0, HRM)
assert KHR0S == k35e.KHR0 == "A. z e. %s %s" % (XTs(As, Pp, "S", Z0, "U"), k35e.HR0m("z"))
assert not {"h"} & (set(SN_Z.split()) | set(SR_Z.split())) and "i" not in k35e.HR0k("Z", "J").split()
BSN, BSR, BS1 = tsub(SN_Z, {"g": "h"}), tsub(SR_Z, {"g": "h"}), tsub(k35e.HR0k("Z", "J"), {"k": "i"})
assert BG == [BSN, BSR, BS1], [x[:120] for x in BG]

# ------------------------------------------------------------------ kgenu
KGENU_H = k36b.KLSJA_H
_tk = set(tstr(KGENU_H).split()) | set(" ".join(BG).split()) | set(KHR0S.split()) | set(L0.split())
JV, ZV = pick(_tk, 2)
B3 = lambda j, z: "( %s /\\ %s /\\ %s )" % tuple(tsub(b, {"J": j, "Z": z}) for b in BG)
XAT, XAU = XTs(As, Pp, "S", Z0, "T"), XTs(As, Pp, "S", Z0, "U")
KGENU_C = "A. %s e. %s A. %s e. %s %s" % (JV, Mm, ZV, XAT, B3(JV, ZV))
NMAF = tsub(k35e.NMAF, {"Y": YE})
NMAP = "A. k e. %s %s" % (Pp, NM(DM(As, "k"), YE))


def ren_inner(p, c, lab, s, old, new):
    """( c.H -> s' ) from lab : ( c.H -> s ) , s = A. i e. R X with X = A. old e. B C or ( a -> A. old e. B C ) ,
    s' with the inner bound old renamed new"""
    t = s.split()
    assert t[0] == "A." and t[2] == "e." and new not in t
    r1 = term_end(t, 3)
    head, rest = " ".join(t[:r1]), t[r1:]

    def inner(x):
        assert x[:3] == ["A.", old, "e."]
        b = term_end(x, 3)
        B, C = " ".join(x[3:b]), " ".join(x[b:])
        Cn = tsub(C, {old: new})
        eq = p.st("cbvralvw", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (old, new, C, Cn))], "( A. %s e. %s %s <-> A. %s e. %s %s )" % (old, B, C, new, B, Cn))
        return eq, "A. %s e. %s %s" % (old, B, C), "A. %s e. %s %s" % (new, B, Cn)
    if rest[0] == "A.":
        eq, xo, xn = inner(rest)
    else:
        assert rest[0] == "(" and rest[-1] == ")" and term_end(rest, 0) == len(rest)
        k = next(j for j in range(1, len(rest)) if rest[j:j + 3] == ["->", "A.", old])
        ant = " ".join(rest[1:k])
        eq0, xo0, xn0 = inner(rest[k + 1:-1])
        xo, xn = "( %s -> %s )" % (ant, xo0), "( %s -> %s )" % (ant, xn0)
        eq = p.st("imbi2i", [eq0], "( %s <-> %s )" % (xo, xn))
    so, sn = "%s %s" % (head, xo), "%s %s" % (head, xn)
    assert so == s and sn == tsub(s, {old: new})
    return c.st("sylib", [lab, p.st("ralbii", [eq], "( %s <-> %s )" % (so, sn))], sn)


def ren_outer(p, c, lab, s, old, new):
    """( c.H -> s' ) from lab : ( c.H -> s ) , s = A. old e. R X , s' with the bound old renamed new"""
    t = s.split()
    assert t[:3] == ["A.", old, "e."] and new not in t
    r1 = term_end(t, 3)
    R, X = " ".join(t[3:r1]), " ".join(t[r1:])
    assert old not in R.split()
    Xn = tsub(X, {old: new})
    sn = "A. %s e. %s %s" % (new, R, Xn)
    eq = p.st("cbvralvw", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (old, new, X, Xn))], "( %s <-> %s )" % (s, sn))
    return c.st("sylib", [lab, eq], sn)


def pp_facts(p, c, g):
    """( c.H -> P C_ N ) , ( c.H -> KPS ( A , P ) ) , ( c.H -> NM of the parameters' binder types ) , ( c.H -> Z0 e. D2 )"""
    pq = c.st("syl2anc", [g("%s e. _om" % Pp), g("%s e. _om" % Qq), p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN))
    kpAP = kps_le_n(p, c, As, Pp, NN, None, None, pq, g(KPS(As, NN)))
    nmP = c.st("mpd", [g(NMAF), c.st("syl", [pq, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NN, NMAF, NMAP))], "( %s -> %s )" % (NMAF, NMAP))], NMAP)
    z0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2))
    return kpAP, nmP, z0


def xtnm(p, c, s, sl, z0, U, Ul, V, Vl, ag, kpAP, nmP, g):
    """( c.H -> XT ( A , P , s , Z0 , U ) = XT ( A , P , s , Z0 , V ) ) from ag : ( c.H -> A. o e. YE ( U ` o ) = ( V ` o ) )"""
    AG = "A. o e. %s ( %s ` o ) = ( %s ` o )" % (YE, U, V)
    HN = ((("%s e. %s" % (s, D1), "%s e. %s" % (Z0, D2)), ("%s e. %s" % (U, D3), "%s e. %s" % (V, D3))), (("%s e. KEx" % As, "%s e. _om" % Pp, KPS(As, Pp)), (YP, AG, NMAP)))
    return kasm.apply(p, c, "kxtnm", HN, "%s = %s" % (XTs(As, Pp, s, Z0, U), XTs(As, Pp, s, Z0, V)),
                      {"%s e. %s" % (s, D1): sl, "%s e. %s" % (Z0, D2): z0, "%s e. %s" % (U, D3): Ul, "%s e. %s" % (V, D3): Vl, AG: ag, KPS(As, Pp): kpAP, NMAP: nmP,
                       "%s e. KEx" % As: g("%s e. KEx" % As), "%s e. _om" % Pp: g("%s e. _om" % Pp), YP: g(YP)})


G1s = lambda j: "( %s e. KEx /\\ %s e. _om )" % (Cs(j), Fs(j))


def g2s(j):
    x = GCo(j)
    pre = "( %s /\\ " % G1s(j)
    assert x.startswith(pre) and x.endswith(" )")
    return x[len(pre):-2]


def gen_kgenu():
    p = P("kgenu", "At a declaration with recursive fields that passes the admissibility checks in a scoped environment with a model, at a level valuation and an assignment that agrees with the model on the environment's names and gives the type former its value: at every constructor and every parameter valuation reached at the model, the blanking leaves of the non-recursive fields, and the recursive fields' domains at the constant values of the type former contain the empty set and are subsets of ` 1o ` .")
    c = Ctx(p, KGENU_H)
    g = c.get
    kl = kasm.apply(p, c, "klsjall", k36b.KLSJA_H, k36b.KLSJA, {})
    F = k36a.common(p, c)
    f = dict(F)
    f[k36c.AGUU] = k36c.aguu(p, c, F)
    hr = kasm.apply(p, c, "khr0", tinst(k35e.KHR0_H, HRM), KHR0S, f)
    kpAP, nmP, z0 = pp_facts(p, c, g)
    tD = F["T e. %s" % D3]
    xn = xtnm(p, c, "S", g("S e. %s" % D1), z0, "T", tD, "U", g("U e. %s" % D3), g(k36b.AGRU), kpAP, nmP, g)
    CJt = lambda j: grp([tsub(l, {"J": j}) for l in LSJx])

    def pj(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, x: up(p, lab, x, ch2)
        jl = c2.get("%s e. %s" % (JV, Mm))
        gc = rsp_at(p, c2, "j'", JV, Mm, GCo, c2.get(GC), jl)
        g1 = c2.st("simpld", [gc], G1s(JV))
        cK, fF = c2.st("simpld", [g1], "%s e. KEx" % Cs(JV)), c2.st("simprd", [g1], "%s e. _om" % Fs(JV))
        NPF = "( %s +o %s )" % (Pp, Fs(JV))
        kpC = c2.st("simp2d", [c2.st("simprd", [gc], g2s(JV))], KPS(Cs(JV), NPF))
        un = rsp_at(p, c2, "j", JV, Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), c2.get(K20.UNIFd), jl)
        pF = c2.st("syl2anc", [c2.get("%s e. _om" % Pp), fF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs(JV), Pp, NPF))], "%s C_ %s" % (Pp, NPF))
        kpCP = kps_le_n(p, c2, Cs(JV), Pp, NPF, None, None, pF, kpC)
        xq = kxtdm_inst(p, c2, Cs(JV), cK, As, c2.get("%s e. KEx" % As), Pp, c2.get("%s e. _om" % Pp), kpCP, L2(kpAP, KPS(As, Pp)), un, Z0, L2(z0, "%s e. %s" % (Z0, D2)),
                        s="S", sl=c2.get("S e. %s" % D1), t="U", tl=c2.get("U e. %s" % D3))
        XCU = XTs(Cs(JV), Pp, "S", Z0, "U")
        cj = rsp_at(p, c2, k33a.CVJ, JV, Mm, lambda j: k33a.CJ(LSJx, j), L2(kl, k36b.KLSJA), jl)
        parts = k33a.split_tree(p, c2, cj, CJt(JV))
        L0J = tsub(L0, {"J": JV})
        SNm = lambda m: tsub(SN_Z, {"Z": m, "J": JV})
        SRm = lambda m: tsub(SR_Z, {"Z": m, "J": JV})
        assert L0J == "A. m e. %s ( %s /\\ %s )" % (XCU, SNm("m"), SRm("m"))
        l0 = parts[L0J]

        def pz(c3):
            ch3 = ch2 + [c3.H]
            zl = c3.get("%s e. %s" % (ZV, XAT))
            zU = c3.st("eleqtrd", [zl, up(p, xn, "%s = %s" % (XAT, XAU), ch3)], "%s e. %s" % (ZV, XAU))
            zC = c3.st("eleqtrrd", [zU, up(p, xq, "%s = %s" % (XCU, XAU), [c2.H, c3.H])], "%s e. %s" % (ZV, XCU))
            ss = rsp_at(p, c3, "m", ZV, XCU, lambda m: "( %s /\\ %s )" % (SNm(m), SRm(m)), up(p, l0, L0J, [c2.H, c3.H]), zC)
            sn = ren_inner(p, c3, c3.st("simpld", [ss], SNm(ZV)), SNm(ZV), "g", "h")
            sr = ren_inner(p, c3, c3.st("simprd", [ss], SRm(ZV)), SRm(ZV), "g", "h")
            h1 = rsp_at(p, c3, "z", ZV, XAU, k35e.HR0m, up(p, hr, KHR0S, ch3), zU)
            h2 = rsp_at(p, c3, "m", JV, Mm, lambda m: k35e.HR0k(ZV, m), h1, up(p, jl, "%s e. %s" % (JV, Mm), [c2.H, c3.H]))
            s1 = ren_outer(p, c3, h2, k35e.HR0k(ZV, JV), "k", "i")
            return c3.st("3jca", [sn, sr, s1], B3(JV, ZV))
        return ral_intro(p, c2, ZV, ZV, XAT, lambda z: B3(JV, z), pz)
    ral_intro(p, c, JV, JV, Mm, lambda j: "A. %s e. %s %s" % (ZV, XAT, B3(j, ZV)), pj)
    p.done()


# ------------------------------------------------------------------ kgensw
ADMR_L = leaves(k37a.ADMR_t)
AGXT = "A. o e. %s ( T ` o ) = ( G ` o )" % YE
IVG = tsub(k36b.UIVU, {"U": "G"})
assert IVG == "( G ` %s ) = %s" % (Is, k36b.k33b.VIBt)
KGSW_EX = [AGXT, IVG, "%s C_ Y" % YE, "%s e. Y" % Is, "G e. %s" % D3]
KGSW_H = (grp(["T KMod E", "E e. KScp", YP] + ADMR_L), grp(KGSW_EX))
assert not {"G", "Y"} & set(tstr(KGSW_H[0]).split())
KADM_L = leaves(k36b.KADM_H)
assert sorted(KADM_L) == sorted(["T KMod E", "E e. KScp", YP] + ADMR_L + k37a.DERIVED)
assert tinst(k36b.KADM_H, {"S": "l1", "U": "u1"}) == k36b.KADM_H
AGUY = lambda u: "A. o e. Y ( G ` %s ) = ( %s ` %s )" % ("o", u, "o")
LMAP = lambda l, d, z, u: {"S": l, "J": d, "Z": z, "U": u}
BX = lambda b, l, d, z, u: tsub(b, LMAP(l, d, z, u))
GFORM = lambda body: "A. l1 e. %s A. d1 e. %s A. z1 e. %s A. u1 e. %s ( %s -> %s )" % (D1, Mm, XTs(As, Pp, "l1", Z0, "T"), D3, AGUY("u1"), body)
GBS = [GFORM(BX(b, "l1", "d1", "z1", "u1")) for b in BG]
B3x = "( %s /\\ %s /\\ %s )" % tuple(BX(b, "l1", "d1", "z1", "u1") for b in BG)
GALL = GFORM(B3x)
GQS = ["A. l1 e. %s" % D1, "A. d1 e. %s" % Mm, "A. z1 e. %s" % XTs(As, Pp, "l1", Z0, "T"), "A. u1 e. %s" % D3]
assert GALL == "%s ( %s -> %s )" % (" ".join(GQS), AGUY("u1"), B3x)
XEQ = "A. z0 e. %s %s = %s" % (D1, XTs(As, Pp, "z0", Z0, "G"), XTs(As, Pp, "z0", Z0, "T"))
KGSW_C = tstr(grp([XEQ] + GBS))
for _v in ("l1", "d1", "z1", "u1", "z0"):
    assert _v not in tstr(KGSW_H).split(), _v


def gen_kgensw():
    p = P("kgensw", "For a declaration with recursive fields that passes the admissibility checks in a scoped environment with a model, and a model that agrees with it on the environment's names, gives the type former its value and is declared on names that include them: at every level valuation, constructor, parameter valuation reached at the first model and assignment that agrees with the second model on its names, the blanking leaves of the non-recursive fields, and the recursive fields' domains at the constant values of the type former contain the empty set and are subsets of ` 1o ` ; and the parameter valuations reached at both models are the same.")
    c = Ctx(p, KGSW_H)
    g = c.get
    # the leaves of KADM that ADMR leaves out ( as k37b's kenvdstep )
    mk = kasm.apply(p, c, "kmkall", tinst(k35a.KMKALL_H, {"Y": YE}), k35a.MKALL, {})
    rx = kasm.apply(p, c, "krtgx", tinst(k35a.KRTGX_H, {"Y": YE}), k35a.KRTGX, {})
    RK, KP = "%s e. KEx" % k35a.RTG2, KPS(k35a.RTG2, k35a.NR)
    assert k35a.KRTGX == "( %s /\\ ( %s /\\ %s ) )" % (k35a.GGM, RK, KP)
    r2 = c.st("simprd", [rx], "( %s /\\ %s )" % (RK, KP))
    der = {k35a.MKALL: mk, k35a.GGM: c.st("simpld", [rx], k35a.GGM), RK: c.st("simpld", [r2], RK), KP: c.st("simprd", [r2], KP)}
    assert sorted(der) == sorted(k37a.DERIVED)
    tD = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    kpAP, nmP, z0 = pp_facts(p, c, g)
    # the parameter valuations at G and at T
    toks = set(c.H.split()) | set(KGSW_C.split()) | set(tstr(KGENU_H).split()) | set(KGENU_C.split())
    LV, DV, ZV2, UV, OV, WV = pick(toks, 6)

    def pw(c2):
        ch2 = [c.H, c2.H]
        x = xtnm(p, c2, WV, c2.get("%s e. %s" % (WV, D1)), up(p, z0, "%s e. %s" % (Z0, D2), ch2), "T", up(p, tD, "T e. %s" % D3, ch2), "G", c2.get("G e. %s" % D3), c2.get(AGXT),
                 up(p, kpAP, KPS(As, Pp), ch2), up(p, nmP, NMAP, ch2), c2.get)
        return c2.st("eqcomd", [x], "%s = %s" % (XTs(As, Pp, WV, Z0, "G"), XTs(As, Pp, WV, Z0, "T")))
    xq = ral_intro(p, c, "z0", WV, D1, lambda z: "%s = %s" % (XTs(As, Pp, z, Z0, "G"), XTs(As, Pp, z, Z0, "T")), pw)

    # the general forms
    def pl(c2):
        def pd(c3):
            def pz(c4):
                def pu(c5):
                    c6 = Ctx(p, (c5.t, AGUY(UV)))
                    ch = [c.H, c2.H, c3.H, c4.H, c5.H, c6.H]
                    agy = c6.get(AGUY(UV))

                    def po(c7):
                        ol = c7.get("%s e. %s" % (OV, YE))
                        a1 = rsp_at(p, c7, "o", OV, YE, lambda o: "( T ` %s ) = ( G ` %s )" % (o, o), c7.get(AGXT), ol)
                        oY = c7.st("sseldd", [c7.get("%s C_ Y" % YE), ol], "%s e. Y" % OV)
                        a2 = rsp_at(p, c7, "o", OV, "Y", lambda o: "( G ` %s ) = ( %s ` %s )" % (o, UV, o), up(p, agy, AGUY(UV), [c6.H, c7.H]), oY)
                        return c7.st("eqtrd", [a1, a2], "( T ` %s ) = ( %s ` %s )" % (OV, UV, OV))
                    AGR = tsub(k36b.AGRU, {"U": UV})
                    agr = ral_intro(p, c6, "o", OV, YE, lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UV, o), po)
                    iu = rsp_at(p, c6, "o", Is, "Y", lambda o: "( G ` %s ) = ( %s ` %s )" % (o, UV, o), agy, c6.get("%s e. Y" % Is))
                    UIV = tsub(k36b.UIVU, {"U": UV})
                    uiv = c6.st("eqtr3d", [iu, c6.get(IVG)], UIV)
                    mpg = {"S": LV, "U": UV}
                    facts = {k_: up(p, v_, k_, ch) for k_, v_ in der.items()}
                    facts.update({"%s e. %s" % (LV, D1): c6.get("%s e. %s" % (LV, D1)), "%s e. %s" % (UV, D3): c6.get("%s e. %s" % (UV, D3)), AGR: agr, UIV: uiv})
                    kg = kasm.apply(p, c6, "kgenu", tinst(KGENU_H, mpg), tsub(KGENU_C, mpg), facts)
                    XL = XTs(As, Pp, LV, Z0, "T")
                    B3L = lambda j, z: tsub(B3(j, z), mpg)
                    k1 = rsp_at(p, c6, JV, DV, Mm, lambda j: "A. %s e. %s %s" % (ZV, XL, B3L(j, ZV)), kg, c6.get("%s e. %s" % (DV, Mm)))
                    k2 = rsp_at(p, c6, ZV, ZV2, XL, lambda z: B3L(DV, z), k1, c6.get("%s e. %s" % (ZV2, XL)))
                    return p.st("ex", [k2], "( %s -> ( %s -> %s ) )" % (c5.H, AGUY(UV), B3L(DV, ZV2)))
                B3U = lambda u: "( %s -> ( %s /\\ %s /\\ %s ) )" % ((AGUY(u),) + tuple(BX(b, LV, DV, ZV2, u) for b in BG))
                return ral_intro(p, c4, "u1", UV, D3, B3U, pu)
            B3Z = lambda z: "A. u1 e. %s ( %s -> ( %s /\\ %s /\\ %s ) )" % ((D3, AGUY("u1")) + tuple(BX(b, LV, DV, z, "u1") for b in BG))
            return ral_intro(p, c3, "z1", ZV2, XTs(As, Pp, LV, Z0, "T"), B3Z, pz)
        B3D = lambda d: "A. z1 e. %s A. u1 e. %s ( %s -> ( %s /\\ %s /\\ %s ) )" % ((XTs(As, Pp, LV, Z0, "T"), D3, AGUY("u1")) + tuple(BX(b, LV, d, "z1", "u1") for b in BG))
        return ral_intro(p, c2, "d1", DV, Mm, B3D, pd)
    B3Lf = lambda l: "A. d1 e. %s A. z1 e. %s A. u1 e. %s ( %s -> ( %s /\\ %s /\\ %s ) )" % ((Mm, XTs(As, Pp, l, Z0, "T"), D3, AGUY("u1")) + tuple(BX(b, l, "d1", "z1", "u1") for b in BG))
    ga = ral_intro(p, c, "l1", LV, D1, B3Lf, pl)
    assert "A. l1 e. %s %s" % (D1, B3Lf("l1")) == GALL
    facts = {XEQ: xq}
    for i, rule in enumerate(("simp1", "simp2", "simp3")):
        bi = BX(BG[i], "l1", "d1", "z1", "u1")
        lhs, rhs = "( %s -> %s )" % (AGUY("u1"), B3x), "( %s -> %s )" % (AGUY("u1"), bi)
        s = p.st("imim2i", [p.st(rule, [], "( %s -> %s )" % (B3x, bi))], "( %s -> %s )" % (lhs, rhs))
        for q in reversed(GQS):
            lhs, rhs = "%s %s" % (q, lhs), "%s %s" % (q, rhs)
            s = p.st("ralimi", [s], "( %s -> %s )" % (lhs, rhs))
        assert lhs == GALL and rhs == GBS[i]
        facts[GBS[i]] = c.st("syl", [ga, s], GBS[i])
    kasm.build(p, c, grp([XEQ] + GBS), facts)
    p.done()


if __name__ == "__main__":
    gen_kgenu()
    gen_kgensw()
    open("k101a.msrc", "w").write("\n".join(kh.L) + "\n")
