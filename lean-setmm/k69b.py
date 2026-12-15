#!/usr/bin/env python3
"""Step 4d (k69, second part): one field of KTo's onto direction (v1).
At a fields valuation ` Q ` of the recorded constructor ` O ` (reached from
` ( Z KCons [[ A ]] ) ` at the levels ` L ` ) copied by the auxiliary
constructor ` J ` , the conversion ` GI ` (the identity at a field without a
block former, ` KTo ` 's preimage among the target former's coherent trees
at an auxiliary field) sends field ` t ` 's value into ` J ` 's field ` t `
at the converted earlier values rebased onto ` Z ` (the per-field hypothesis
of ` kxtcnvr ` with the roles of k65 reversed), and ` GG ` sends it back.
kontoqa: at an auxiliary field the value lies in the target former's
template value at ` Z ` (` kfldins ` , ` kliftsh ` ), has smaller rank than
` ( Q KTu fJ ) ` (` ktuelrk ` ), so by the induction hypothesis and
` konpre ` its preimage is a coherent tree of the target former converting
to it; kontofa / kontofn: the field's domain (` krecdom ` and ` kmrx0 ` ,
resp. ` kcvid ` , ` kfldins ` , ` krbrb ` ); kontog: ` GG ` undoes ` GI ` .
Writes k69b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, up, trep, rw
from k13c import rsp_at, ral_intro
from k24a import KXT, ROOT
from k40a import TGK
from k40c import G3, g3_at
from k42c import BJ
from k42d import RPJ, fJ, PRs, Mm, dmK
import k42n
from k57a import leaves_of
from k63a import CV, D1, D2, D3, DM_
from k63b import PF
from k64a import GG, GGb, COND, KF, IL, KTO
from k64b import RB, KIL, XTL
from k64c import KFLDINS_H, KFLDINS_C, KLIFTSH_H, KLIFTSH_C
from k65b import AUX, BO, KINSk, TPk, DVA, QQ, SDI, LVS, C1, C2, C3, gg_at, gg_il, bo_dm_at
from k66b import KTOIN_H, NL, COt, RF, RXt, Glob, KIC, nest, CEX, WTt, PJL0
from k67c import MINJ
from k68b import KRECDOM_H, KRECDOM_C, VNP, VNIK
from k69a import VNI, KMRX0_H, KMRX0_C, KONPRE_H, KONPRE_C, KPFSH_C, KRBSH_C, KRBRB_H, KRBRB_C, PHI
from k40a import MRX
del kh.L[:]

XTQ = XTL(BO, fJ, "L", QQ, "U")
QT = lambda t: "( Q ` ( KSb ` <. %s , suc %s >. ) )" % (fJ, t)
PFQ = lambda t: tinst(PF(t), {"Z": "Q", "N": fJ})
PI = lambda k: "( z' e. LW |-> ( iota_ t' e. %s ( %s = %s /\\ %s = z' ) ) )" % (COt, RF("t'"), TGK("D", "J", k), KTO("t'"))
GIb = lambda k: "if ( %s , %s , %s )" % (AUX(k), PI(k), IL)
GI = "( k' e. _om |-> %s )" % GIb("k'")
CVI = lambda K, z: trep(CV(K, z), "G", GI)
WRQ = lambda t: RB(CVI(t, PFQ(t)), t, "Z")
RBU = lambda t: RB(PFQ(t), t, "Z")
RB0 = lambda t: trep(RBU(t), "u", "d0")
PRE = lambda y: "A. x e. dom ( 1st ` D ) ( ( -. x e. N /\\ %s e. %s ) -> E. v e. %s ( %s = x /\\ %s = %s ) )" % (y, KIC("x"), COt, RF("v"), KTO("v"), y)
IHQ = "A. y ( ( rank ` y ) e. ( rank ` ( Q KTu %s ) ) -> %s )" % (fJ, PRE("y"))
KONTOF_CTX = (KTOIN_H, ((MINJ, VNI, VNP), nest(NL)), ((("L = %s" % SDI, "( M ` J ) = O"), ("J e. %s" % Mm, "E e. _V")), ("Q e. %s" % XTQ, IHQ)))
FX = "u'"
GIT = lambda t: "( ( %s ` %s ) ` %s )" % (GI, t, QT(t))
KONTOQA_H = (KONTOF_CTX, ("%s e. %s" % (FX, fJ), AUX(FX)))
KONTOQA_C = "( %s e. %s /\\ ( %s = %s /\\ %s = %s ) )" % (GIT(FX), COt, RF(GIT(FX)), TGK("D", "J", FX), KTO(GIT(FX)), QT(FX))
KONTOF_C = "%s e. %s" % (GIT(FX), KIL(DM_(BJ, FX), WRQ(FX), "U", "S"))
KONTOFA_H = (KONTOF_CTX, (("%s e. %s" % (FX, fJ), "%s e. %s" % (CVI(FX, PFQ(FX)), D2)), AUX(FX)))
KONTOFN_H = (KONTOF_CTX, (("%s e. %s" % (FX, fJ), "%s e. %s" % (CVI(FX, PFQ(FX)), D2)), "-. %s" % AUX(FX)))
KONTOG_H = (KONTOF_CTX, "%s e. %s" % (FX, fJ))
KONTOG_C = "( ( %s ` %s ) ` %s ) = %s" % (GG, FX, GIT(FX), QT(FX))
_T = set(tstr(KONTOF_CTX).split())
assert "Q" not in set(tstr(KTOIN_H).split()) | set(" ".join(NL).split()) and FX not in _T


CANDS = ("r", "a'", "b'", "d'", "f'", "g'", "h'", "l'", "m'", "p'", "x'", "z'", "z0", "d0", "l0", "e0", "t0")


def fresh(*ss):
    used = set()
    for s_ in ss:
        used |= set(s_.split())
    return [v for v in CANDS if v not in used][0]


def pj_at(p, c, need):
    """labels in c of the leaves of k42n.PJL at J that are in need"""
    jM = c.get("J e. %s" % Mm)
    return dict((l, rsp_at(p, c, "m", "J", Mm, lambda m, l=l: tinst(l, {"J": m}), c.get(k42n.PJm(l)), jM)) for l in PJL0 if l in need)


def xtsh_l(p, c, E, El, R, Rl, N, Nl, kpsl, Sv, Sl, T, Tl, u, ul):
    """( c.H -> ( u e. D2 /\\ A. t e. _om ( u ` ( N +o t ) ) = ( R ` t ) ) ) for u reached through N binders of E at the levels Sv from R in T"""
    CTXs = "( %s e. %s /\\ %s e. %s )" % (Sv, D1, T, D3)
    concl = lambda e, r: "A. q e. %s ( q e. %s /\\ A. t e. _om ( q ` ( %s +o t ) ) = ( %s ` t ) )" % (KXT(e, N, Sv, r, T), D2, N, r)
    body = lambda e, r: "( %s -> %s )" % (KPS(e, N), concl(e, r))
    k = p.st("kxtsh", [], "( %s e. _om -> ( %s -> A. a e. KEx A. b e. %s %s ) )" % (N, CTXs, D2, body("a", "b")))
    allr = c.st("sylc", [Nl, c.st("jca", [Sl, Tl], CTXs), k], "A. a e. KEx A. b e. %s %s" % (D2, body("a", "b")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (E, body("a", "b"), body(E, "b"))), p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (R, body(E, "b"), body(E, R)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. a e. KEx A. b e. %s %s -> %s ) )" % (E, R, D2, D2, body("a", "b"), body(E, R)))
    b = c.st("sylc", [c.st("jca", [El, Rl], "( %s e. KEx /\\ %s e. %s )" % (E, R, D2)), allr, r2s], body(E, R))
    cc = c.st("mpd", [kpsl, b], concl(E, R))
    return rsp_at(p, c, "q", u, KXT(E, N, Sv, R, T), lambda q: "( %s e. %s /\\ A. t e. _om ( %s ` ( %s +o t ) ) = ( %s ` t ) )" % (q, D2, q, N, R), cc, ul)


def common(p, c):
    """facts at field FX , in a context extending KONTOF_CTX with FX e. fJ"""
    g = c.get
    sS, sT, sU, sZ, jM, tF = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm), g("%s e. %s" % (FX, fJ))
    fO, bK, kpb = g3_at(p, c, "J", jM, g(G3))
    tO = c.st("syl2anc", [tF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (FX, fJ, fJ, FX))], "%s e. _om" % FX)
    aK, lD = g("A e. KEx"), g("L e. %s" % D1)
    dvl = c.st("syl2anc", [aK, c.st("3jca", [sS, sZ, sU], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)),
                           p.st("kilw", [], "( ( A e. KEx /\\ ( S e. %s /\\ Z e. %s /\\ U e. %s ) ) -> %s e. LW )" % (D1, D2, D3, DVA))], "%s e. LW" % DVA)
    qd = c.st("syl2anc", [sZ, dvl, p.st("kconscl", [], "( ( Z e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, DVA, QQ, D2))], "%s e. %s" % (QQ, D2))
    boK, bkp, qX = g("%s e. KEx" % BO), g(KPS(BO, fJ)), g("Q e. %s" % XTQ)
    qs = xtsh_l(p, c, BO, boK, QQ, qd, fJ, fO, bkp, "L", lD, "U", sU, "Q", qX)
    qD = c.st("simpld", [qs], "Q e. %s" % D2)
    SHT = "A. t e. _om ( Q ` ( %s +o t ) ) = ( %s ` t )" % (fJ, QQ)
    SHW = "A. w e. _om ( Q ` ( %s +o w ) ) = ( %s ` w )" % (fJ, QQ)
    shw = c.st("sylib", [c.st("simprd", [qs], SHT), p.st("cbvralvw", [p.st("!cong", [], "( t = w -> ( ( Q ` ( %s +o t ) ) = ( %s ` t ) <-> ( Q ` ( %s +o w ) ) = ( %s ` w ) ) )" % (fJ, QQ, fJ, QQ))],
                                                        "( %s <-> %s )" % (SHT, SHW))], SHW)
    mP = {"Z": "Q", "N": fJ, "K": FX, "R": QQ}
    pf = kasm.apply(p, c, "kpfsh", tinst((("Z e. %s" % D2, "N e. _om"), ("K e. N", "A. w e. _om ( Z ` ( N +o w ) ) = ( R ` w )")), mP), tinst(KPFSH_C, mP),
                    {"Q e. %s" % D2: qD, "%s e. _om" % fJ: fO, "%s e. %s" % (FX, fJ): tF, SHW: shw})
    pfD = c.st("simpld", [pf], "%s e. %s" % (PFQ(FX), D2))
    SHP = "A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w )" % (PFQ(FX), FX, QQ)
    pfs = c.st("simprd", [pf], SHP)
    KX = "( ( KI ` %s ) ` <. L , <. %s , U >. >. )" % (DM_(BO, FX), PFQ(FX))
    XTF = "( ( L e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Q e. %s /\\ %s e. %s ) )" % (D1, QQ, D2, D3, BO, fJ, KPS(BO, fJ), XTQ, FX, fJ)
    xtf = c.st("3jca", [c.st("3jca", [lD, qd, sU], "( L e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, QQ, D2, D3)), c.st("3jca", [boK, fO, bkp], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BO, fJ, KPS(BO, fJ))),
                        c.st("jca", [qX, tF], "( Q e. %s /\\ %s e. %s )" % (XTQ, FX, fJ))], XTF)
    kx = c.st("syl", [xtf, p.st("kxtfld", [], "( %s -> %s e. %s )" % (XTF, QT(FX), KX))], "%s e. %s" % (QT(FX), KX))
    qtl = c.st("syl", [qD, p.st("kfvlw", [], "( Q e. %s -> %s e. LW )" % (D2, QT(FX)))], "%s e. LW" % QT(FX))
    # the prefix rebased onto Z , and back
    mB = {"V": PFQ(FX), "R": "Z", "N": FX}
    rbs = kasm.apply(p, c, "krbsh", tinst(("V e. %s" % D2, "R e. %s" % D2, "N e. _om"), mB), tinst(KRBSH_C, mB), {"%s e. %s" % (PFQ(FX), D2): pfD, "%s e. _om" % FX: tO})
    rbe = c.st("a1i", [rbu_eq(p, FX)], "%s = %s" % (RBU(FX), RB0(FX)))
    rbD, _ = rw(p, c, c.st("simp1d", [rbs], "%s e. %s" % (RBU(FX), D2)), "%s e. %s" % (RBU(FX), D2), rbe, RBU(FX), RB0(FX))
    SHU = "A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w )" % (RBU(FX), FX)
    SHR = "A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w )" % (RB0(FX), FX)
    rbsh, _ = rw(p, c, c.st("simp2d", [rbs], SHU), SHU, rbe, RBU(FX), RB0(FX))
    AGU = "A. x e. %s ( %s ` x ) = ( %s ` x )" % (FX, RBU(FX), PFQ(FX))
    ag0, AG0 = rw(p, c, c.st("simp3d", [rbs], AGU), AGU, rbe, RBU(FX), RB0(FX))
    mR = {"V": PFQ(FX), "N": FX, "W": RB0(FX), "R": QQ}
    assert tinst(KRBRB_H[1][1], mR) == AG0
    rbrb = kasm.apply(p, c, "krbrb", tinst(KRBRB_H, mR), tinst(KRBRB_C, mR), {"%s e. %s" % (PFQ(FX), D2): pfD, "%s e. _om" % FX: tO, SHP: pfs, AG0: ag0})
    assert tinst(KRBRB_C, mR) == "%s = %s" % (RB(RB0(FX), FX, QQ), PFQ(FX))
    cm = dict(sS=sS, sT=sT, sU=sU, sZ=sZ, jM=jM, tF=tF, fO=fO, bK=bK, kpb=kpb, tO=tO, qd=qd, qD=qD, pfD=pfD, kx=kx, qtl=qtl, rbD=rbD, rbsh=rbsh, rbrb=rbrb, SHR=SHR, KX=KX, rbe=rbe)
    cm["dmo"] = bo_dm(p, c, cm)
    return cm


def bo_dm(p, c, cm):
    """( c.H -> DM_ ( BO , FX ) e. KEx )"""
    g = c.get
    boK, bkp = g("%s e. KEx" % BO), g(KPS(BO, fJ))
    ordf = c.st("syl", [cm["fO"], p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    tss = c.st("syl2anc", [ordf, cm["tF"], p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (fJ, FX, fJ, FX, fJ))], "%s C_ %s" % (FX, fJ))
    k0 = c.st("sylc", [tss, bkp, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (FX, fJ, KPS(BO, fJ), KPS(BO, FX)))], KPS(BO, FX))
    tsc = c.st("mpd", [cm["tF"], c.st("syl", [ordf, p.st("ordsucss", [], "( Ord %s -> ( %s e. %s -> suc %s C_ %s ) )" % (fJ, FX, fJ, FX, fJ))], "( %s e. %s -> suc %s C_ %s )" % (FX, fJ, FX, fJ))], "suc %s C_ %s" % (FX, fJ))
    k1 = c.st("sylc", [tsc, bkp, p.st("ssralv", [], "( suc %s C_ %s -> ( %s -> %s ) )" % (FX, fJ, KPS(BO, fJ), KPS(BO, "suc %s" % FX)))], KPS(BO, "suc %s" % FX))
    from k42d import dm_kex
    return dm_kex(p, c, BO, boK, FX, cm["tO"], k0, k1)


def kfldins_o(p, c, A, hyp_a, cm):
    """( c.H -> KI ( A ) at RB0 ( FX ) = KX ) with hyp_a : A = KINSk ( FX )"""
    g = c.get
    mS = {"A": A, "B": DM_(BO, FX), "D": "A", "Y": "I", "K": FX, "S": "S", "X": RB0(FX), "U": "U", "Z": "Z"}
    facts = {"%s = %s" % (A, KINSk(FX)): hyp_a, "%s e. KEx" % DM_(BO, FX): cm["dmo"], "%s e. _om" % FX: cm["tO"], "%s e. %s" % (RB0(FX), D2): cm["rbD"], cm["SHR"]: cm["rbsh"]}
    e = kasm.apply(p, c, "kfldins", tinst(KFLDINS_H, mS), tinst(KFLDINS_C, mS), facts)
    RR = RB(RB0(FX), FX, QQ)
    R1 = "( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (DM_(BO, FX), SDI, RR)
    assert tinst(KFLDINS_C, mS) == "( ( KI ` %s ) ` <. S , <. %s , U >. >. ) = %s" % (A, RB0(FX), R1)
    R2 = "( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (DM_(BO, FX), SDI, PFQ(FX))
    e2 = c.st("syl", [cm["rbrb"], p.st("!cong", [], "( %s = %s -> %s = %s )" % (RR, PFQ(FX), R1, R2))], "%s = %s" % (R1, R2))
    lq = c.st("syl", [g("L = %s" % SDI), p.st("!cong", [], "( L = %s -> %s = %s )" % (SDI, cm["KX"], R2))], "%s = %s" % (cm["KX"], R2))
    return c.st("eqtr4d", [c.st("eqtrd", [e, e2], "( ( KI ` %s ) ` <. S , <. %s , U >. >. ) = %s" % (A, RB0(FX), R2)), lq], "( ( KI ` %s ) ` <. S , <. %s , U >. >. ) = %s" % (A, RB0(FX), cm["KX"]))


def rbu_eq(p, x):
    """|- RBU ( x ) = RB0 ( x )"""
    IFb = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( Z ` ( KSb ` <. %s , %s >. ) ) )" % (u, x, PFQ(x), u, u, x)
    assert RBU(x) == "( u e. _om |-> %s )" % IFb("u") and RB0(x) == "( d0 e. _om |-> %s )" % IFb("d0")
    return p.st("cbvmptv", [p.st("!cong", [], "( u = d0 -> %s = %s )" % (IFb("u"), IFb("d0")))], "%s = %s" % (RBU(x), RB0(x)))


def gi_at(p, c, x, xO):
    """( c.H -> ( GI ` x ) = GIb ( x ) )"""
    lw = p.st("lwex", [], "LW e. _V")
    piV = p.st("mptex", [lw], "%s e. _V" % PI(x))
    gv = p.st("ifex", [piV, p.st("ax-mp", [lw, p.st("resiexg", [], "( LW e. _V -> %s e. _V )" % IL)], "%s e. _V" % IL)], "%s e. _V" % GIb(x))
    return c.st("syl", [xO, p.st("fvmpt", [p.st("!cong", [], "( k' = %s -> %s = %s )" % (x, GIb("k'"), GIb(x))), p.st("eqid", [], "%s = %s" % (GI, GI)), gv],
                                 "( %s e. _om -> ( %s ` %s ) = %s )" % (x, GI, x, GIb(x)))], "( %s ` %s ) = %s" % (GI, x, GIb(x)))


def gi_il(p, c, x, xO, naux):
    """( c.H -> ( GI ` x ) = IL ) from -. AUX ( x )"""
    return c.st("eqtrd", [gi_at(p, c, x, xO), c.st("iffalsed", [naux], "%s = %s" % (GIb(x), IL))], "( %s ` %s ) = %s" % (GI, x, IL))


def tree_lw(p, cx, G0, chain, lab, w):
    """( cx.H -> w e. LW ) from lab : ( cx.H -> w e. COt ) , chain from G0.c.H to cx.H"""
    tW = cx.st("sseldd", [up(p, G0.cos, "%s C_ %s" % (COt, WTt), chain), lab], "%s e. %s" % (w, WTt))
    return cx.st("syl2anc", [up(p, G0.wtl, "%s e. LW" % WTt, chain), tW, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (WTt, w, WTt, w))], "%s e. LW" % w)


def gen_kontoqa():
    p = P("kontoqa", "v1, ` KTo ` onto, an auxiliary field: the field's value has a preimage under ` GI ` , a coherent tree of the field's target former converting to it.")
    c = Ctx(p, KONTOQA_H)
    g = c.get
    cm = common(p, c)
    ax = g(AUX(FX))
    tR = c.st("simpld", [ax], "%s e. %s" % (FX, RPJ))
    TG = TGK("D", "J", FX)
    nN = c.st("simprd", [ax], "-. %s e. N" % TG)
    # the value lies in the target former's template value at Z
    c2 = c.st("mpd", [ax, rsp_at(p, c, "k", FX, fJ, lambda k: "( %s -> %s = ( ( KLift ` %s ) ` <. %s , (/) >. ) )" % (AUX(k), KINSk(k), TPk(k), k), g(C2), cm["tF"])],
              "%s = ( ( KLift ` %s ) ` <. %s , (/) >. )" % (KINSk(FX), TPk(FX), FX))
    e1 = kfldins_o(p, c, KINSk(FX), c.st("a1i", [p.st("eqid", [], "%s = %s" % (KINSk(FX), KINSk(FX)))], "%s = %s" % (KINSk(FX), KINSk(FX))), cm)
    KL = "( ( KLift ` %s ) ` <. %s , (/) >. )" % (TPk(FX), FX)
    KI1 = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (KINSk(FX), RB0(FX))
    KI2 = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (KL, RB0(FX))
    e2 = c.st("syl", [c2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KINSk(FX), KL, KI1, KI2))], "%s = %s" % (KI1, KI2))
    TGF = "A. k e. %s %s e. dom ( 1st ` D )" % (RPJ, TGK("D", "J", "k"))
    pj = pj_at(p, c, set([TGF]))
    tgD = rsp_at(p, c, "k", FX, RPJ, lambda k: "%s e. dom ( 1st ` D )" % TGK("D", "J", k), pj[TGF], tR)
    cx = c.st("mpd", [nN, rsp_at(p, c, "e", TG, "dom ( 1st ` D )", lambda e: "( -. %s e. N -> ( C ` %s ) e. KEx )" % (e, e), g(CEX), tgD)], "%s e. KEx" % TPk(FX))
    mL = {"A": TPk(FX), "K": FX, "S": "S", "X": RB0(FX), "U": "U", "Z": "Z"}
    e3 = kasm.apply(p, c, "kliftsh", tinst(KLIFTSH_H, mL), tinst(KLIFTSH_C, mL), {"%s e. KEx" % TPk(FX): cx, "%s e. _om" % FX: cm["tO"], "%s e. %s" % (RB0(FX), D2): cm["rbD"], cm["SHR"]: cm["rbsh"]})
    assert tinst(KLIFTSH_C, mL) == "%s = %s" % (KI2, KIC(TG))
    qk = c.st("eleqtrd", [c.st("eleqtrrd", [cm["kx"], e1], "%s e. %s" % (QT(FX), KI1)), c.st("eqtrd", [e2, e3], "%s = %s" % (KI1, KIC(TG)))], "%s e. %s" % (QT(FX), KIC(TG)))
    # smaller rank
    KS = "( KSb ` <. %s , suc %s >. )" % (fJ, FX)
    ksF = c.st("simpld", [c.st("syl2anc", [cm["fO"], cm["tF"], p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fJ, FX, fJ, KS, fJ, fJ, KS, FX))],
                                       "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (KS, fJ, fJ, KS, FX))], "%s e. %s" % (KS, fJ))
    RK = "( rank ` %s ) e. ( rank ` ( Q KTu %s ) )" % (QT(FX), fJ)
    rk = c.st("syl21anc", [c.st("elexd", [cm["qD"]], "Q e. _V"), cm["fO"], ksF, p.st("ktuelrk", [], "( ( ( Q e. _V /\\ %s e. _om ) /\\ %s e. %s ) -> %s )" % (fJ, KS, fJ, RK))], RK)
    IHB = lambda y: "( ( rank ` %s ) e. ( rank ` ( Q KTu %s ) ) -> %s )" % (y, fJ, PRE(y))
    ih = c.st("mpd", [rk, c.st("syl", [g(IHQ), p.st("spcv", [p.st("fvex", [], "%s e. _V" % QT(FX)), p.st("!cong", [], "( y = %s -> ( %s <-> %s ) )" % (QT(FX), IHB("y"), IHB(QT(FX))))],
                                                     "( %s -> %s )" % (IHQ, IHB(QT(FX))))], IHB(QT(FX)))], PRE(QT(FX)))
    PB = lambda x: "( ( -. %s e. N /\\ %s e. %s ) -> E. v e. %s ( %s = %s /\\ %s = %s ) )" % (x, QT(FX), KIC(x), COt, RF("v"), x, KTO("v"), QT(FX))
    EXV = "E. v e. %s ( %s = %s /\\ %s = %s )" % (COt, RF("v"), TG, KTO("v"), QT(FX))
    ex = c.st("mpd", [c.st("jca", [nN, qk], "( -. %s e. N /\\ %s e. %s )" % (TG, QT(FX), KIC(TG))), rsp_at(p, c, "x", TG, "dom ( 1st ` D )", PB, ih, tgD)], EXV)
    mK = {"B": TG, "P": QT(FX)}
    assert tinst(KONPRE_H[2][1], mK) == EXV
    kp = kasm.apply(p, c, "konpre", tinst(KONPRE_H, mK), tinst(KONPRE_C, mK), {"-. %s e. N" % TG: nN, EXV: ex})
    RIw = lambda w: "( iota_ t' e. %s ( %s = %s /\\ %s = %s ) )" % (COt, RF("t'"), TG, KTO("t'"), w)
    PIV = RIw(QT(FX))
    BODYc = lambda w: "( %s e. %s /\\ ( %s = %s /\\ %s = %s ) )" % (w, COt, RF(w), TG, KTO(w), QT(FX))
    assert tinst(KONPRE_C, mK) == BODYc(PIV)
    # GI's value
    g1 = c.st("eqtrd", [gi_at(p, c, FX, cm["tO"]), c.st("iftrued", [ax], "%s = %s" % (GIb(FX), PI(FX)))], "( %s ` %s ) = %s" % (GI, FX, PI(FX)))
    g2 = c.st("syl", [cm["qtl"], p.st("fvmpt", [p.st("!cong", [], "( z' = %s -> %s = %s )" % (QT(FX), RIw("z'"), PIV)), p.st("eqid", [], "%s = %s" % (PI(FX), PI(FX))), p.st("riotaex", [], "%s e. _V" % PIV)],
                                      "( %s e. LW -> ( %s ` %s ) = %s )" % (QT(FX), PI(FX), QT(FX), PIV))], "( %s ` %s ) = %s" % (PI(FX), QT(FX), PIV))
    gv = c.st("eqtrd", [c.st("fveq1d", [g1], "%s = ( %s ` %s )" % (GIT(FX), PI(FX), QT(FX))), g2], "%s = %s" % (GIT(FX), PIV))
    assert BODYc(GIT(FX)) == KONTOQA_C
    c.st("mpbird", [kp, c.st("syl", [gv, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (GIT(FX), PIV, BODYc(GIT(FX)), BODYc(PIV)))], "( %s <-> %s )" % (BODYc(GIT(FX)), BODYc(PIV)))], KONTOQA_C)
    p.done()


def gen_kontofa():
    p = P("kontofa", "v1, ` KTo ` onto, an auxiliary field: ` GI ` sends the field's value into the auxiliary constructor's field at the converted earlier values.")
    c0 = Ctx(p, KONTOF_CTX)
    G0 = Glob(p, c0)
    c = Ctx(p, (c0.t, KONTOFA_H[1]))
    assert c.H == "( %s /\\ %s )" % (c0.H, tstr(KONTOFA_H[1])) and c.H == tstr(KONTOFA_H)
    g = c.get
    sS, sT, sZ, jM, tF = g("S e. %s" % D1), g("T e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm), g("%s e. %s" % (FX, fJ))
    ax = g(AUX(FX))
    tR = c.st("simpld", [ax], "%s e. %s" % (FX, RPJ))
    TG = TGK("D", "J", FX)
    qa = kasm.apply(p, c, "kontoqa", KONTOQA_H, KONTOQA_C, {})
    PT = GIT(FX)
    pC = c.st("simpld", [qa], "%s e. %s" % (PT, COt))
    prf = c.st("simprld", [qa], "%s = %s" % (RF(PT), TG))
    # the root's index value
    pV = p.st("fvex", [], "%s e. _V" % PT)
    rV = p.st("uniex", [p.st("imaex", [pV], "( %s \" { (/) } ) e. _V" % PT)], "%s e. _V" % ROOT(PT))
    TGF = "A. k e. %s %s e. dom ( 1st ` D )" % (RPJ, TGK("D", "J", "k"))
    pj = pj_at(p, c, set(PJL0))
    tgD = rsp_at(p, c, "k", FX, RPJ, lambda k: "%s e. dom ( 1st ` D )" % TGK("D", "J", k), pj[TGF], tR)
    RX1 = "( 1st ` %s )" % RXt(ROOT(PT))
    assert RX1 == RF(PT)
    mX = {"A": ROOT(PT)}
    fx = {"S e. _V": c.st("elexd", [sS], "S e. _V"), "T e. _V": c.st("elexd", [sT], "T e. _V"), "Z e. _V": c.st("elexd", [sZ], "Z e. _V"),
          "%s e. _V" % ROOT(PT): c.st("a1i", [rV], "%s e. _V" % ROOT(PT)), "%s e. dom ( 1st ` D )" % RX1: c.st("eqeltrd", [prf, tgD], "%s e. dom ( 1st ` D )" % RX1)}
    assert tinst(MRX("D", "S", "T", "Z", "A"), mX) == RXt(ROOT(PT))
    r0 = kasm.apply(p, c, "kmrx0", tinst(KMRX0_H, mX), tinst(KMRX0_C, mX), fx)
    r1 = c.st("eqtrd", [r0, c.st("syl", [prf, p.st("!cong", [], "( %s = %s -> <. %s , (/) >. = <. %s , (/) >. )" % (RX1, TG, RX1, TG))], "<. %s , (/) >. = <. %s , (/) >." % (RX1, TG))],
               "%s = <. %s , (/) >." % (RXt(ROOT(PT)), TG))
    # krecdom at the converted, rebased earlier values
    fO = g3_at(p, c, "J", jM, g(G3))[0]
    tO = c.st("syl2anc", [tF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (FX, fJ, fJ, FX))], "%s e. _om" % FX)
    mB = {"V": CVI(FX, PFQ(FX)), "R": "Z", "N": FX}
    rbs = kasm.apply(p, c, "krbsh", tinst(("V e. %s" % D2, "R e. %s" % D2, "N e. _om"), mB), tinst(KRBSH_C, mB), {"%s e. _om" % FX: tO})
    wD = c.st("simp1d", [rbs], "%s e. %s" % (WRQ(FX), D2))
    mR = {"K": FX, "H": WRQ(FX)}
    VNIt = tinst(VNIK, mR)
    assert VNIt == "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) ) = (/)" % TG
    vn = rsp_at(p, c, "e", TG, "dom ( 1st ` D )", lambda e: "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) ) = (/)" % e, g(VNI), tgD)
    fr = dict(pj)
    fr.update({"%s e. %s" % (FX, RPJ): tR, "%s e. %s" % (WRQ(FX), D2): wD, VNIt: vn})
    KRH = tinst(KRECDOM_H, mR)
    miss = kasm.missing(c, KRH, fr)
    assert not miss, [m_[:200] for m_ in miss]
    kr = kasm.apply(p, c, "krecdom", KRH, tinst(KRECDOM_C, mR), fr)
    assert dmK(FX) == DM_(BJ, FX)
    KDM = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_(BJ, FX), WRQ(FX))
    REC = "{ t e. %s | %s = <. %s , (/) >. }" % (COt, RXt(ROOT("t")), TG)
    assert tinst(KRECDOM_C, mR) == "%s = %s" % (KDM, REC)
    CND = lambda w: "%s = <. %s , (/) >." % (RXt(ROOT(w)), TG)
    er = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (PT, CND("t"), CND(PT)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (PT, REC, PT, COt, CND(PT)))
    pR = c.st("mpbird", [c.st("jca", [pC, r1], "( %s e. %s /\\ %s )" % (PT, COt, CND(PT))), c.st("a1i", [er], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (PT, REC, PT, COt, CND(PT)))],
              "%s e. %s" % (PT, REC))
    pK = c.st("eleqtrrd", [pR, kr], "%s e. %s" % (PT, KDM))
    c.st("elind", [pK, tree_lw(p, c, G0, [c0.H, c.H], pC, PT)], KONTOF_C)
    p.done()


def gen_kontofn():
    p = P("kontofn", "v1, ` KTo ` onto, a field without a block former: its value, unconverted, lies in the auxiliary constructor's field at the converted earlier values.")
    c = Ctx(p, KONTOFN_H)
    g = c.get
    cm = common(p, c)
    nax = g("-. %s" % AUX(FX))
    gi = gi_il(p, c, FX, cm["tO"], nax)
    vI = c.st("eqtrd", [c.st("fveq1d", [gi], "%s = ( %s ` %s )" % (GIT(FX), IL, QT(FX))),
                        c.st("syl", [cm["qtl"], p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (QT(FX), IL, QT(FX), QT(FX)))], "( %s ` %s ) = %s" % (IL, QT(FX), QT(FX)))],
               "%s = %s" % (GIT(FX), QT(FX)))
    # the earlier fields are not auxiliary: the converted prefix is the prefix
    IDB = lambda y: "( %s ` %s ) = %s" % (GI, y, IL)
    rv = fresh(c.H, FX)

    def pr(cr):
        L = lambda lab, st: up(p, lab, st, [c.H, cr.H])
        rt = cr.get("%s e. %s" % (rv, FX))
        rO = cr.st("syl2anc", [rt, L(cm["tO"], "%s e. _om" % FX), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (rv, FX, FX, rv))], "%s e. _om" % rv)
        c3t = rsp_at(p, cr, "k", FX, fJ, lambda k: "A. y e. %s ( %s -> %s )" % (k, AUX("y"), AUX(k)), L(g(C3), C3), L(cm["tF"], "%s e. %s" % (FX, fJ)))
        c3r = rsp_at(p, cr, "y", rv, FX, lambda y: "( %s -> %s )" % (AUX(y), AUX(FX)), c3t, rt)
        nr = cr.st("mtod", [L(nax, "-. %s" % AUX(FX)), c3r], "-. %s" % AUX(rv))
        return gi_il(p, cr, rv, rO, nr)
    ids = ral_intro(p, c, "y", rv, FX, IDB, pr)
    IDH = "A. y e. %s %s" % (FX, IDB("y"))
    cv = c.st("syl3anc", [cm["tO"], cm["pfD"], ids, p.st("kcvid", [], "( ( %s e. _om /\\ %s e. %s /\\ %s ) -> %s = %s )" % (FX, PFQ(FX), D2, IDH, CVI(FX, PFQ(FX)), PFQ(FX)))],
              "%s = %s" % (CVI(FX, PFQ(FX)), PFQ(FX)))
    wr0, WR0 = eq_sub_(p, c, cv, CVI(FX, PFQ(FX)), PFQ(FX), WRQ(FX))
    assert WR0 == RBU(FX)
    wr = c.st("eqtrd", [wr0, cm["rbe"]], "%s = %s" % (WRQ(FX), RB0(FX)))
    c1 = c.st("mpd", [nax, rsp_at(p, c, "k", FX, fJ, lambda k: "( -. %s -> %s = %s )" % (AUX(k), DM_(BJ, k), KINSk(k)), g(C1), cm["tF"])], "%s = %s" % (DM_(BJ, FX), KINSk(FX)))
    e = kfldins_o(p, c, DM_(BJ, FX), c1, cm)
    K0 = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_(BJ, FX), RB0(FX))
    KW = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_(BJ, FX), WRQ(FX))
    q0 = c.st("eleqtrrd", [cm["kx"], e], "%s e. %s" % (QT(FX), K0))
    kw = c.st("syl", [wr, p.st("!cong", [], "( %s = %s -> %s = %s )" % (WRQ(FX), RB0(FX), KW, K0))], "%s = %s" % (KW, K0))
    qw = c.st("eleqtrrd", [q0, kw], "%s e. %s" % (QT(FX), KW))
    qi = c.st("elind", [qw, cm["qtl"]], "%s e. %s" % (QT(FX), KIL(DM_(BJ, FX), WRQ(FX), "U", "S")))
    c.st("eqeltrd", [vI, qi], KONTOF_C)
    p.done()


def eq_sub_(p, c, eqlab, old, new, t):
    t2 = trep(t, old, new)
    return c.st("syl", [eqlab, p.st("!cong", [], "( %s = %s -> %s = %s )" % (old, new, t, t2))], "%s = %s" % (t, t2)), t2


def gen_kontog():
    p = P("kontog", "v1, ` KTo ` onto: ` GG ` undoes ` GI ` on a field's value.")
    c0 = Ctx(p, KONTOF_CTX)
    G0 = Glob(p, c0)
    c = Ctx(p, (c0.t, KONTOG_H[1]))
    assert c.H == tstr(KONTOG_H)
    g = c.get
    jM, tF = g("J e. %s" % Mm), g("%s e. %s" % (FX, fJ))
    fO = g3_at(p, c, "J", jM, g(G3))[0]
    tO = c.st("syl2anc", [tF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (FX, fJ, fJ, FX))], "%s e. _om" % FX)
    PT = GIT(FX)
    # auxiliary
    ca = Ctx(p, (c.t, AUX(FX)))
    La = lambda lab, st: up(p, lab, st, [c.H, ca.H])
    ax = ca.get(AUX(FX))
    qa = kasm.apply(p, ca, "kontoqa", KONTOQA_H, KONTOQA_C, {})
    pC = ca.st("simpld", [qa], "%s e. %s" % (PT, COt))
    pk = ca.st("simprrd", [qa], "%s = %s" % (KTO(PT), QT(FX)))
    pl = tree_lw(p, ca, G0, [c0.H, c.H, ca.H], pC, PT)
    cnd = ca.st("jca", [ca.st("simpld", [ax], "%s e. %s" % (FX, RPJ)), ca.st("jca", [ca.get("-. %s" % PRs), ca.st("simprd", [ax], "-. %s e. N" % TGK("D", "J", FX))],
                                                                              "( -. %s /\\ -. %s e. N )" % (PRs, TGK("D", "J", FX)))], COND(FX))
    gk = ca.st("eqtrd", [gg_at(p, ca, FX, La(tO, "%s e. _om" % FX)), ca.st("iftrued", [cnd], "%s = %s" % (GGb(FX), KF))], "( %s ` %s ) = %s" % (GG, FX, KF))
    kf = ca.st("syl", [pl, p.st("fvmpt", [p.st("!cong", [], "( w' = %s -> %s = %s )" % (PT, KTO("w'"), KTO(PT))), p.st("eqid", [], "%s = %s" % (KF, KF)), p.st("fvex", [], "%s e. _V" % KTO(PT))],
                                    "( %s e. LW -> ( %s ` %s ) = %s )" % (PT, KF, PT, KTO(PT)))], "( %s ` %s ) = %s" % (KF, PT, KTO(PT)))
    ta = ca.st("eqtrd", [ca.st("eqtrd", [ca.st("fveq1d", [gk], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GG, FX, PT, KF, PT)), kf], "( ( %s ` %s ) ` %s ) = %s" % (GG, FX, PT, KTO(PT))), pk], KONTOG_C)
    # not auxiliary
    cn = Ctx(p, (c.t, "-. %s" % AUX(FX)))
    Ln = lambda lab, st: up(p, lab, st, [c.H, cn.H])
    nax = cn.get("-. %s" % AUX(FX))
    qD = cn.st("syl", [cn.st("simpld", [xtsh_l(p, cn, BO, cn.get("%s e. KEx" % BO), QQ, qq_d(p, cn), fJ, Ln(fO, "%s e. _om" % fJ), cn.get(KPS(BO, fJ)), "L", cn.get("L e. %s" % D1), "U",
                                                       cn.get("U e. %s" % D3), "Q", cn.get("Q e. %s" % XTQ))], "Q e. %s" % D2), p.st("kfvlw", [], "( Q e. %s -> %s e. LW )" % (D2, QT(FX)))], "%s e. LW" % QT(FX))
    tOn = Ln(tO, "%s e. _om" % FX)
    v1 = cn.st("eqtrd", [cn.st("fveq1d", [gi_il(p, cn, FX, tOn, nax)], "%s = ( %s ` %s )" % (PT, IL, QT(FX))),
                         cn.st("syl", [qD, p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (QT(FX), IL, QT(FX), QT(FX)))], "( %s ` %s ) = %s" % (IL, QT(FX), QT(FX)))], "%s = %s" % (PT, QT(FX)))
    v2 = cn.st("eqtrd", [cn.st("fveq1d", [gg_il(p, cn, FX, tOn, nax)], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GG, FX, PT, IL, PT)),
                         cn.st("fveq2d", [v1], "( %s ` %s ) = ( %s ` %s )" % (IL, PT, IL, QT(FX)))], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GG, FX, PT, IL, QT(FX)))
    tn = cn.st("eqtrd", [v2, cn.st("syl", [qD, p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (QT(FX), IL, QT(FX), QT(FX)))], "( %s ` %s ) = %s" % (IL, QT(FX), QT(FX)))], KONTOG_C)
    p.st("pm2.61dan", [ta, tn], "( %s -> %s )" % (c.H, KONTOG_C))
    p.done()


def qq_d(p, c):
    """( c.H -> QQ e. D2 )"""
    g = c.get
    sS, sZ, sU = g("S e. %s" % D1), g("Z e. %s" % D2), g("U e. %s" % D3)
    dvl = c.st("syl2anc", [g("A e. KEx"), c.st("3jca", [sS, sZ, sU], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)),
                           p.st("kilw", [], "( ( A e. KEx /\\ ( S e. %s /\\ Z e. %s /\\ U e. %s ) ) -> %s e. LW )" % (D1, D2, D3, DVA))], "%s e. LW" % DVA)
    return c.st("syl2anc", [sZ, dvl, p.st("kconscl", [], "( ( Z e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, DVA, QQ, D2))], "%s e. %s" % (QQ, D2))


if __name__ == "__main__":
    gen_kontoqa()
    gen_kontofa()
    gen_kontofn()
    gen_kontog()
    open("k69b.msrc", "w").write("\n".join(kh.L) + "\n")
