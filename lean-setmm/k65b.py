#!/usr/bin/env python3
"""Step 4d (k65, second part): one field of KTo's into direction (v1).
At a label ` X ` of an auxiliary constructor ` J ` copying the recorded
constructor ` O ` of the recorded block ` E ` (one parameter, instantiated by
the argument ` A ` at the levels ` I ` ), with k42d's fields' valuation
` ZN ` : the conversion by ` GG ` of field ` t ` 's value lies in ` O ` 's
field ` t ` at the converted and rebased earlier values (the per-field
hypothesis of ` kxtcnvr ` ).  ktoinfn: a field without a block former
(identity; ` kcvid ` , ` kfldins ` ); ktoinfa: an auxiliary field (the
child, ` kseqpos ` , ` kf42ch ` ; its conversion by the induction hypothesis,
` kfldins ` , ` kliftsh ` ).  Writes k65b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, trep, up
from k13c import rsp_at, ral_intro
from k40a import TGK
from k40c import G3, g3_at
from k42c import BJ
from k42d import KZL_CTX, MPF as MPF42, ZLn, RPJ, fJ, PRs, Mm, CLn, XTh, dmK, NYK, CHFb, VQX, dm_kex
from k63a import CV, D1, D2, D3, DM_, TAGS, XT
from k63b import PF
from k64a import KZLCV_H, GG, GGb, COND, KF, IL, KTO, TREES, F42, CVG, seq_step, EXT, TRH, BRH, BRX
from k64b import RB, KIL
from k64c import KFLDINS_H, KFLDINS_C, KLIFTSH_H, KLIFTSH_C
from k65a import KF42_H, FBK, STEP, KFLD_H
del kh.L[:]

LVS = "( ( KLv ` _om ) ^m _om )"
BO = "( ( KBd ` ( 1st ` ( 2nd ` ( ( 2nd ` ( 2nd ` ( 2nd ` E ) ) ) ` O ) ) ) ) ` ( 1st ` ( 1st ` ( 2nd ` E ) ) ) )"
AUX = lambda k: "( %s e. %s /\\ -. %s e. N )" % (k, RPJ, TGK("D", "J", k))
KINSk = lambda k: "( ( KInst ` ( ( KInsL ` %s ) ` I ) ) ` <. A , %s >. )" % (DM_(BO, k), k)
TPk = lambda k: "( C ` %s )" % TGK("D", "J", k)
FB = lambda k: "( F \" { <. %s , (/) >. } )" % k
DVA = "( ( KI ` A ) ` <. S , <. Z , U >. >. )"
QQ = "( Z KCons %s )" % DVA
SDI = "( j e. _om |-> ( ( KEv ` ( I ` j ) ) ` S ) )"
C1 = "A. k e. %s ( -. %s -> %s = %s )" % (fJ, AUX("k"), DM_(BJ, "k"), KINSk("k"))
C2 = "A. k e. %s ( %s -> %s = ( ( KLift ` %s ) ` <. k , (/) >. ) )" % (fJ, AUX("k"), KINSk("k"), TPk("k"))
C3 = "A. k e. %s A. y e. k ( %s -> %s )" % (fJ, AUX("y"), AUX("k"))
C4 = "A. k e. %s ( -. %s e. N -> ( %s e. ( ( KI ` %s ) ` <. S , <. Z , U >. >. ) /\\ %s e. KEx ) )" % (RPJ, TGK("D", "J", "k"), KTO(FB("k")), TPk("k"), TPk("k"))
NF = ((C1, C2, C3), (C4, ("A e. KEx", "I e. %s" % LVS), ("L = %s" % SDI, "-. %s" % PRs)), ("%s e. KEx" % BO, KPS(BO, fJ)))
ZN = ZLn(fJ)
PFz = lambda k: tinst(PF(k), {"Z": ZN, "N": fJ})
X0 = lambda k: CVG(k, PFz(k))
WRz = lambda k: RB(X0(k), k, QQ)
ZT = lambda k: "( %s ` ( KSb ` <. %s , suc %s >. ) )" % (ZN, fJ, k)
KTOINF_H = (KZLCV_H, NF, ("t e. %s" % fJ, "%s e. %s" % (X0("t"), D2)))
KTOINF_C = "( ( %s ` t ) ` %s ) e. %s" % (GG, ZT("t"), KIL(DM_(BO, "t"), WRz("t"), "U", "L"))
assert TAGS(BJ, fJ) == KPS(BJ, fJ) and XTh(fJ, "U") == XT(BJ, fJ, "Z", "U")


def shfacts(p, c, sS, sU, sZ, bK, N, nO, tags, X, xin):
    """( c.H -> ( X e. D2 /\\ A. v e. _om ( X ` ( N +o v ) ) = ( Z ` v ) ) ) for X reached through BJ's first N fields"""
    KSH = lambda e, r: "( %s -> A. q e. %s ( q e. %s /\\ A. v e. _om ( q ` ( %s +o v ) ) = ( %s ` v ) ) )" % (KPS(e, N), XT(e, N, r, "U"), D2, N, r)
    QB = lambda q: "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( Z ` v ) )" % (q, D2, q, N)
    k1 = c.st("sylc", [nO, c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)),
                       p.st("kxtsh", [], "( %s e. _om -> ( ( S e. %s /\\ U e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (N, D1, D3, D2, KSH("e", "r")))], "A. e e. KEx A. r e. %s %s" % (D2, KSH("e", "r")))
    k2 = c.st("sylc", [c.st("jca", [bK, sZ], "( %s e. KEx /\\ Z e. %s )" % (BJ, D2)), k1,
                       p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (BJ, KSH("e", "r"), KSH(BJ, "r"))), p.st("!cong", [], "( r = Z -> ( %s <-> %s ) )" % (KSH(BJ, "r"), KSH(BJ, "Z")))],
                            "( ( %s e. KEx /\\ Z e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (BJ, D2, D2, KSH("e", "r"), KSH(BJ, "Z")))], KSH(BJ, "Z"))
    k3 = c.st("mpd", [tags, k2], "A. q e. %s %s" % (XT(BJ, N, "Z", "U"), QB("q")))
    return rsp_at(p, c, "q", X, XT(BJ, N, "Z", "U"), QB, k3, xin)


def gg_at(p, c, x, xO):
    """( c.H -> ( GG ` x ) = GGb ( x ) )"""
    gkv = p.st("ifex", [kh.mptex(p, KF), p.st("ax-mp", [p.st("lwex", [], "LW e. _V"), p.st("resiexg", [], "( LW e. _V -> %s e. _V )" % IL)], "%s e. _V" % IL)], "%s e. _V" % GGb(x))
    return c.st("syl", [xO, p.st("fvmpt", [p.st("!cong", [], "( k' = %s -> %s = %s )" % (x, GGb("k'"), GGb(x))), p.st("eqid", [], "%s = %s" % (GG, GG)), gkv],
                                 "( %s e. _om -> ( %s ` %s ) = %s )" % (x, GG, x, GGb(x)))], "( %s ` %s ) = %s" % (GG, x, GGb(x)))


def gg_il(p, c, x, xO, naux):
    """( c.H -> ( GG ` x ) = IL ) from -. AUX ( x )"""
    ca = p.st("jca", [p.st("simpl", [], "( %s -> %s e. %s )" % (COND(x), x, RPJ)), p.st("simprr", [], "( %s -> -. %s e. N )" % (COND(x), TGK("D", "J", x)))], "( %s -> %s )" % (COND(x), AUX(x)))
    nc = c.st("syl", [naux, p.st("con3i", [ca], "( -. %s -> -. %s )" % (AUX(x), COND(x)))], "-. %s" % COND(x))
    return c.st("eqtrd", [gg_at(p, c, x, xO), c.st("iffalsed", [nc], "%s = %s" % (GGb(x), IL))], "( %s ` %s ) = %s" % (GG, x, IL))


def common(p, c):
    """facts shared by the two cases, in a context extending KTOINF_H"""
    g = c.get
    sS, sU, sZ, jM, g3, tF = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm), g(G3), g("t e. %s" % fJ)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    tO = c.st("syl2anc", [tF, fO, p.st("elnn", [], "( ( t e. %s /\\ %s e. _om ) -> t e. _om )" % (fJ, fJ))], "t e. _om")
    zl = kasm.apply(p, c, "kmzlxt", KZL_CTX, CLn(fJ), {})
    zX = c.st("simpld", [zl], "%s e. %s" % (ZN, XTh(fJ, "U")))
    zf = shfacts(p, c, sS, sU, sZ, bK, fJ, fO, kpb, ZN, zX)
    zD = c.st("simpld", [zf], "%s e. %s" % (ZN, D2))
    zsh = c.st("simprd", [zf], "A. v e. _om ( %s ` ( %s +o v ) ) = ( Z ` v )" % (ZN, fJ))
    KG = "( KSb ` <. %s , t >. )" % fJ
    kg = c.st("syl2anc", [fO, tF, p.st("ksbkg", [], "( ( %s e. _om /\\ t e. %s ) -> ( %s e. _om /\\ ( t +o %s ) = %s ) )" % (fJ, fJ, KG, KG, fJ))], "( %s e. _om /\\ ( t +o %s ) = %s )" % (KG, KG, fJ))
    kgO = c.st("simpld", [kg], "%s e. _om" % KG)
    KS = "( KSb ` <. %s , suc t >. )" % fJ
    ksO = c.st("syl2anc", [c.st("simpld", [c.st("syl2anc", [fO, tF, p.st("ksbreg", [], "( ( %s e. _om /\\ t e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = t ) )" % (fJ, fJ, KS, fJ, fJ, KS))],
                                                "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = t )" % (KS, fJ, fJ, KS))], "%s e. %s" % (KS, fJ)),
                           fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KS, fJ, fJ, KS))], "%s e. _om" % KS)
    zfm = c.st("syl", [zD, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (ZN, D2, ZN))], "%s : _om --> LW" % ZN)
    ztl = c.st("ffvelcdmd", [zfm, ksO], "%s e. LW" % ZT("t"))
    XTF = "( ( %s /\\ %s /\\ %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. %s /\\ t e. %s ) )" % ("S e. %s" % D1, "Z e. %s" % D2, "U e. %s" % D3, BJ, fJ, KPS(BJ, fJ), ZN, XTh(fJ, "U"), fJ)
    xtf = c.st("3jca", [c.st("3jca", [sS, sZ, sU], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)), c.st("3jca", [bK, fO, kpb], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BJ, fJ, KPS(BJ, fJ))),
                        c.st("jca", [zX, tF], "( %s e. %s /\\ t e. %s )" % (ZN, XTh(fJ, "U"), fJ))], XTF)
    kx = c.st("syl", [xtf, p.st("kxtfld", [], "( %s -> %s e. ( ( KI ` %s ) ` <. S , <. %s , U >. >. ) )" % (XTF, ZT("t"), DM_(BJ, "t"), PFz("t")))], "%s e. ( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (ZT("t"), DM_(BJ, "t"), PFz("t")))
    PW = "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (ZN, KG)
    pw = c.st("syl2anc", [zD, kgO, p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (ZN, D2, KG, PW, D2))], "%s e. %s" % (PW, D2))
    cbw = p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o v ) ) )" % (ZN, KG, ZN, KG))], "%s = %s" % (PW, PFz("t")))
    pfd = c.st("eqeltrrd", [c.st("a1i", [cbw], "%s = %s" % (PW, PFz("t"))), pw], "%s e. %s" % (PFz("t"), D2))
    # the shift of X0 ( t ) by t is Z
    ordt = c.st("syl", [tO, p.st("nnord", [], "( t e. _om -> Ord t )")], "Ord t")
    BODY = lambda w: "( %s ` ( t +o %s ) ) = ( Z ` %s )" % (X0("t"), w, w)
    IFt = lambda i: "if ( %s e. t , ( ( %s ` ( KSb ` <. t , suc %s >. ) ) ` ( %s ` %s ) ) , ( %s ` %s ) )" % (i, GG, i, PFz("t"), i, PFz("t"), i)

    def psh(cs):
        L = lambda lab, st: up(p, lab, st, [c.H, cs.H])
        sO = cs.get("s e. _om")
        TS = "( t +o s )"
        tsO = cs.st("syl2anc", [L(tO, "t e. _om"), sO, p.st("nnacl", [], "( ( t e. _om /\\ s e. _om ) -> %s e. _om )" % TS)], "%s e. _om" % TS)
        f1 = cs.st("syl2anc", [tsO, cs.st("a1i", [p.st("ifex", [p.st("fvex", [], "( ( %s ` ( KSb ` <. t , suc %s >. ) ) ` ( %s ` %s ) ) e. _V" % (GG, TS, PFz("t"), TS)), p.st("fvex", [], "( %s ` %s ) e. _V" % (PFz("t"), TS))], "%s e. _V" % IFt(TS))], "%s e. _V" % IFt(TS)),
                               p.st("fvmptg", [p.st("!cong", [], "( i = %s -> %s = %s )" % (TS, IFt("i"), IFt(TS))), p.st("eqid", [], "%s = %s" % (X0("t"), X0("t")))],
                                    "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (TS, IFt(TS), X0("t"), TS, IFt(TS)))], "( %s ` %s ) = %s" % (X0("t"), TS, IFt(TS)))
        tss = cs.st("syl2anc", [L(tO, "t e. _om"), sO, p.st("nnaword1", [], "( ( t e. _om /\\ s e. _om ) -> t C_ %s )" % TS)], "t C_ %s" % TS)
        nts = cs.st("mpbid", [tss, cs.st("syl2anc", [L(ordt, "Ord t"), cs.st("syl", [tsO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (TS, TS))], "Ord %s" % TS),
                                                     p.st("ordtri1", [], "( ( Ord t /\\ Ord %s ) -> ( t C_ %s <-> -. %s e. t ) )" % (TS, TS, TS))], "( t C_ %s <-> -. %s e. t )" % (TS, TS))], "-. %s e. t" % TS)
        f2 = cs.st("eqtrd", [f1, cs.st("iffalsed", [nts], "%s = ( %s ` %s )" % (IFt(TS), PFz("t"), TS))], "( %s ` %s ) = ( %s ` %s )" % (X0("t"), TS, PFz("t"), TS))
        ZV = lambda x: "( %s ` ( %s +o %s ) )" % (ZN, KG, x)
        f3 = cs.st("syl2anc", [tsO, cs.st("a1i", [p.st("fvex", [], "%s e. _V" % ZV(TS))], "%s e. _V" % ZV(TS)),
                               p.st("fvmptg", [p.st("!cong", [], "( v = %s -> %s = %s )" % (TS, ZV("v"), ZV(TS))), p.st("eqid", [], "%s = %s" % (PFz("t"), PFz("t")))],
                                    "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (TS, ZV(TS), PFz("t"), TS, ZV(TS)))], "( %s ` %s ) = %s" % (PFz("t"), TS, ZV(TS)))
        a1 = cs.st("syl3anc", [L(kgO, "%s e. _om" % KG), L(tO, "t e. _om"), sO, p.st("nnaass", [], "( ( %s e. _om /\\ t e. _om /\\ s e. _om ) -> ( ( %s +o t ) +o s ) = ( %s +o %s ) )" % (KG, KG, KG, TS))],
                   "( ( %s +o t ) +o s ) = ( %s +o %s )" % (KG, KG, TS))
        a2 = cs.st("eqtrd", [cs.st("syl2anc", [L(kgO, "%s e. _om" % KG), L(tO, "t e. _om"), p.st("nnacom", [], "( ( %s e. _om /\\ t e. _om ) -> ( %s +o t ) = ( t +o %s ) )" % (KG, KG, KG))], "( %s +o t ) = ( t +o %s )" % (KG, KG)),
                             L(c.st("simprd", [kg], "( t +o %s ) = %s" % (KG, fJ)), "( t +o %s ) = %s" % (KG, fJ))], "( %s +o t ) = %s" % (KG, fJ))
        a3 = cs.st("eqtr3d", [a1, cs.st("oveq1d", [a2], "( ( %s +o t ) +o s ) = ( %s +o s )" % (KG, fJ))], "( %s +o %s ) = ( %s +o s )" % (KG, TS, fJ))
        zs = rsp_at(p, cs, "v", "s", "_om", lambda v: "( %s ` ( %s +o %s ) ) = ( Z ` %s )" % (ZN, fJ, v, v), L(zsh, "A. v e. _om ( %s ` ( %s +o v ) ) = ( Z ` v )" % (ZN, fJ)), sO)
        f4 = cs.st("eqtrd", [cs.st("fveq2d", [a3], "%s = ( %s ` ( %s +o s ) )" % (ZV(TS), ZN, fJ)), zs], "%s = ( Z ` s )" % ZV(TS))
        return cs.st("eqtrd", [cs.st("eqtrd", [f2, f3], "( %s ` %s ) = %s" % (X0("t"), TS, ZV(TS))), f4], BODY("s"))
    x0sh = ral_intro(p, c, "w", "s", "_om", BODY, psh)
    return dict(sS=sS, sU=sU, sZ=sZ, fO=fO, bK=bK, kpb=kpb, tO=tO, tF=tF, zD=zD, ztl=ztl, kx=kx, pfd=pfd, x0sh=x0sh, ordt=ordt)


def kfldins_at(p, c, A, k, kO, cm, hyp_a, bo_dm):
    """( c.H -> KI ( A ) at X0 ( k ) = KI ( DM_O ( k ) ) at < L , WRz ( k ) > ) with hyp_a : A = KINSk ( k )"""
    g = c.get
    mS = {"A": A, "B": DM_(BO, k), "D": "A", "Y": "I", "K": k, "S": "S", "X": X0(k), "U": "U", "Z": "Z"}
    facts = {"%s = %s" % (A, KINSk(k)): hyp_a, "%s e. KEx" % DM_(BO, k): bo_dm, "%s e. _om" % k: kO, "%s e. %s" % (X0(k), D2): g("%s e. %s" % (X0(k), D2)),
             "A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w )" % (X0(k), k): cm["x0sh"]}
    e = kasm.apply(p, c, "kfldins", tinst(KFLDINS_H, mS), tinst(KFLDINS_C, mS), facts)
    R1 = "( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (DM_(BO, k), SDI, WRz(k))
    R2 = "( ( KI ` %s ) ` <. L , <. %s , U >. >. )" % (DM_(BO, k), WRz(k))
    assert tinst(KFLDINS_C, mS) == "( ( KI ` %s ) ` <. S , <. %s , U >. >. ) = %s" % (A, X0(k), R1)
    lq = c.st("syl", [g("L = %s" % SDI), p.st("!cong", [], "( L = %s -> %s = %s )" % (SDI, R2, R1))], "%s = %s" % (R2, R1))
    return c.st("eqtr4d", [e, lq], "( ( KI ` %s ) ` <. S , <. %s , U >. >. ) = %s" % (A, X0(k), R2))


def bo_dm_at(p, c, cm):
    g = c.get
    boK, bkp = g("%s e. KEx" % BO), g(KPS(BO, fJ))
    ordf = c.st("syl", [cm["fO"], p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    tss = c.st("syl2anc", [ordf, cm["tF"], p.st("ordelss", [], "( ( Ord %s /\\ t e. %s ) -> t C_ %s )" % (fJ, fJ, fJ))], "t C_ %s" % fJ)
    k0 = c.st("sylc", [tss, bkp, p.st("ssralv", [], "( t C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BO, fJ), KPS(BO, "t")))], KPS(BO, "t"))
    tsc = c.st("mpd", [cm["tF"], c.st("syl", [ordf, p.st("ordsucss", [], "( Ord %s -> ( t e. %s -> suc t C_ %s ) )" % (fJ, fJ, fJ))], "( t e. %s -> suc t C_ %s )" % (fJ, fJ))], "suc t C_ %s" % fJ)
    k1 = c.st("sylc", [tsc, bkp, p.st("ssralv", [], "( suc t C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BO, fJ), KPS(BO, "suc t")))], KPS(BO, "suc t"))
    return dm_kex(p, c, BO, boK, "t", cm["tO"], k0, k1), tss


def gen_ktoinfn():
    p = P("ktoinfn", "v1, ` KTo ` into, one field without a block former: its value, unconverted, lies in the recorded constructor's field at the converted and rebased earlier values.")
    c = Ctx(p, (KTOINF_H, "-. %s" % AUX("t")))
    g = c.get
    cm = common(p, c)
    nax = g("-. %s" % AUX("t"))
    gi = gg_il(p, c, "t", cm["tO"], nax)
    vI = c.st("eqtrd", [c.st("fveq1d", [gi], "( ( %s ` t ) ` %s ) = ( %s ` %s )" % (GG, ZT("t"), IL, ZT("t"))),
                        c.st("syl", [cm["ztl"], p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (ZT("t"), IL, ZT("t"), ZT("t")))], "( %s ` %s ) = %s" % (IL, ZT("t"), ZT("t")))],
               "( ( %s ` t ) ` %s ) = %s" % (GG, ZT("t"), ZT("t")))
    # the earlier fields are not auxiliary: X0 ( t ) = PFz ( t )
    IDB = lambda y: "( %s ` %s ) = %s" % (GG, y, IL)

    def pr(cr):
        L = lambda lab, st: up(p, lab, st, [c.H, cr.H])
        rt = cr.get("r e. t")
        rO = cr.st("syl2anc", [rt, L(cm["tO"], "t e. _om"), p.st("elnn", [], "( ( r e. t /\\ t e. _om ) -> r e. _om )")], "r e. _om")
        c3t = rsp_at(p, cr, "k", "t", fJ, lambda k: "A. y e. %s ( %s -> %s )" % (k, AUX("y"), AUX(k)), L(g(C3), C3), L(cm["tF"], "t e. %s" % fJ))
        c3r = rsp_at(p, cr, "y", "r", "t", lambda y: "( %s -> %s )" % (AUX(y), AUX("t")), c3t, rt)
        nr = cr.st("mtod", [L(nax, "-. %s" % AUX("t")), c3r], "-. %s" % AUX("r"))
        return gg_il(p, cr, "r", rO, nr)
    ids = ral_intro(p, c, "y", "r", "t", IDB, pr)
    IDH = "A. y e. t %s" % IDB("y")
    x0p = c.st("syl3anc", [cm["tO"], cm["pfd"], ids, p.st("kcvid", [], "( ( t e. _om /\\ %s e. %s /\\ %s ) -> %s = %s )" % (PFz("t"), D2, IDH, X0("t"), PFz("t")))], "%s = %s" % (X0("t"), PFz("t")))
    c1t = c.st("mpd", [nax, rsp_at(p, c, "k", "t", fJ, lambda k: "( -. %s -> %s = %s )" % (AUX(k), DM_(BJ, k), KINSk(k)), g(C1), cm["tF"])], "%s = %s" % (DM_(BJ, "t"), KINSk("t")))
    dmo, tss = bo_dm_at(p, c, cm)
    e = kfldins_at(p, c, DM_(BJ, "t"), "t", cm["tO"], cm, c1t, dmo)
    R2 = "( ( KI ` %s ) ` <. L , <. %s , U >. >. )" % (DM_(BO, "t"), WRz("t"))
    KX0 = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_(BJ, "t"), X0("t"))
    KPF = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_(BJ, "t"), PFz("t"))
    e2 = c.st("eqtr3d", [c.st("syl", [x0p, p.st("!cong", [], "( %s = %s -> %s = %s )" % (X0("t"), PFz("t"), KX0, KPF))], "%s = %s" % (KX0, KPF)), e], "%s = %s" % (KPF, R2))
    zin = c.st("elind", [c.st("eleqtrd", [cm["kx"], e2], "%s e. %s" % (ZT("t"), R2)), cm["ztl"]], "%s e. %s" % (ZT("t"), KIL(DM_(BO, "t"), WRz("t"), "U", "L")))
    c.st("eqeltrd", [vI, zin], KTOINF_C)
    p.done()


def zl_step(p, c, n, nO):
    """( c.H -> ( ZLn ( suc n ) ` (/) ) = F42 ( n , ZLn ( n ) ) ) and the cons form"""
    ss = seq_step(p, c, MPF42, F42, n, nO)
    Fn = F42(n, ZLn(n))
    KCUn = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (dmK(n), NYK(n), CHFb(n, "q'"), ZLn(n))
    VQn = "( %s ` ( KSb ` <. %s , suc %s >. ) )" % (VQX, fJ, n)
    assert Fn == "if ( %s e. %s , if ( %s , (/) , %s ) , %s )" % (n, RPJ, PRs, KCUn, VQn)
    fv = p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("fvex", [], "%s e. _V" % KCUn)], "if ( %s , (/) , %s ) e. _V" % (PRs, KCUn)), p.st("fvex", [], "%s e. _V" % VQn)], "%s e. _V" % Fn)
    k0 = p.st("mp2an", [p.st("fvex", [], "%s e. _V" % ZLn(n)), fv, p.st("kconsv0", [], "( ( %s e. _V /\\ %s e. _V ) -> ( ( %s KCons %s ) ` (/) ) = %s )" % (ZLn(n), Fn, ZLn(n), Fn, Fn))],
              "( ( %s KCons %s ) ` (/) ) = %s" % (ZLn(n), Fn, Fn))
    e = c.st("eqtrd", [c.st("fveq1d", [ss], "( %s ` (/) ) = ( ( %s KCons %s ) ` (/) )" % (ZLn("suc %s" % n), ZLn(n), Fn)), c.st("a1i", [k0], "( ( %s KCons %s ) ` (/) ) = %s" % (ZLn(n), Fn, Fn))],
             "( %s ` (/) ) = %s" % (ZLn("suc %s" % n), Fn))
    cons = c.st("eqtr4d", [ss, c.st("oveq2d", [e], "( %s KCons ( %s ` (/) ) ) = ( %s KCons %s )" % (ZLn(n), ZLn("suc %s" % n), ZLn(n), Fn))],
                "%s = ( %s KCons ( %s ` (/) ) )" % (ZLn("suc %s" % n), ZLn(n), ZLn("suc %s" % n)))
    return e, cons


def gen_ktoinfa():
    p = P("ktoinfa", "v1, ` KTo ` into, an auxiliary field: its value is the child at the branch ` <. t , (/) >. ` , whose conversion lies in the template's value, which is the recorded constructor's field at the converted and rebased earlier values.")
    c = Ctx(p, (KTOINF_H, AUX("t")))
    g = c.get
    cm = common(p, c)
    ax = g(AUX("t"))
    tR = c.st("simpld", [ax], "t e. %s" % RPJ)
    ntg = c.st("simprd", [ax], "-. %s e. N" % TGK("D", "J", "t"))
    co = c.st("jca", [tR, c.st("jca", [g("-. %s" % PRs), ntg], "( -. %s /\\ -. %s e. N )" % (PRs, TGK("D", "J", "t")))], COND("t"))
    gk = c.st("eqtrd", [gg_at(p, c, "t", cm["tO"]), c.st("iftrued", [co], "%s = %s" % (GGb("t"), KF))], "( %s ` t ) = %s" % (GG, KF))
    # the value of field t is the child
    QS = "seqom ( %s , Z )" % MPF42
    STP = STEP.replace("Q", QS)
    assert "Q" not in QS.split()

    def pn(cn):
        return zl_step(p, cn, "n", cn.get("n e. _om"))[1]
    SB = lambda n: "( %s ` suc %s ) = ( ( %s ` %s ) KCons ( ( %s ` suc %s ) ` (/) ) )" % (QS, n, QS, n, QS, n)
    assert STP == "A. n e. _om %s" % SB("n")
    stp = ral_intro(p, c, "n", "n", "_om", SB, pn)
    kpS = (("%s e. _om" % fJ, "t e. %s" % fJ), STP)
    kp = kasm.apply(p, c, "kseqpos", kpS, "( ( %s ` %s ) ` ( KSb ` <. %s , suc t >. ) ) = ( ( %s ` suc t ) ` (/) )" % (QS, fJ, fJ, QS),
                    {"%s e. _om" % fJ: cm["fO"], "t e. %s" % fJ: cm["tF"], STP: stp})
    assert "( %s ` %s )" % (QS, fJ) == ZN
    e1 = zl_step(p, c, "t", cm["tO"])[0]
    tsf = c.st("syl", [cm["tF"], p.st("elelsuc", [], "( t e. %s -> t e. suc %s )" % (fJ, fJ))], "t e. suc %s" % fJ)
    zlm = kasm.apply(p, c, "kmzlm", (KZL_CTX, "t e. suc %s" % fJ), CLn("t"), {"t e. suc %s" % fJ: tsf})
    ztX = c.st("simpld", [zlm], "%s e. %s" % (ZLn("t"), XTh("t", "U")))
    dmo, tss = bo_dm_at(p, c, cm)
    kpt = c.st("sylc", [tss, cm["kpb"], p.st("ssralv", [], "( t C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "t")))], KPS(BJ, "t"))
    assert XTh("t", "U") == XT(BJ, "t", "Z", "U")
    ztD = c.st("simpld", [shfacts(p, c, cm["sS"], cm["sU"], cm["sZ"], cm["bK"], "t", cm["tO"], kpt, ZLn("t"), ztX)], "%s e. %s" % (ZLn("t"), D2))
    mK = {"K": "t", "V": "Z", "W": ZLn("t")}
    kf = kasm.apply(p, c, "kf42ch", tinst(KF42_H, mK), "%s = %s" % (F42("t", ZLn("t")), FB("t")),
                    {"t e. %s" % fJ: cm["tF"], "%s e. %s" % (ZLn("t"), D2): ztD, "t e. %s" % RPJ: tR})
    zt = c.st("eqtrd", [c.st("eqtrd", [kp, e1], "%s = %s" % (ZT("t"), F42("t", ZLn("t")))), kf], "%s = %s" % (ZT("t"), FB("t")))
    fbl = c.st("syl", [g("F e. LW"), p.st("kuima", [], "( F e. LW -> %s e. LW )" % FB("t"))], "%s e. LW" % FB("t"))
    kfa = c.st("syl2anc", [fbl, c.st("a1i", [p.st("fvex", [], "%s e. _V" % KTO(FB("t")))], "%s e. _V" % KTO(FB("t"))),
                           p.st("fvmptg", [p.st("!cong", [], "( w' = %s -> %s = %s )" % (FB("t"), KTO("w'"), KTO(FB("t")))), p.st("eqid", [], "%s = %s" % (KF, KF))],
                                "( ( %s e. LW /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (FB("t"), KTO(FB("t")), KF, FB("t"), KTO(FB("t"))))], "( %s ` %s ) = %s" % (KF, FB("t"), KTO(FB("t"))))
    vK = c.st("eqtrd", [c.st("eqtrd", [c.st("fveq2d", [zt], "( ( %s ` t ) ` %s ) = ( ( %s ` t ) ` %s )" % (GG, ZT("t"), GG, FB("t"))),
                                       c.st("fveq1d", [gk], "( ( %s ` t ) ` %s ) = ( %s ` %s )" % (GG, FB("t"), KF, FB("t")))], "( ( %s ` t ) ` %s ) = ( %s ` %s )" % (GG, ZT("t"), KF, FB("t"))), kfa],
               "( ( %s ` t ) ` %s ) = %s" % (GG, ZT("t"), KTO(FB("t"))))
    KIT = "( ( KI ` %s ) ` <. S , <. Z , U >. >. )" % TPk("t")
    C4B = lambda k: "( -. %s e. N -> ( %s e. ( ( KI ` %s ) ` <. S , <. Z , U >. >. ) /\\ %s e. KEx ) )" % (TGK("D", "J", k), KTO(FB(k)), TPk(k), TPk(k))
    c4 = c.st("mpd", [ntg, rsp_at(p, c, "k", "t", RPJ, C4B, g(C4), tR)], "( %s e. %s /\\ %s e. KEx )" % (KTO(FB("t")), KIT, TPk("t")))
    c4a = c.st("simpld", [c4], "%s e. %s" % (KTO(FB("t")), KIT))
    c4b = c.st("simprd", [c4], "%s e. KEx" % TPk("t"))
    kil = c.st("syl2anc", [c4b, c.st("3jca", [cm["sS"], cm["sZ"], cm["sU"]], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)),
                           p.st("kilw", [], "( ( %s e. KEx /\\ ( S e. %s /\\ Z e. %s /\\ U e. %s ) ) -> %s e. LW )" % (TPk("t"), D1, D2, D3, KIT))], "%s e. LW" % KIT)
    kl = c.st("syl2anc", [kil, c4a, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (KIT, KTO(FB("t")), KIT, KTO(FB("t"))))], "%s e. LW" % KTO(FB("t")))
    LFT = "( ( KLift ` %s ) ` <. t , (/) >. )" % TPk("t")
    c2t = c.st("mpd", [ax, rsp_at(p, c, "k", "t", fJ, lambda k: "( %s -> %s = ( ( KLift ` %s ) ` <. %s , (/) >. ) )" % (AUX(k), KINSk(k), TPk(k), k), g(C2), cm["tF"])], "%s = %s" % (KINSk("t"), LFT))
    hyp_a = c.st("a1i", [p.st("eqid", [], "%s = %s" % (KINSk("t"), KINSk("t")))], "%s = %s" % (KINSk("t"), KINSk("t")))
    e = kfldins_at(p, c, KINSk("t"), "t", cm["tO"], cm, hyp_a, dmo)
    R2 = "( ( KI ` %s ) ` <. L , <. %s , U >. >. )" % (DM_(BO, "t"), WRz("t"))
    mL = {"A": TPk("t"), "K": "t", "S": "S", "X": X0("t"), "U": "U", "Z": "Z"}
    ls = kasm.apply(p, c, "kliftsh", tinst(KLIFTSH_H, mL), tinst(KLIFTSH_C, mL),
                    {"%s e. KEx" % TPk("t"): c4b, "t e. _om": cm["tO"], "A. w e. _om ( %s ` ( t +o w ) ) = ( Z ` w )" % X0("t"): cm["x0sh"]})
    KIN = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (KINSk("t"), X0("t"))
    KLF = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (LFT, X0("t"))
    ch = c.st("eqtrd", [c.st("eqtr3d", [e, c.st("syl", [c2t, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KINSk("t"), LFT, KIN, KLF))], "%s = %s" % (KIN, KLF))], "%s = %s" % (R2, KLF)), ls], "%s = %s" % (R2, KIT))
    zin = c.st("elind", [c.st("eleqtrrd", [c4a, ch], "%s e. %s" % (KTO(FB("t")), R2)), kl], "%s e. %s" % (KTO(FB("t")), KIL(DM_(BO, "t"), WRz("t"), "U", "L")))
    c.st("eqeltrd", [vK, zin], KTOINF_C)
    p.done()


if __name__ == "__main__":
    gen_ktoinfn()
    gen_ktoinfa()
    open("k65b.msrc", "w").write("\n".join(kh.L) + "\n")
