#!/usr/bin/env python3
"""Step 4d (k64, first part): ` KTo ` 's fields' valuation at a tree is the
conversion ` CV ` of k42d's fields' valuation (the children at the
recursive fields) under the family ` GG ` : at a recursive field whose target
former is auxiliary (index ` N ` or later; not in a proposition) the map
` w |-> KTo ` <. ... , w >. ` on ` LW ` , elsewhere the identity on ` LW ` .
v1: every recursive field has no binders (hypothesis ` V1 ` ); then
` KCu ` reads the child at the branch ` <. k , (/) >. ` ( ` kcu0 ` , ` ktu0 ` ).
kfldcv: one field; kzlcv: the valuation, by induction on the fields.
The context is k42d's ` KZL_CTX ` (a label ` X ` of constructor ` J ` with
children ` F ` ) with ` KTo ` 's ` G ` (the children's conversions, as in
` ktoeq ` ), the branches ` <. k , (/) >. ` and the children being trees.
Writes k64a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, up, trep
from k13c import rsp_at
from k40a import mpr, TGK, MRP
from k40b import UTD3
from k40c import G3, KVQXT_H, g3_at
from k42c import KVQXT_CX, X1, VQXT1, cg, BJ, UTt
from k42d import KZL_CTX, MPF as MPF42, FLDgb, ZLn, RPJ, fJ, dmK, NYK, PRs, VQX, CHFb, BRX, dm_kex, Mm
from k24n import xtsh2
from k42a import mvrbg
import k62a
from k63a import CV
del kh.L[:]

TREES = mvrbg("D", "S", "T", "T", "Z", lambda x: "(/)", lambda x: "(/)", lambda x: "(/)", "(/)", SGo="S", PZo="Z")["TREES"]
KTO = lambda w: "( KTo ` <. D , <. S , <. T , <. Z , <. N , <. M , %s >. >. >. >. >. >. )" % w
_gJ = mvrbg("D", "S", "T", "T", "Z", lambda x: "(/)", lambda x: "(/)", lambda x: "(/)", "(/)", SGo="S", PZo="Z", lab="X", Jo="J")
assert _gJ["fJ"] == fJ and _gJ["PR"] == PRs and MRP("D", "J") == RPJ


def FLDK(e, c):
    """KTo's field e at the valuation c (J-form: the label X of constructor J, children F, conversions G)"""
    DMc = dmK(e)
    NYc = NYK(e)
    HSEL = "if ( %s e. N , F , G )" % TGK("D", "J", e)
    return ("if ( %s e. %s , if ( %s , (/) , ( ( KCu ` %s ) ` <. %s , <. ( q' e. %s |-> ( %s \" { <. %s , ( q' KTu %s ) >. } ) ) , <. S , <. %s , T >. >. >. >. ) ) , ( ( KMvq ` %s ) ` ( KSb ` <. %s , suc %s >. ) ) )"
            % (e, RPJ, PRs, DMc, NYc, D2, HSEL, e, NYc, c, _gJ["LAB"], fJ, e))


# FLDK agrees with KTo's body (k62a) at the tree ( X LWm F ) with G for g
_body = trep(trep(trep(k62a.KTObody("D", "S", "T", "Z", "N", "M", "W"), "a", "X"), "f", "F"), "g", "G")
assert trep(FLDK("e", "c"), "J", "( 1st ` X )") in _body
assert _gJ["LAB"] == "<. D , <. S , <. T , <. Z , X >. >. >. >." and VQX == "( KMvq ` %s )" % _gJ["LAB"]
assert BRX == "( ( KMbr ` <. D , <. S , <. T , Z >. >. >. ) \" { X } )"

MPFK = "( e e. _om , c e. _V |-> ( c KCons %s ) )" % FLDK("e", "c")
ZLK = lambda n: "( seqom ( %s , Z ) ` %s )" % (MPFK, n)
F42 = lambda n, c: FLDgb(n, c, "q'")
COND = lambda k: "( %s e. %s /\\ ( -. %s /\\ -. %s e. N ) )" % (k, RPJ, PRs, TGK("D", "J", k))
KF = "( w' e. LW |-> %s )" % KTO("w'")
IL = "( _I |` LW )"
GGb = lambda k: "if ( %s , %s , %s )" % (COND(k), KF, IL)
GG = "( k' e. _om |-> %s )" % GGb("k'")
CVG = lambda K, z: trep(CV(K, z), "G", GG)

V1 = "A. k e. %s %s = (/)" % (RPJ, NYK("k"))
GDEF = "G = LamL x e. %s %s" % (BRX, KTO("( F \" { x } )"))
BRH = "A. k e. %s <. k , (/) >. e. %s" % (RPJ, BRX)
TRH = "A. b e. %s ( F \" { b } ) e. %s" % (BRX, TREES)
EXT = ((V1, GDEF), (BRH, TRH), ("N e. _V", "M e. _V"))
KFLD_H = (KZL_CTX, EXT, ("K e. %s" % fJ, "V e. %s" % D2, "W e. %s" % D2))
KFLD_C = "( %s = ( ( %s ` K ) ` %s ) /\\ %s e. LW /\\ %s e. LW )" % (FLDK("K", "V"), GG, F42("K", "W"), F42("K", "W"), FLDK("K", "V"))


def kcu0c(p, sS, dk, cx, chain, VALs, vlw, Cv, cvl, Mo, mol, K="K"):
    """( cx.H -> KCu at no binders (of field K) of the constant function VALs at Cv = VALs )"""
    L = lambda lab, st: up(p, lab, st, chain)
    HK = "( q' e. %s |-> %s )" % (D2, VALs)
    HKy = "( z e. %s |-> %s )" % (D2, VALs)
    hky = cx.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( q' = z -> %s = %s )" % (VALs, VALs))], "%s = %s" % (HK, HKy))], "%s = %s" % (HK, HKy))
    XX = "<. %s , <. S , <. %s , %s >. >. >." % (HK, Cv, Mo)
    cxq = Ctx(p, (cx.t, "z e. %s" % D2))
    fm = p.st("fmptd", [up(p, vlw, "%s e. LW" % VALs, [cx.H, cxq.H]), p.st("eqid", [], "%s = %s" % (HKy, HKy))], "( %s -> %s : %s --> LW )" % (cx.H, HKy, D2))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2), p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, HKy, FD, HKy, D2))],
              "( %s e. %s <-> %s : %s --> LW )" % (HKy, FD, HKy, D2))
    hdy = cx.st("mpbird", [fm, cx.st("a1i", [em], "( %s e. %s <-> %s : %s --> LW )" % (HKy, FD, HKy, D2))], "%s e. %s" % (HKy, FD))
    hd = cx.st("eqeltrrd", [cx.st("eqcomd", [hky], "%s = %s" % (HKy, HK)), hdy], "%s e. %s" % (HK, FD))
    x3 = cx.st("opelxpd", [cvl, mol], "<. %s , %s >. e. ( %s X. %s )" % (Cv, Mo, D2, D3))
    x2 = cx.st("opelxpd", [L(sS, "S e. %s" % D1), x3], "<. S , <. %s , %s >. >. e. ( %s X. ( %s X. %s ) )" % (Cv, Mo, D1, D2, D3))
    BIG = "( %s X. ( %s X. ( %s X. %s ) ) )" % (FD, D1, D2, D3)
    xin = cx.st("opelxpd", [hd, x2], "%s e. %s" % (XX, BIG))
    KCs = "( ( KCu ` %s ) ` <. (/) , %s >. )" % (dmK(K), XX)
    RD = "( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) )" % (XX, XX)
    k0 = cx.st("syl2anc", [xin, L(dk, "%s e. KEx" % dmK(K)), p.st("kcu0", [], "( ( %s e. %s /\\ %s e. KEx ) -> %s = %s )" % (XX, BIG, dmK(K), KCs, RD))], "%s = %s" % (KCs, RD))
    SCM = "<. S , <. %s , %s >. >." % (Cv, Mo)
    o1 = cx.st("a1i", [p.st("mp2an", [kh.mptex(p, HK), p.st("opex", [], "%s e. _V" % SCM), p.st("op1stg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = %s )" % (HK, SCM, XX, HK))],
                              "( 1st ` %s ) = %s" % (XX, HK))], "( 1st ` %s ) = %s" % (XX, HK))
    o2 = cx.st("a1i", [p.st("mp2an", [kh.mptex(p, HK), p.st("opex", [], "%s e. _V" % SCM), p.st("op2ndg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (HK, SCM, XX, SCM))],
                              "( 2nd ` %s ) = %s" % (XX, SCM))], "( 2nd ` %s ) = %s" % (XX, SCM))
    o3 = cx.st("syl2anc", [cx.st("elexd", [L(sS, "S e. %s" % D1)], "S e. _V"), cx.st("a1i", [p.st("opex", [], "<. %s , %s >. e. _V" % (Cv, Mo))], "<. %s , %s >. e. _V" % (Cv, Mo)),
                           p.st("op2ndg", [], "( ( S e. _V /\\ <. %s , %s >. e. _V ) -> ( 2nd ` %s ) = <. %s , %s >. )" % (Cv, Mo, SCM, Cv, Mo))], "( 2nd ` %s ) = <. %s , %s >." % (SCM, Cv, Mo))
    o4 = cx.st("syl2anc", [cx.st("elexd", [cvl], "%s e. _V" % Cv), cx.st("elexd", [mol], "%s e. _V" % Mo), p.st("op1stg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 1st ` <. %s , %s >. ) = %s )" % (Cv, Mo, Cv, Mo, Cv))],
               "( 1st ` <. %s , %s >. ) = %s" % (Cv, Mo, Cv))
    a1 = cx.st("fveq2d", [cx.st("fveq2d", [o2], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` %s )" % (XX, SCM))], "( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) = ( 1st ` ( 2nd ` %s ) )" % (XX, SCM))
    a2 = cx.st("eqtrd", [a1, cx.st("eqtrd", [cx.st("fveq2d", [o3], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , %s >. )" % (SCM, Cv, Mo)), o4], "( 1st ` ( 2nd ` %s ) ) = %s" % (SCM, Cv))],
               "( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) = %s" % (XX, Cv))
    rd = cx.st("fveq12d", [o1, a2], "%s = ( %s ` %s )" % (RD, HK, Cv))
    apy = cx.st("syl2anc", [cvl, cx.st("elexd", [vlw], "%s e. _V" % VALs),
                            p.st("fvmptg", [p.st("!cong", [], "( z = %s -> %s = %s )" % (Cv, VALs, VALs)), p.st("eqid", [], "%s = %s" % (HKy, HKy))],
                                 "( ( %s e. %s /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (Cv, D2, VALs, HKy, Cv, VALs))], "( %s ` %s ) = %s" % (HKy, Cv, VALs))
    ap = cx.st("eqtrd", [cx.st("fveq1d", [hky], "( %s ` %s ) = ( %s ` %s )" % (HK, Cv, HKy, Cv)), apy], "( %s ` %s ) = %s" % (HK, Cv, VALs))
    return cx.st("eqtrd", [cx.st("eqtrd", [k0, rd], "%s = ( %s ` %s )" % (KCs, HK, Cv)), ap], "%s = %s" % (KCs, VALs))


def gen_kfldcv():
    p = P("kfldcv", "v1: ` KTo ` 's value of field ` K ` at a tree is the conversion of the field's value in k42d's fields' valuation (the label's value, the child, or the child's conversion when the target former is auxiliary).")
    c = Ctx(p, KFLD_H)
    g = c.get
    sS, sT, sU, sZ, jM, g3, x1, ut = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm), g(G3), g("( 1st ` X ) = J"), g(UTD3)
    kF, vD, wD, fL = g("K e. %s" % fJ), g("V e. %s" % D2), g("W e. %s" % D2), g("F e. LW")
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    ordf = c.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    kO = c.st("syl2anc", [kF, fO, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    # GG ` K
    GK = "( %s ` K )" % GG
    gkv = p.st("ifex", [kh.mptex(p, KF), p.st("ax-mp", [p.st("lwex", [], "LW e. _V"), p.st("resiexg", [], "( LW e. _V -> %s e. _V )" % IL)], "%s e. _V" % IL)], "%s e. _V" % GGb("K"))
    gk = c.st("syl", [kO, p.st("fvmpt", [p.st("!cong", [], "( k' = K -> %s = %s )" % (GGb("k'"), GGb("K"))), p.st("eqid", [], "%s = %s" % (GG, GG)), gkv], "( K e. _om -> %s = %s )" % (GK, GGb("K")))], "%s = %s" % (GK, GGb("K")))
    FKs, F4s = FLDK("K", "V"), F42("K", "W")
    # ---------------------------------------------------------------- K not recursive
    cn = Ctx(p, (c.t, "-. K e. %s" % RPJ))
    Ln = lambda lab, st: up(p, lab, st, [c.H, cn.H])
    nk = cn.get("-. K e. %s" % RPJ)
    VQK = "( %s ` ( KSb ` <. %s , suc K >. ) )" % (VQX, fJ)
    fk1 = cn.st("iffalsed", [nk], "%s = %s" % (FKs, VQK))
    f41 = cn.st("iffalsed", [nk], "%s = %s" % (F4s, VQK))
    vq = kasm.apply(p, cn, "kmvqxt", KVQXT_H, KVQXT_CX, {})
    vqX = cg(p, cn, cn.st("simpld", [vq], VQXT1), Ln(x1, "( 1st ` X ) = J"), X1, "J", VQXT1)
    vsh = xtsh2(p, cn, BJ, Ln(bK, "%s e. KEx" % BJ), "Z", Ln(sZ, "Z e. %s" % D2), fJ, Ln(fO, "%s e. _om" % fJ), Ln(kpb, KPS(BJ, fJ)), UTt, Ln(ut, UTD3), VQX, vqX)
    vqD = cn.st("simpld", [vsh], "%s e. %s" % (VQX, D2))
    ksn = cn.st("simpld", [cn.st("syl2anc", [Ln(fO, "%s e. _om" % fJ), Ln(kF, "K e. %s" % fJ), p.st("ksbreg", [], "( ( %s e. _om /\\ K e. %s ) -> ( ( KSb ` <. %s , suc K >. ) e. %s /\\ ( KSb ` <. %s , suc ( KSb ` <. %s , suc K >. ) >. ) = K ) )" % (fJ, fJ, fJ, fJ, fJ, fJ))],
                                 "( ( KSb ` <. %s , suc K >. ) e. %s /\\ ( KSb ` <. %s , suc ( KSb ` <. %s , suc K >. ) >. ) = K )" % (fJ, fJ, fJ, fJ))], "( KSb ` <. %s , suc K >. ) e. %s" % (fJ, fJ))
    kso = cn.st("syl2anc", [ksn, Ln(fO, "%s e. _om" % fJ), p.st("elnn", [], "( ( ( KSb ` <. %s , suc K >. ) e. %s /\\ %s e. _om ) -> ( KSb ` <. %s , suc K >. ) e. _om )" % (fJ, fJ, fJ, fJ))], "( KSb ` <. %s , suc K >. ) e. _om" % fJ)
    vql = cn.st("ffvelcdmd", [cn.st("syl", [vqD, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (VQX, D2, VQX))], "%s : _om --> LW" % VQX), kso], "%s e. LW" % VQK)
    gn = cn.st("eqtrd", [Ln(gk, "%s = %s" % (GK, GGb("K"))), cn.st("iffalsed", [cn.st("intnanrd", [nk], "-. %s" % COND("K"))], "%s = %s" % (GGb("K"), IL))], "%s = %s" % (GK, IL))
    ap = cn.st("eqtrd", [cn.st("fveq1d", [gn], "( %s ` %s ) = ( %s ` %s )" % (GK, VQK, IL, VQK)), cn.st("syl", [vql, p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (VQK, IL, VQK, VQK))], "( %s ` %s ) = %s" % (IL, VQK, VQK))],
               "( %s ` %s ) = %s" % (GK, VQK, VQK))
    en = cn.st("eqtr4d", [fk1, cn.st("eqtrd", [cn.st("fveq2d", [f41], "( %s ` %s ) = ( %s ` %s )" % (GK, F4s, GK, VQK)), ap], "( %s ` %s ) = %s" % (GK, F4s, VQK))], "%s = ( %s ` %s )" % (FKs, GK, F4s))
    resn = cn.st("3jca", [en, cn.st("eqeltrd", [f41, vql], "%s e. LW" % F4s), cn.st("eqeltrd", [fk1, vql], "%s e. LW" % FKs)], KFLD_C)
    # ---------------------------------------------------------------- K recursive
    cr = Ctx(p, (c.t, "K e. %s" % RPJ))
    kR = cr.get("K e. %s" % RPJ)
    # proposition: both (/)
    cp = Ctx(p, (cr.t, PRs))
    Lp = lambda lab, st: up(p, lab, st, [c.H, cr.H, cp.H])
    pr = cp.get(PRs)
    kRp = up(p, kR, "K e. %s" % RPJ, [cr.H, cp.H])
    KCK = "( ( KCu ` %s ) ` <. %s , <. ( q' e. %s |-> ( if ( %s e. N , F , G ) \" { <. K , ( q' KTu %s ) >. } ) ) , <. S , <. V , T >. >. >. >. )" % (dmK("K"), NYK("K"), D2, TGK("D", "J", "K"), NYK("K"))
    KC4 = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. W , U >. >. >. >. )" % (dmK("K"), NYK("K"), CHFb("K", "q'"))
    IFK = "if ( %s , (/) , %s )" % (PRs, KCK)
    IF4 = "if ( %s , (/) , %s )" % (PRs, KC4)
    fkp = cp.st("eqtrd", [cp.st("iftrued", [kRp], "%s = %s" % (FKs, IFK)), cp.st("iftrued", [pr], "%s = (/)" % IFK)], "%s = (/)" % FKs)
    f4p = cp.st("eqtrd", [cp.st("iftrued", [kRp], "%s = %s" % (F4s, IF4)), cp.st("iftrued", [pr], "%s = (/)" % IF4)], "%s = (/)" % F4s)
    ncp = cp.st("intnand", [cp.st("intnanrd", [cp.st("notnotd", [pr], "-. -. %s" % PRs)], "-. ( -. %s /\\ -. %s e. N )" % (PRs, TGK("D", "J", "K")))], "-. %s" % COND("K"))
    gp = cp.st("eqtrd", [Lp(gk, "%s = %s" % (GK, GGb("K"))), cp.st("iffalsed", [ncp], "%s = %s" % (GGb("K"), IL))], "%s = %s" % (GK, IL))
    l0 = p.st("lw0", [], "(/) e. LW")
    ap0 = cp.st("eqtrd", [cp.st("fveq1d", [gp], "( %s ` (/) ) = ( %s ` (/) )" % (GK, IL)), cp.st("a1i", [p.st("ax-mp", [l0, p.st("fvresi", [], "( (/) e. LW -> ( %s ` (/) ) = (/) )" % IL)], "( %s ` (/) ) = (/)" % IL)], "( %s ` (/) ) = (/)" % IL)],
                "( %s ` (/) ) = (/)" % GK)
    ep = cp.st("eqtr4d", [fkp, cp.st("eqtrd", [cp.st("fveq2d", [f4p], "( %s ` %s ) = ( %s ` (/) )" % (GK, F4s, GK)), ap0], "( %s ` %s ) = (/)" % (GK, F4s))], "%s = ( %s ` %s )" % (FKs, GK, F4s))
    l0c = cp.st("a1i", [l0], "(/) e. LW")
    resp = cp.st("3jca", [ep, cp.st("eqeltrd", [f4p, l0c], "%s e. LW" % F4s), cp.st("eqeltrd", [fkp, l0c], "%s e. LW" % FKs)], KFLD_C)
    # not a proposition: KCu at no binders reads the branch <. K , (/) >.
    cq = Ctx(p, (cr.t, "-. %s" % PRs))
    chq = [c.H, cr.H, cq.H]
    Lq = lambda lab, st: up(p, lab, st, chq)
    npr = cq.get("-. %s" % PRs)
    kRq = up(p, kR, "K e. %s" % RPJ, [cr.H, cq.H])
    fkq = cq.st("eqtrd", [cq.st("iftrued", [kRq], "%s = %s" % (FKs, IFK)), cq.st("iffalsed", [npr], "%s = %s" % (IFK, KCK))], "%s = %s" % (FKs, KCK))
    f4q = cq.st("eqtrd", [cq.st("iftrued", [kRq], "%s = %s" % (F4s, IF4)), cq.st("iffalsed", [npr], "%s = %s" % (IF4, KC4))], "%s = %s" % (F4s, KC4))
    ny0 = rsp_at(p, cq, "k", "K", RPJ, lambda k: "%s = (/)" % NYK(k), Lq(g(V1), V1), kRq)
    KCK0 = KCK.replace(NYK("K"), "(/)")
    KC40 = KC4.replace(NYK("K"), "(/)")
    r1 = cq.st("syl", [ny0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (NYK("K"), KCK, KCK0))], "%s = %s" % (KCK, KCK0))
    r4 = cq.st("syl", [ny0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (NYK("K"), KC4, KC40))], "%s = %s" % (KC4, KC40))
    # the field's domain is an expression
    kss = c.st("syl2anc", [ordf, kF, p.st("ordelss", [], "( ( Ord %s /\\ K e. %s ) -> K C_ %s )" % (fJ, fJ, fJ))], "K C_ %s" % fJ)
    kps0 = c.st("sylc", [kss, kpb, p.st("ssralv", [], "( K C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "K")))], KPS(BJ, "K"))
    ksc = c.st("mpd", [kF, c.st("syl", [ordf, p.st("ordsucss", [], "( Ord %s -> ( K e. %s -> suc K C_ %s ) )" % (fJ, fJ, fJ))], "( K e. %s -> suc K C_ %s )" % (fJ, fJ))], "suc K C_ %s" % fJ)
    kps1 = c.st("sylc", [ksc, kpb, p.st("ssralv", [], "( suc K C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "suc K")))], KPS(BJ, "suc K"))
    dk = dm_kex(p, c, BJ, bK, "K", kO, kps0, kps1)
    assert dmK("K") == "( 1st ` ( 2nd ` ( ( KBd ` %s ) ` K ) ) )" % BJ


    HSELK = "if ( %s e. N , F , G )" % TGK("D", "J", "K")
    BVs = "( %s \" { <. K , (/) >. } )" % HSELK
    FB = "( F \" { <. K , (/) >. } )"
    TG = "%s e. N" % TGK("D", "J", "K")
    fbl = cq.st("syl", [Lq(fL, "F e. LW"), p.st("kuima", [], "( F e. LW -> %s e. LW )" % FB)], "%s e. LW" % FB)
    # (a) the target former is an original one: the child itself
    ca = Ctx(p, (cq.t, TG))
    La = lambda lab, st: up(p, lab, st, [cq.H, ca.H])
    bva = ca.st("imaeq1d", [ca.st("iftrued", [ca.get(TG)], "%s = F" % HSELK)], "%s = %s" % (BVs, FB))
    bvla = ca.st("eqeltrd", [bva, La(fbl, "%s e. LW" % FB)], "%s e. LW" % BVs)
    # (b) an auxiliary target: the child's conversion
    cb2 = Ctx(p, (cq.t, "-. %s" % TG))
    chb = chq + [cb2.H]
    Lb = lambda lab, st: up(p, lab, st, chb)
    Lbq = lambda lab, st: up(p, lab, st, [cq.H, cb2.H])
    bvb1 = cb2.st("imaeq1d", [cb2.st("iffalsed", [cb2.get("-. %s" % TG)], "%s = G" % HSELK)], "%s = ( G \" { <. K , (/) >. } )" % BVs)
    LAMG = "LamL x e. %s %s" % (BRX, KTO("( F \" { x } )"))
    bvb2 = cb2.st("imaeq1d", [Lb(g(GDEF), GDEF)], "( G \" { <. K , (/) >. } ) = ( %s \" { <. K , (/) >. } )" % LAMG)
    br = rsp_at(p, cb2, "k", "K", RPJ, lambda k: "<. %s , (/) >. e. %s" % (k, BRX), Lb(g(BRH), BRH), up(p, kRq, "K e. %s" % RPJ, [cq.H, cb2.H]))
    bvb3 = cb2.st("syl", [br, p.st("lamlbeta", [p.st("!cong", [], "( x = <. K , (/) >. -> %s = %s )" % (KTO("( F \" { x } )"), KTO(FB)))],
                                   "( <. K , (/) >. e. %s -> ( %s \" { <. K , (/) >. } ) = %s )" % (BRX, LAMG, KTO(FB)))], "( %s \" { <. K , (/) >. } ) = %s" % (LAMG, KTO(FB)))
    bvb = cb2.st("eqtrd", [cb2.st("eqtrd", [bvb1, bvb2], "%s = ( %s \" { <. K , (/) >. } )" % (BVs, LAMG)), bvb3], "%s = %s" % (BVs, KTO(FB)))
    ftr = rsp_at(p, cb2, "b", "<. K , (/) >.", BRX, lambda b: "( F \" { %s } ) e. %s" % (b, TREES), Lb(g(TRH), TRH), br)
    V3a = "( D e. _V /\\ S e. _V /\\ T e. _V )"
    V3b = "( Z e. _V /\\ N e. _V /\\ M e. _V )"
    v3a = cb2.st("3jca", [Lb(g("D e. _V"), "D e. _V"), cb2.st("elexd", [Lb(sS, "S e. %s" % D1)], "S e. _V"), cb2.st("elexd", [Lb(sT, "T e. %s" % D3)], "T e. _V")], V3a)
    v3b = cb2.st("3jca", [cb2.st("elexd", [Lb(sZ, "Z e. %s" % D2)], "Z e. _V"), Lb(g("N e. _V"), "N e. _V"), Lb(g("M e. _V"), "M e. _V")], V3b)
    ktl = cb2.st("syl2anc", [cb2.st("jca", [v3a, v3b], "( %s /\\ %s )" % (V3a, V3b)), ftr,
                             p.st("ktolw", [], "( ( ( %s /\\ %s ) /\\ %s e. %s ) -> %s e. LW )" % (V3a, V3b, FB, TREES, KTO(FB)))], "%s e. LW" % KTO(FB))
    bvlb = cb2.st("eqeltrd", [bvb, ktl], "%s e. LW" % BVs)
    bvl = p.st("pm2.61dan", [bvla, bvlb], "( %s -> %s e. LW )" % (cq.H, BVs))
    # the values of the two fields
    kt = p.st("ax-mp", [p.st("vex", [], "q' e. _V"), p.st("ktu0", [], "( q' e. _V -> ( q' KTu (/) ) = (/) )")], "( q' KTu (/) ) = (/)")
    HSEL0, BVs0 = HSELK.replace(NYK("K"), "(/)"), BVs.replace(NYK("K"), "(/)")
    bv0 = cq.st("syl", [ny0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (NYK("K"), BVs, BVs0))], "%s = %s" % (BVs, BVs0))
    bvl0 = cq.st("eqeltrrd", [bv0, bvl], "%s e. LW" % BVs0)
    MK0 = "( q' e. %s |-> ( %s \" { <. K , ( q' KTu (/) ) >. } ) )" % (D2, HSEL0)
    MK1 = "( q' e. %s |-> %s )" % (D2, BVs0)
    MF0 = "( q' e. %s |-> ( F \" { <. K , ( q' KTu (/) ) >. } ) )" % D2
    MF1 = "( q' e. %s |-> %s )" % (D2, FB)
    assert MK0 in KCK0 and MF0 in KC40
    KCK1, KC41 = KCK0.replace(MK0, MK1), KC40.replace(MF0, MF1)
    imk = p.st("ax-mp", [kt, p.st("!cong", [], "( ( q' KTu (/) ) = (/) -> ( %s \" { <. K , ( q' KTu (/) ) >. } ) = %s )" % (HSEL0, BVs0))], "( %s \" { <. K , ( q' KTu (/) ) >. } ) = %s" % (HSEL0, BVs0))
    mqk = p.st("mpteq2ia", [p.st("a1i", [imk], "( q' e. %s -> ( %s \" { <. K , ( q' KTu (/) ) >. } ) = %s )" % (D2, HSEL0, BVs0))], "%s = %s" % (MK0, MK1))
    imf = p.st("ax-mp", [kt, p.st("!cong", [], "( ( q' KTu (/) ) = (/) -> ( F \" { <. K , ( q' KTu (/) ) >. } ) = %s )" % FB)], "( F \" { <. K , ( q' KTu (/) ) >. } ) = %s" % FB)
    mqf = p.st("mpteq2ia", [p.st("a1i", [imf], "( q' e. %s -> ( F \" { <. K , ( q' KTu (/) ) >. } ) = %s )" % (D2, FB))], "%s = %s" % (MF0, MF1))
    r2 = cq.st("a1i", [p.st("ax-mp", [mqk, p.st("!cong", [], "( %s = %s -> %s = %s )" % (MK0, MK1, KCK0, KCK1))], "%s = %s" % (KCK0, KCK1))], "%s = %s" % (KCK0, KCK1))
    r5 = cq.st("a1i", [p.st("ax-mp", [mqf, p.st("!cong", [], "( %s = %s -> %s = %s )" % (MF0, MF1, KC40, KC41))], "%s = %s" % (KC40, KC41))], "%s = %s" % (KC40, KC41))
    kk = kcu0c(p, sS, dk, cq, chq, BVs0, bvl0, "V", Lq(vD, "V e. %s" % D2), "T", Lq(sT, "T e. %s" % D3))
    kk4 = kcu0c(p, sS, dk, cq, chq, FB, fbl, "W", Lq(wD, "W e. %s" % D2), "U", Lq(sU, "U e. %s" % D3))
    fkv = cq.st("eqtr4d", [cq.st("eqtrd", [cq.st("eqtrd", [cq.st("eqtrd", [fkq, r1], "%s = %s" % (FKs, KCK0)), r2], "%s = %s" % (FKs, KCK1)), kk], "%s = %s" % (FKs, BVs0)), bv0], "%s = %s" % (FKs, BVs))
    f4v = cq.st("eqtrd", [cq.st("eqtrd", [cq.st("eqtrd", [f4q, r4], "%s = %s" % (F4s, KC40)), r5], "%s = %s" % (F4s, KC41)), kk4], "%s = %s" % (F4s, FB))
    f4l = cq.st("eqeltrd", [f4v, fbl], "%s e. LW" % F4s)
    fkl = cq.st("eqeltrd", [fkv, bvl], "%s e. LW" % FKs)
    # (a) the conversion is the identity
    nca = ca.st("intnand", [ca.st("intnand", [ca.st("notnotd", [ca.get(TG)], "-. -. %s" % TG)], "-. ( -. %s /\\ -. %s )" % (PRs, TG))], "-. %s" % COND("K"))
    ga = ca.st("eqtrd", [up(p, gk, "%s = %s" % (GK, GGb("K")), chq + [ca.H]), ca.st("iffalsed", [nca], "%s = %s" % (GGb("K"), IL))], "%s = %s" % (GK, IL))
    apa = ca.st("eqtrd", [ca.st("eqtrd", [ca.st("fveq2d", [La(f4v, "%s = %s" % (F4s, FB))], "( %s ` %s ) = ( %s ` %s )" % (GK, F4s, GK, FB)), ca.st("fveq1d", [ga], "( %s ` %s ) = ( %s ` %s )" % (GK, FB, IL, FB))],
                                    "( %s ` %s ) = ( %s ` %s )" % (GK, F4s, IL, FB)),
                          ca.st("syl", [La(fbl, "%s e. LW" % FB), p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (FB, IL, FB, FB))], "( %s ` %s ) = %s" % (IL, FB, FB))], "( %s ` %s ) = %s" % (GK, F4s, FB))
    ea = ca.st("eqtr4d", [ca.st("eqtrd", [La(fkv, "%s = %s" % (FKs, BVs)), bva], "%s = %s" % (FKs, FB)), apa], "%s = ( %s ` %s )" % (FKs, GK, F4s))
    resa = ca.st("3jca", [ea, La(f4l, "%s e. LW" % F4s), La(fkl, "%s e. LW" % FKs)], KFLD_C)
    # (b) the conversion is KTo
    cb_ = cb2.st("jca", [up(p, kRq, "K e. %s" % RPJ, [cq.H, cb2.H]), cb2.st("jca", [up(p, npr, "-. %s" % PRs, [cq.H, cb2.H]), cb2.get("-. %s" % TG)], "( -. %s /\\ -. %s )" % (PRs, TG))], COND("K"))
    gb = cb2.st("eqtrd", [Lb(gk, "%s = %s" % (GK, GGb("K"))), cb2.st("iftrued", [cb_], "%s = %s" % (GGb("K"), KF))], "%s = %s" % (GK, KF))
    kfa = cb2.st("syl2anc", [Lbq(fbl, "%s e. LW" % FB), cb2.st("a1i", [p.st("fvex", [], "%s e. _V" % KTO(FB))], "%s e. _V" % KTO(FB)),
                             p.st("fvmptg", [p.st("!cong", [], "( w' = %s -> %s = %s )" % (FB, KTO("w'"), KTO(FB))), p.st("eqid", [], "%s = %s" % (KF, KF))],
                                  "( ( %s e. LW /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (FB, KTO(FB), KF, FB, KTO(FB)))], "( %s ` %s ) = %s" % (KF, FB, KTO(FB)))
    apb = cb2.st("eqtrd", [cb2.st("eqtrd", [cb2.st("fveq2d", [Lbq(f4v, "%s = %s" % (F4s, FB))], "( %s ` %s ) = ( %s ` %s )" % (GK, F4s, GK, FB)), cb2.st("fveq1d", [gb], "( %s ` %s ) = ( %s ` %s )" % (GK, FB, KF, FB))],
                                      "( %s ` %s ) = ( %s ` %s )" % (GK, F4s, KF, FB)), kfa], "( %s ` %s ) = %s" % (GK, F4s, KTO(FB)))
    eb = cb2.st("eqtr4d", [cb2.st("eqtrd", [Lbq(fkv, "%s = %s" % (FKs, BVs)), bvb], "%s = %s" % (FKs, KTO(FB))), apb], "%s = ( %s ` %s )" % (FKs, GK, F4s))
    resb = cb2.st("3jca", [eb, Lbq(f4l, "%s e. LW" % F4s), Lbq(fkl, "%s e. LW" % FKs)], KFLD_C)
    resq = p.st("pm2.61dan", [resa, resb], "( %s -> %s )" % (cq.H, KFLD_C))
    resr = p.st("pm2.61dan", [resp, resq], "( %s -> %s )" % (cr.H, KFLD_C))
    p.st("pm2.61dan", [resr, resn], "( %s -> %s )" % (c.H, KFLD_C))
    p.done()


def seq_step(p, c, MPF, FLDf, n, nO):
    """( c.H -> ( seqom ( MPF , Z ) ` suc n ) = ( ( seqom ( MPF , Z ) ` n ) KCons FLDf ( n , ( seqom ( MPF , Z ) ` n ) ) ) )"""
    SEQ = "seqom ( %s , Z )" % MPF
    Sn, Ss = "( %s ` %s )" % (SEQ, n), "( %s ` suc %s )" % (SEQ, n)
    sq = c.st("syl", [nO, p.st("seqomsuc", [p.st("eqid", [], "%s = %s" % (SEQ, SEQ))], "( %s e. _om -> %s = ( %s %s %s ) )" % (n, Ss, n, MPF, Sn))], "%s = ( %s %s %s )" % (Ss, n, MPF, Sn))
    GKw = "( w KCons %s )" % FLDf(n, "w")
    GKq = "( %s KCons %s )" % (Sn, FLDf(n, Sn))
    Tw = lambda x, gk: "( %s e. _om -> ( %s %s %s ) = %s )" % (n, n, MPF, x, gk)
    ow = p.st("ovmpog", [p.st("!cong", [], "( e = %s -> ( c KCons %s ) = ( c KCons %s ) )" % (n, FLDf("e", "c"), FLDf(n, "c"))),
                         p.st("!cong", [], "( c = w -> ( c KCons %s ) = %s )" % (FLDf(n, "c"), GKw)), p.st("eqid", [], "%s = %s" % (MPF, MPF))],
              "( ( %s e. _om /\\ w e. _V /\\ %s e. _V ) -> ( %s %s w ) = %s )" % (n, GKw, n, MPF, GKw))
    tw = p.st("mp3an23", [p.st("vex", [], "w e. _V"), p.st("ovex", [], "%s e. _V" % GKw), ow], Tw("w", GKw))
    tz = p.st("vtoclg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (Sn, Tw("w", GKw), Tw(Sn, GKq))), tw], "( %s e. _V -> %s )" % (Sn, Tw(Sn, GKq)))
    tz2 = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % Sn), tz], Tw(Sn, GKq))
    return c.st("eqtrd", [sq, c.st("syl", [nO, tz2], "( %s %s %s ) = %s" % (n, MPF, Sn, GKq))], "%s = %s" % (Ss, GKq))


KZLCV_H = (KZL_CTX, EXT)


def gen_kzlcv():
    p = P("kzlcv", "v1: ` KTo ` 's fields' valuation at a tree is the conversion of k42d's fields' valuation by ` GG ` (the children's conversions at the recursive fields with an auxiliary target).")
    H = tstr(KZLCV_H)
    CL = lambda m: "( %s = %s /\\ ( %s e. %s /\\ %s e. %s ) )" % (ZLK(m), CVG(m, ZLn(m)), ZLK(m), D2, ZLn(m), D2)
    PSI = lambda m: "( %s -> ( %s C_ %s -> %s ) )" % (H, m, fJ, CL(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI("m"), PSI(v))) for v in ("(/)", "n", "suc n", fJ)]
    # base
    c = Ctx(p, KZLCV_H)
    g = c.get
    sZ = g("Z e. %s" % D2)
    zV = c.st("elexd", [sZ], "Z e. _V")
    zk0 = c.st("syl", [zV, p.st("seqom0g", [p.st("eqid", [], "seqom ( %s , Z ) = seqom ( %s , Z )" % (MPFK, MPFK))], "( Z e. _V -> %s = Z )" % ZLK("(/)"))], "%s = Z" % ZLK("(/)"))
    zn0 = c.st("syl", [zV, p.st("seqom0g", [p.st("eqid", [], "seqom ( %s , Z ) = seqom ( %s , Z )" % (MPF42, MPF42))], "( Z e. _V -> %s = Z )" % ZLn("(/)"))], "%s = Z" % ZLn("(/)"))
    IF0 = "if ( i e. (/) , ( ( %s ` ( KSb ` <. (/) , suc i >. ) ) ` ( Z ` i ) ) , ( Z ` i ) )" % GG
    if0 = p.st("ax-mp", [p.st("noel", [], "-. i e. (/)"), p.st("iffalse", [], "( -. i e. (/) -> %s = ( Z ` i ) )" % IF0)], "%s = ( Z ` i )" % IF0)
    mq = p.st("mpteq2ia", [p.st("a1i", [if0], "( i e. _om -> %s = ( Z ` i ) )" % IF0)], "%s = ( i e. _om |-> ( Z ` i ) )" % CVG("(/)", "Z"))
    zf = c.st("ffnd", [c.st("syl", [sZ, p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW")], "Z Fn _om")
    z5 = c.st("sylib", [zf, p.st("dffn5", [], "( Z Fn _om <-> Z = ( i e. _om |-> ( Z ` i ) ) )")], "Z = ( i e. _om |-> ( Z ` i ) )")
    cvz = c.st("eqtr4d", [c.st("a1i", [mq], "%s = ( i e. _om |-> ( Z ` i ) )" % CVG("(/)", "Z")), z5], "%s = Z" % CVG("(/)", "Z"))
    cvn = c.st("eqtrd", [c.st("syl", [zn0, p.st("!cong", [], "( %s = Z -> %s = %s )" % (ZLn("(/)"), CVG("(/)", ZLn("(/)")), CVG("(/)", "Z")))], "%s = %s" % (CVG("(/)", ZLn("(/)")), CVG("(/)", "Z"))), cvz],
                "%s = Z" % CVG("(/)", ZLn("(/)")))
    e0 = c.st("eqtr4d", [zk0, cvn], "%s = %s" % (ZLK("(/)"), CVG("(/)", ZLn("(/)"))))
    d0 = c.st("jca", [c.st("eqeltrd", [zk0, sZ], "%s e. %s" % (ZLK("(/)"), D2)), c.st("eqeltrd", [zn0, sZ], "%s e. %s" % (ZLn("(/)"), D2))], "( %s e. %s /\\ %s e. %s )" % (ZLK("(/)"), D2, ZLn("(/)"), D2))
    base = c.st("a1d", [c.st("jca", [e0, d0], CL("(/)"))], "( (/) C_ %s -> %s )" % (fJ, CL("(/)")))
    # step
    cs = Ctx(p, (("n e. _om", PSI("n")), (KZLCV_H, "suc n C_ %s" % fJ)))
    gs = cs.get
    nO, ss = gs("n e. _om"), gs("suc n C_ %s" % fJ)
    nsf = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "n C_ suc n")], "n C_ suc n"), ss], "n C_ %s" % fJ)
    ih = cs.st("mpd", [nsf, cs.st("mpd", [gs(H), gs(PSI("n"))], "( n C_ %s -> %s )" % (fJ, CL("n")))], CL("n"))
    nF = cs.st("mpd", [ss, cs.st("syl", [nO, p.st("sucssel", [], "( n e. _om -> ( suc n C_ %s -> n e. %s ) )" % (fJ, fJ))], "( suc n C_ %s -> n e. %s )" % (fJ, fJ))], "n e. %s" % fJ)
    ihe = cs.st("simpld", [ih], "%s = %s" % (ZLK("n"), CVG("n", ZLn("n"))))
    ihk = cs.st("simprld", [ih], "%s e. %s" % (ZLK("n"), D2))
    ihn = cs.st("simprrd", [ih], "%s e. %s" % (ZLn("n"), D2))
    mS = {"K": "n", "V": ZLK("n"), "W": ZLn("n")}
    kf = kasm.apply(p, cs, "kfldcv", tinst(KFLD_H, mS), tsub(KFLD_C, mS), {"n e. %s" % fJ: nF, "%s e. %s" % (ZLK("n"), D2): ihk, "%s e. %s" % (ZLn("n"), D2): ihn})
    FKn, F4n = FLDK("n", ZLK("n")), F42("n", ZLn("n"))
    GN = "( ( %s ` n ) ` %s )" % (GG, F4n)
    kfe = cs.st("simp1d", [kf], "%s = %s" % (FKn, GN))
    kf4 = cs.st("simp2d", [kf], "%s e. LW" % F4n)
    kfk = cs.st("simp3d", [kf], "%s e. LW" % FKn)
    zk = seq_step(p, cs, MPFK, FLDK, "n", nO)
    zn = seq_step(p, cs, MPF42, F42, "n", nO)
    s1 = cs.st("eqtrd", [cs.st("eqtrd", [zk, cs.st("oveq2d", [kfe], "( %s KCons %s ) = ( %s KCons %s )" % (ZLK("n"), FKn, ZLK("n"), GN))], "%s = ( %s KCons %s )" % (ZLK("suc n"), ZLK("n"), GN)),
                         cs.st("oveq1d", [ihe], "( %s KCons %s ) = ( %s KCons %s )" % (ZLK("n"), GN, CVG("n", ZLn("n")), GN))], "%s = ( %s KCons %s )" % (ZLK("suc n"), CVG("n", ZLn("n")), GN))
    ZC = "( %s KCons %s )" % (ZLn("n"), F4n)
    kc = cs.st("syl3anc", [nO, cs.st("a1i", [p.st("fvex", [], "%s e. _V" % ZLn("n"))], "%s e. _V" % ZLn("n")), cs.st("elexd", [kf4], "%s e. _V" % F4n),
                           p.st("kcvcons", [], "( ( n e. _om /\\ %s e. _V /\\ %s e. _V ) -> %s = ( %s KCons %s ) )" % (ZLn("n"), F4n, CVG("suc n", ZC), CVG("n", ZLn("n")), GN))],
               "%s = ( %s KCons %s )" % (CVG("suc n", ZC), CVG("n", ZLn("n")), GN))
    cz = cs.st("syl", [zn, p.st("!cong", [], "( %s = %s -> %s = %s )" % (ZLn("suc n"), ZC, CVG("suc n", ZLn("suc n")), CVG("suc n", ZC)))], "%s = %s" % (CVG("suc n", ZLn("suc n")), CVG("suc n", ZC)))
    es = cs.st("eqtr4d", [s1, cs.st("eqtrd", [cz, kc], "%s = ( %s KCons %s )" % (CVG("suc n", ZLn("suc n")), CVG("n", ZLn("n")), GN))], "%s = %s" % (ZLK("suc n"), CVG("suc n", ZLn("suc n"))))
    dk = cs.st("eqeltrd", [zk, cs.st("syl2anc", [ihk, kfk, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> ( %s KCons %s ) e. %s )" % (ZLK("n"), D2, FKn, ZLK("n"), FKn, D2))],
                                     "( %s KCons %s ) e. %s" % (ZLK("n"), FKn, D2))], "%s e. %s" % (ZLK("suc n"), D2))
    dn = cs.st("eqeltrd", [zn, cs.st("syl2anc", [ihn, kf4, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (ZLn("n"), D2, F4n, ZC, D2))], "%s e. %s" % (ZC, D2))],
                "%s e. %s" % (ZLn("suc n"), D2))
    cls = cs.st("jca", [es, cs.st("jca", [dk, dn], "( %s e. %s /\\ %s e. %s )" % (ZLK("suc n"), D2, ZLn("suc n"), D2))], CL("suc n"))
    s1_ = p.st("ex", [cls], "( ( n e. _om /\\ %s ) -> ( ( %s /\\ suc n C_ %s ) -> %s ) )" % (PSI("n"), H, fJ, CL("suc n")))
    s2 = p.st("expd", [s1_], "( ( n e. _om /\\ %s ) -> %s )" % (PSI("n"), PSI("suc n")))
    stp = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PSI("n"), PSI("suc n")))
    fin = p.st("finds", f + [base, stp], "( %s e. _om -> %s )" % (fJ, PSI(fJ)))
    fO = g3_at(p, c, "J", g("J e. %s" % Mm), g(G3))[0]
    q = c.st("mpd", [g(H), c.st("syl", [fO, fin], PSI(fJ))], "( %s C_ %s -> %s )" % (fJ, fJ, CL(fJ)))
    r = c.st("mpi", [p.st("ssid", [], "%s C_ %s" % (fJ, fJ)), q], CL(fJ))
    c.st("simpld", [r], "%s = %s" % (ZLK(fJ), CVG(fJ, ZLn(fJ))))
    p.done()


if __name__ == "__main__":
    gen_kfldcv()
    gen_kzlcv()
    open("k64a.msrc", "w").write("\n".join(kh.L) + "\n")
