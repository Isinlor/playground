#!/usr/bin/env python3
"""v2 (k92, third part): ` KTw ` 's fields' valuation at a tree, as k64a's
for ` KTo ` , with the conversion of the children an abstract map ` Q `
with values in ` LW ` on the block's trees ( ` G ` : the children's images
under ` Q ` ): the conversion ` CV ` of k42d's fields' valuation under the
family ` GW ` : at a recursive field whose target is the constructor's own
former the constant ` (/) ` (the container's recursion), at another
recursive field whose target former is auxiliary (index ` N ` or later; not
in a proposition) ` w |-> ( Q ` w ) ` on ` LW ` , elsewhere the identity on
` LW ` .  v1: every recursive field has no binders.  kfldcw: one field;
kzlcw: the valuation, by induction on the fields.  Writes k92c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, KPS, up, trep
from k13c import rsp_at
from k40a import mpr, TGK, MRP
from k40b import UTD3
from k40c import G3, KVQXT_H, g3_at
from k42c import KVQXT_CX, X1, VQXT1, cg, BJ, UTt
from k42d import KZL_CTX, MPF as MPF42, FLDgb, ZLn, RPJ, fJ, dmK, NYK, PRs, VQX, CHFb, BRX, dm_kex, Mm
from k24n import xtsh2
from k42a import mvrbg
import k92a
from k63a import CV
from k64a import kcu0c, seq_step
del kh.L[:]

TREES = mvrbg("D", "S", "T", "T", "Z", lambda x: "(/)", lambda x: "(/)", lambda x: "(/)", "(/)", SGo="S", PZo="Z")["TREES"]
_gJ = mvrbg("D", "S", "T", "T", "Z", lambda x: "(/)", lambda x: "(/)", lambda x: "(/)", "(/)", SGo="S", PZo="Z", lab="X", Jo="J")
assert _gJ["fJ"] == fJ and _gJ["PR"] == PRs and MRP("D", "J") == RPJ
OJ = mpr("D")["O"]("J")


def FLDKW(e, c):
    """KTw's field e at the valuation c (J-form: the label X of constructor J, children F, conversions G)"""
    DMc = dmK(e)
    NYc = NYK(e)
    HSEL = "if ( %s e. N , F , G )" % TGK("D", "J", e)
    return ("if ( %s e. %s , if ( %s , (/) , if ( %s = %s , (/) , ( ( KCu ` %s ) ` <. %s , <. ( q' e. %s |-> ( %s \" { <. %s , ( q' KTu %s ) >. } ) ) , <. S , <. %s , T >. >. >. >. ) ) ) , ( ( KMvq ` %s ) ` ( KSb ` <. %s , suc %s >. ) ) )"
            % (e, RPJ, PRs, TGK("D", "J", e), OJ, DMc, NYc, D2, HSEL, e, NYc, c, _gJ["LAB"], fJ, e))


_fld = trep(trep(trep(k92a.KTWparts("D", "S", "T", "Z", "N", "M", "K")["FLD"], "a", "X"), "f", "F"), "g", "G")
assert trep(FLDKW("e", "c"), "J", "( 1st ` X )") == _fld

MPFK = "( e e. _om , c e. _V |-> ( c KCons %s ) )" % FLDKW("e", "c")
ZLK = lambda n: "( seqom ( %s , Z ) ` %s )" % (MPFK, n)
F42 = lambda n, c: FLDgb(n, c, "q'")
COND = lambda k: "( %s e. %s /\\ ( -. %s /\\ -. %s e. N ) )" % (k, RPJ, PRs, TGK("D", "J", k))
SC = lambda k: "( %s e. %s /\\ %s = %s )" % (k, RPJ, TGK("D", "J", k), OJ)
C0 = "( w' e. LW |-> (/) )"
KF = "( w' e. LW |-> ( Q ` w' ) )"
IL = "( _I |` LW )"
IFC = lambda k: "if ( %s , %s , %s )" % (COND(k), KF, IL)
GGb = lambda k: "if ( %s , %s , %s )" % (SC(k), C0, IFC(k))
GG = "( k' e. _om |-> %s )" % GGb("k'")
CVG = lambda K, z: trep(CV(K, z), "G", GG)

V1 = "A. k e. %s %s = (/)" % (RPJ, NYK("k"))
GDEF = "G = LamL x e. %s ( Q ` ( F \" { x } ) )" % BRX
BRH = "A. k e. %s <. k , (/) >. e. %s" % (RPJ, BRX)
TRH = "A. b e. %s ( F \" { b } ) e. %s" % (BRX, TREES)
QLW = "A. w e. %s ( Q ` w ) e. LW" % TREES
EXT = ((V1, GDEF), (BRH, TRH), QLW)
KFLD_H = (KZL_CTX, EXT, ("K e. %s" % fJ, "V e. %s" % D2, "W e. %s" % D2))
KFLD_C = "( %s = ( ( %s ` K ) ` %s ) /\\ %s e. LW /\\ %s e. LW )" % (FLDKW("K", "V"), GG, F42("K", "W"), F42("K", "W"), FLDKW("K", "V"))
assert "Q" not in tstr(KZL_CTX).split()


def gen_kfldcw():
    p = P("kfldcw", "v1: ` KTw ` 's value of field ` K ` at a tree is the conversion of the field's value in k42d's fields' valuation (the label's value, the child, the child's image under ` Q ` when the target former is auxiliary, or ` (/) ` when it is the constructor's own former).")
    c = Ctx(p, KFLD_H)
    g = c.get
    sS, sT, sU, sZ, jM, g3, x1, ut = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm), g(G3), g("( 1st ` X ) = J"), g(UTD3)
    kF, vD, wD, fL = g("K e. %s" % fJ), g("V e. %s" % D2), g("W e. %s" % D2), g("F e. LW")
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    ordf = c.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    kO = c.st("syl2anc", [kF, fO, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    GK = "( %s ` K )" % GG
    ilv = p.st("ax-mp", [p.st("lwex", [], "LW e. _V"), p.st("resiexg", [], "( LW e. _V -> %s e. _V )" % IL)], "%s e. _V" % IL)
    gkv = p.st("ifex", [kh.mptex(p, C0), p.st("ifex", [kh.mptex(p, KF), ilv], "%s e. _V" % IFC("K"))], "%s e. _V" % GGb("K"))
    gk = c.st("syl", [kO, p.st("fvmpt", [p.st("!cong", [], "( k' = K -> %s = %s )" % (GGb("k'"), GGb("K"))), p.st("eqid", [], "%s = %s" % (GG, GG)), gkv], "( K e. _om -> %s = %s )" % (GK, GGb("K")))], "%s = %s" % (GK, GGb("K")))
    FKs, F4s = FLDKW("K", "V"), F42("K", "W")
    l0 = p.st("lw0", [], "(/) e. LW")
    il0 = p.st("ax-mp", [l0, p.st("fvresi", [], "( (/) e. LW -> ( %s ` (/) ) = (/) )" % IL)], "( %s ` (/) ) = (/)" % IL)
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
    gn1 = cn.st("iffalsed", [cn.st("intnanrd", [nk], "-. %s" % SC("K"))], "%s = %s" % (GGb("K"), IFC("K")))
    gn2 = cn.st("iffalsed", [cn.st("intnanrd", [nk], "-. %s" % COND("K"))], "%s = %s" % (IFC("K"), IL))
    gn = cn.st("eqtrd", [Ln(gk, "%s = %s" % (GK, GGb("K"))), cn.st("eqtrd", [gn1, gn2], "%s = %s" % (GGb("K"), IL))], "%s = %s" % (GK, IL))
    ap = cn.st("eqtrd", [cn.st("fveq1d", [gn], "( %s ` %s ) = ( %s ` %s )" % (GK, VQK, IL, VQK)), cn.st("syl", [vql, p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (VQK, IL, VQK, VQK))], "( %s ` %s ) = %s" % (IL, VQK, VQK))],
               "( %s ` %s ) = %s" % (GK, VQK, VQK))
    en = cn.st("eqtr4d", [fk1, cn.st("eqtrd", [cn.st("fveq2d", [f41], "( %s ` %s ) = ( %s ` %s )" % (GK, F4s, GK, VQK)), ap], "( %s ` %s ) = %s" % (GK, F4s, VQK))], "%s = ( %s ` %s )" % (FKs, GK, F4s))
    resn = cn.st("3jca", [en, cn.st("eqeltrd", [f41, vql], "%s e. LW" % F4s), cn.st("eqeltrd", [fk1, vql], "%s e. LW" % FKs)], KFLD_C)
    # ---------------------------------------------------------------- K recursive
    cr = Ctx(p, (c.t, "K e. %s" % RPJ))
    kR = cr.get("K e. %s" % RPJ)
    KCK = "( ( KCu ` %s ) ` <. %s , <. ( q' e. %s |-> ( if ( %s e. N , F , G ) \" { <. K , ( q' KTu %s ) >. } ) ) , <. S , <. V , T >. >. >. >. )" % (dmK("K"), NYK("K"), D2, TGK("D", "J", "K"), NYK("K"))
    KC4 = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. W , U >. >. >. >. )" % (dmK("K"), NYK("K"), CHFb("K", "q'"))
    SELF = "%s = %s" % (TGK("D", "J", "K"), OJ)
    IFS = "if ( %s , (/) , %s )" % (SELF, KCK)
    IFK = "if ( %s , (/) , %s )" % (PRs, IFS)
    IF4 = "if ( %s , (/) , %s )" % (PRs, KC4)
    # proposition: both (/) ; GW ` K is the constant (/) or the identity there
    cp = Ctx(p, (cr.t, PRs))
    Lp = lambda lab, st: up(p, lab, st, [c.H, cr.H, cp.H])
    pr = cp.get(PRs)
    kRp = up(p, kR, "K e. %s" % RPJ, [cr.H, cp.H])
    fkp = cp.st("eqtrd", [cp.st("iftrued", [kRp], "%s = %s" % (FKs, IFK)), cp.st("iftrued", [pr], "%s = (/)" % IFK)], "%s = (/)" % FKs)
    f4p = cp.st("eqtrd", [cp.st("iftrued", [kRp], "%s = %s" % (F4s, IF4)), cp.st("iftrued", [pr], "%s = (/)" % IF4)], "%s = (/)" % F4s)
    ncp = cp.st("intnand", [cp.st("intnanrd", [cp.st("notnotd", [pr], "-. -. %s" % PRs)], "-. ( -. %s /\\ -. %s e. N )" % (PRs, TGK("D", "J", "K")))], "-. %s" % COND("K"))
    IF3 = "if ( %s , %s , %s )" % (SC("K"), C0, IL)
    gp = cp.st("eqtrd", [Lp(gk, "%s = %s" % (GK, GGb("K"))), cp.st("ifeq2d", [cp.st("iffalsed", [ncp], "%s = %s" % (IFC("K"), IL))], "%s = %s" % (GGb("K"), IF3))], "%s = %s" % (GK, IF3))
    c00 = p.st("mp2an", [l0, p.st("0ex", [], "(/) e. _V"), p.st("fvmptg", [p.st("!cong", [], "( w' = (/) -> (/) = (/) )"), p.st("eqid", [], "%s = %s" % (C0, C0))],
                                                                       "( ( (/) e. LW /\\ (/) e. _V ) -> ( %s ` (/) ) = (/) )" % C0)], "( %s ` (/) ) = (/)" % C0)
    fi = p.st("iffv", [], "( %s ` (/) ) = if ( %s , ( %s ` (/) ) , ( %s ` (/) ) )" % (IF3, SC("K"), C0, IL))
    IFE = "if ( %s , ( %s ` (/) ) , ( %s ` (/) ) ) = if ( %s , (/) , (/) )" % (SC("K"), C0, IL, SC("K"))
    i12 = p.st("mp2an", [c00, il0, p.st("ifeq12", [], "( ( ( %s ` (/) ) = (/) /\\ ( %s ` (/) ) = (/) ) -> %s )" % (C0, IL, IFE))], IFE)
    f3 = p.st("eqtri", [fi, i12], "( %s ` (/) ) = if ( %s , (/) , (/) )" % (IF3, SC("K")))
    f3 = p.st("eqtri", [f3, p.st("ifid", [], "if ( %s , (/) , (/) ) = (/)" % SC("K"))], "( %s ` (/) ) = (/)" % IF3)
    ap0 = cp.st("eqtrd", [cp.st("fveq1d", [gp], "( %s ` (/) ) = ( %s ` (/) )" % (GK, IF3)), cp.st("a1i", [f3], "( %s ` (/) ) = (/)" % IF3)], "( %s ` (/) ) = (/)" % GK)
    ep = cp.st("eqtr4d", [fkp, cp.st("eqtrd", [cp.st("fveq2d", [f4p], "( %s ` %s ) = ( %s ` (/) )" % (GK, F4s, GK)), ap0], "( %s ` %s ) = (/)" % (GK, F4s))], "%s = ( %s ` %s )" % (FKs, GK, F4s))
    l0c = cp.st("a1i", [l0], "(/) e. LW")
    resp = cp.st("3jca", [ep, cp.st("eqeltrd", [f4p, l0c], "%s e. LW" % F4s), cp.st("eqeltrd", [fkp, l0c], "%s e. LW" % FKs)], KFLD_C)
    # not a proposition: KCu at no binders reads the branch <. K , (/) >.
    cq = Ctx(p, (cr.t, "-. %s" % PRs))
    chq = [c.H, cr.H, cq.H]
    Lq = lambda lab, st: up(p, lab, st, chq)
    npr = cq.get("-. %s" % PRs)
    kRq = up(p, kR, "K e. %s" % RPJ, [cr.H, cq.H])
    fkq = cq.st("eqtrd", [cq.st("iftrued", [kRq], "%s = %s" % (FKs, IFK)), cq.st("iffalsed", [npr], "%s = %s" % (IFK, IFS))], "%s = %s" % (FKs, IFS))
    f4q = cq.st("eqtrd", [cq.st("iftrued", [kRq], "%s = %s" % (F4s, IF4)), cq.st("iffalsed", [npr], "%s = %s" % (IF4, KC4))], "%s = %s" % (F4s, KC4))
    ny0 = rsp_at(p, cq, "k", "K", RPJ, lambda k: "%s = (/)" % NYK(k), Lq(g(V1), V1), kRq)
    KCK0 = KCK.replace(NYK("K"), "(/)")
    KC40 = KC4.replace(NYK("K"), "(/)")
    r1 = cq.st("syl", [ny0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (NYK("K"), KCK, KCK0))], "%s = %s" % (KCK, KCK0))
    r4 = cq.st("syl", [ny0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (NYK("K"), KC4, KC40))], "%s = %s" % (KC4, KC40))
    kss = c.st("syl2anc", [ordf, kF, p.st("ordelss", [], "( ( Ord %s /\\ K e. %s ) -> K C_ %s )" % (fJ, fJ, fJ))], "K C_ %s" % fJ)
    kps0 = c.st("sylc", [kss, kpb, p.st("ssralv", [], "( K C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "K")))], KPS(BJ, "K"))
    ksc = c.st("mpd", [kF, c.st("syl", [ordf, p.st("ordsucss", [], "( Ord %s -> ( K e. %s -> suc K C_ %s ) )" % (fJ, fJ, fJ))], "( K e. %s -> suc K C_ %s )" % (fJ, fJ))], "suc K C_ %s" % fJ)
    kps1 = c.st("sylc", [ksc, kpb, p.st("ssralv", [], "( suc K C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "suc K")))], KPS(BJ, "suc K"))
    dk = dm_kex(p, c, BJ, bK, "K", kO, kps0, kps1)
    assert dmK("K") == "( 1st ` ( 2nd ` ( ( KBd ` %s ) ` K ) ) )" % BJ
    FB = "( F \" { <. K , (/) >. } )"
    fbl = cq.st("syl", [Lq(fL, "F e. LW"), p.st("kuima", [], "( F e. LW -> %s e. LW )" % FB)], "%s e. LW" % FB)
    MF0 = "( q' e. %s |-> ( F \" { <. K , ( q' KTu (/) ) >. } ) )" % D2
    MF1 = "( q' e. %s |-> %s )" % (D2, FB)
    kt = p.st("ax-mp", [p.st("vex", [], "q' e. _V"), p.st("ktu0", [], "( q' e. _V -> ( q' KTu (/) ) = (/) )")], "( q' KTu (/) ) = (/)")
    imf = p.st("ax-mp", [kt, p.st("!cong", [], "( ( q' KTu (/) ) = (/) -> ( F \" { <. K , ( q' KTu (/) ) >. } ) = %s )" % FB)], "( F \" { <. K , ( q' KTu (/) ) >. } ) = %s" % FB)
    mqf = p.st("mpteq2ia", [p.st("a1i", [imf], "( q' e. %s -> ( F \" { <. K , ( q' KTu (/) ) >. } ) = %s )" % (D2, FB))], "%s = %s" % (MF0, MF1))
    assert MF0 in KC40
    KC41 = KC40.replace(MF0, MF1)
    r5 = cq.st("a1i", [p.st("ax-mp", [mqf, p.st("!cong", [], "( %s = %s -> %s = %s )" % (MF0, MF1, KC40, KC41))], "%s = %s" % (KC40, KC41))], "%s = %s" % (KC40, KC41))
    kk4 = kcu0c(p, sS, dk, cq, chq, FB, fbl, "W", Lq(wD, "W e. %s" % D2), "U", Lq(sU, "U e. %s" % D3))
    f4v = cq.st("eqtrd", [cq.st("eqtrd", [cq.st("eqtrd", [f4q, r4], "%s = %s" % (F4s, KC40)), r5], "%s = %s" % (F4s, KC41)), kk4], "%s = %s" % (F4s, FB))
    f4l = cq.st("eqeltrd", [f4v, fbl], "%s e. LW" % F4s)
    # the constructor's own former: the constant (/)
    cs = Ctx(p, (cq.t, SELF))
    Ls = lambda lab, st: up(p, lab, st, [cq.H, cs.H])
    fks = cs.st("eqtrd", [Ls(fkq, "%s = %s" % (FKs, IFS)), cs.st("iftrued", [cs.get(SELF)], "%s = (/)" % IFS)], "%s = (/)" % FKs)
    sc = cs.st("jca", [up(p, kRq, "K e. %s" % RPJ, [cq.H, cs.H]), cs.get(SELF)], SC("K"))
    gs = cs.st("eqtrd", [up(p, gk, "%s = %s" % (GK, GGb("K")), chq + [cs.H]), cs.st("iftrued", [sc], "%s = %s" % (GGb("K"), C0))], "%s = %s" % (GK, C0))
    c0f = cs.st("syl2anc", [Ls(fbl, "%s e. LW" % FB), cs.st("a1i", [p.st("0ex", [], "(/) e. _V")], "(/) e. _V"),
                            p.st("fvmptg", [p.st("!cong", [], "( w' = %s -> (/) = (/) )" % FB), p.st("eqid", [], "%s = %s" % (C0, C0))], "( ( %s e. LW /\\ (/) e. _V ) -> ( %s ` %s ) = (/) )" % (FB, C0, FB))],
                "( %s ` %s ) = (/)" % (C0, FB))
    aps = cs.st("eqtrd", [cs.st("eqtrd", [cs.st("fveq2d", [Ls(f4v, "%s = %s" % (F4s, FB))], "( %s ` %s ) = ( %s ` %s )" % (GK, F4s, GK, FB)), cs.st("fveq1d", [gs], "( %s ` %s ) = ( %s ` %s )" % (GK, FB, C0, FB))],
                                    "( %s ` %s ) = ( %s ` %s )" % (GK, F4s, C0, FB)), c0f], "( %s ` %s ) = (/)" % (GK, F4s))
    es = cs.st("eqtr4d", [fks, aps], "%s = ( %s ` %s )" % (FKs, GK, F4s))
    ress = cs.st("3jca", [es, Ls(f4l, "%s e. LW" % F4s), cs.st("eqeltrd", [fks, cs.st("a1i", [l0], "(/) e. LW")], "%s e. LW" % FKs)], KFLD_C)
    # another target: as KTo's field
    co = Ctx(p, (cq.t, "-. %s" % SELF))
    cho = chq + [co.H]
    Lo = lambda lab, st: up(p, lab, st, cho)
    Loq = lambda lab, st: up(p, lab, st, [cq.H, co.H])
    nsf = co.get("-. %s" % SELF)
    fko = co.st("eqtrd", [Loq(fkq, "%s = %s" % (FKs, IFS)), co.st("iffalsed", [nsf], "%s = %s" % (IFS, KCK))], "%s = %s" % (FKs, KCK))
    go = co.st("eqtrd", [Lo(gk, "%s = %s" % (GK, GGb("K"))), co.st("iffalsed", [co.st("intnand", [nsf], "-. %s" % SC("K"))], "%s = %s" % (GGb("K"), IFC("K")))], "%s = %s" % (GK, IFC("K")))
    HSELK = "if ( %s e. N , F , G )" % TGK("D", "J", "K")
    BVs = "( %s \" { <. K , (/) >. } )" % HSELK
    TG = "%s e. N" % TGK("D", "J", "K")
    # (a) the target former is an original one: the child itself
    ca = Ctx(p, (co.t, TG))
    La = lambda lab, st: up(p, lab, st, [co.H, ca.H])
    bva = ca.st("imaeq1d", [ca.st("iftrued", [ca.get(TG)], "%s = F" % HSELK)], "%s = %s" % (BVs, FB))
    bvla = ca.st("eqeltrd", [bva, up(p, fbl, "%s e. LW" % FB, [cq.H, co.H, ca.H])], "%s e. LW" % BVs)
    # (b) an auxiliary target: the child's image under Q
    cb2 = Ctx(p, (co.t, "-. %s" % TG))
    chb = cho + [cb2.H]
    Lb = lambda lab, st: up(p, lab, st, chb)
    Lbq = lambda lab, st: up(p, lab, st, [cq.H, co.H, cb2.H])
    bvb1 = cb2.st("imaeq1d", [cb2.st("iffalsed", [cb2.get("-. %s" % TG)], "%s = G" % HSELK)], "%s = ( G \" { <. K , (/) >. } )" % BVs)
    LAMG = "LamL x e. %s ( Q ` ( F \" { x } ) )" % BRX
    bvb2 = cb2.st("imaeq1d", [Lb(g(GDEF), GDEF)], "( G \" { <. K , (/) >. } ) = ( %s \" { <. K , (/) >. } )" % LAMG)
    br = rsp_at(p, cb2, "k", "K", RPJ, lambda k: "<. %s , (/) >. e. %s" % (k, BRX), Lb(g(BRH), BRH), up(p, kRq, "K e. %s" % RPJ, [cq.H, co.H, cb2.H]))
    QFB = "( Q ` %s )" % FB
    bvb3 = cb2.st("syl", [br, p.st("lamlbeta", [p.st("!cong", [], "( x = <. K , (/) >. -> ( Q ` ( F \" { x } ) ) = %s )" % QFB)],
                                   "( <. K , (/) >. e. %s -> ( %s \" { <. K , (/) >. } ) = %s )" % (BRX, LAMG, QFB))], "( %s \" { <. K , (/) >. } ) = %s" % (LAMG, QFB))
    bvb = cb2.st("eqtrd", [cb2.st("eqtrd", [bvb1, bvb2], "%s = ( %s \" { <. K , (/) >. } )" % (BVs, LAMG)), bvb3], "%s = %s" % (BVs, QFB))
    ftr = rsp_at(p, cb2, "b", "<. K , (/) >.", BRX, lambda b: "( F \" { %s } ) e. %s" % (b, TREES), Lb(g(TRH), TRH), br)
    qtl = rsp_at(p, cb2, "w", FB, TREES, lambda w: "( Q ` %s ) e. LW" % w, Lb(g(QLW), QLW), ftr)
    bvlb = cb2.st("eqeltrd", [bvb, qtl], "%s e. LW" % BVs)
    bvl = p.st("pm2.61dan", [bvla, bvlb], "( %s -> %s e. LW )" % (co.H, BVs))
    # the value of KTw's field
    HSEL0, BVs0 = HSELK.replace(NYK("K"), "(/)"), BVs.replace(NYK("K"), "(/)")
    bv0 = co.st("syl", [Loq(ny0, "%s = (/)" % NYK("K")), p.st("!cong", [], "( %s = (/) -> %s = %s )" % (NYK("K"), BVs, BVs0))], "%s = %s" % (BVs, BVs0))
    bvl0 = co.st("eqeltrrd", [bv0, bvl], "%s e. LW" % BVs0)
    MK0 = "( q' e. %s |-> ( %s \" { <. K , ( q' KTu (/) ) >. } ) )" % (D2, HSEL0)
    MK1 = "( q' e. %s |-> %s )" % (D2, BVs0)
    assert MK0 in KCK0
    KCK1 = KCK0.replace(MK0, MK1)
    imk = p.st("ax-mp", [kt, p.st("!cong", [], "( ( q' KTu (/) ) = (/) -> ( %s \" { <. K , ( q' KTu (/) ) >. } ) = %s )" % (HSEL0, BVs0))], "( %s \" { <. K , ( q' KTu (/) ) >. } ) = %s" % (HSEL0, BVs0))
    mqk = p.st("mpteq2ia", [p.st("a1i", [imk], "( q' e. %s -> ( %s \" { <. K , ( q' KTu (/) ) >. } ) = %s )" % (D2, HSEL0, BVs0))], "%s = %s" % (MK0, MK1))
    r2 = co.st("a1i", [p.st("ax-mp", [mqk, p.st("!cong", [], "( %s = %s -> %s = %s )" % (MK0, MK1, KCK0, KCK1))], "%s = %s" % (KCK0, KCK1))], "%s = %s" % (KCK0, KCK1))
    kk = kcu0c(p, sS, dk, co, cho, BVs0, bvl0, "V", Lo(vD, "V e. %s" % D2), "T", Lo(sT, "T e. %s" % D3))
    fkv = co.st("eqtr4d", [co.st("eqtrd", [co.st("eqtrd", [co.st("eqtrd", [fko, Loq(r1, "%s = %s" % (KCK, KCK0))], "%s = %s" % (FKs, KCK0)), r2], "%s = %s" % (FKs, KCK1)), kk], "%s = %s" % (FKs, BVs0)), bv0],
                "%s = %s" % (FKs, BVs))
    fkl = co.st("eqeltrd", [fkv, bvl], "%s e. LW" % FKs)
    # (a) the conversion is the identity
    nca = ca.st("intnand", [ca.st("intnand", [ca.st("notnotd", [ca.get(TG)], "-. -. %s" % TG)], "-. ( -. %s /\\ -. %s )" % (PRs, TG))], "-. %s" % COND("K"))
    ga = ca.st("eqtrd", [La(go, "%s = %s" % (GK, IFC("K"))), ca.st("iffalsed", [nca], "%s = %s" % (IFC("K"), IL))], "%s = %s" % (GK, IL))
    fba = up(p, fbl, "%s e. LW" % FB, [cq.H, co.H, ca.H])
    f4va = up(p, f4v, "%s = %s" % (F4s, FB), [cq.H, co.H, ca.H])
    apa = ca.st("eqtrd", [ca.st("eqtrd", [ca.st("fveq2d", [f4va], "( %s ` %s ) = ( %s ` %s )" % (GK, F4s, GK, FB)), ca.st("fveq1d", [ga], "( %s ` %s ) = ( %s ` %s )" % (GK, FB, IL, FB))],
                                    "( %s ` %s ) = ( %s ` %s )" % (GK, F4s, IL, FB)),
                          ca.st("syl", [fba, p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (FB, IL, FB, FB))], "( %s ` %s ) = %s" % (IL, FB, FB))], "( %s ` %s ) = %s" % (GK, F4s, FB))
    ea = ca.st("eqtr4d", [ca.st("eqtrd", [La(fkv, "%s = %s" % (FKs, BVs)), bva], "%s = %s" % (FKs, FB)), apa], "%s = ( %s ` %s )" % (FKs, GK, F4s))
    resa = ca.st("3jca", [ea, up(p, f4l, "%s e. LW" % F4s, [cq.H, co.H, ca.H]), La(fkl, "%s e. LW" % FKs)], KFLD_C)
    # (b) the conversion is Q
    cb_ = cb2.st("jca", [up(p, kRq, "K e. %s" % RPJ, [cq.H, co.H, cb2.H]), cb2.st("jca", [up(p, npr, "-. %s" % PRs, [cq.H, co.H, cb2.H]), cb2.get("-. %s" % TG)], "( -. %s /\\ -. %s )" % (PRs, TG))], COND("K"))
    gb = cb2.st("eqtrd", [up(p, go, "%s = %s" % (GK, IFC("K")), [co.H, cb2.H]), cb2.st("iftrued", [cb_], "%s = %s" % (IFC("K"), KF))], "%s = %s" % (GK, KF))
    kfa = cb2.st("syl2anc", [Lbq(fbl, "%s e. LW" % FB), cb2.st("a1i", [p.st("fvex", [], "%s e. _V" % QFB)], "%s e. _V" % QFB),
                             p.st("fvmptg", [p.st("!cong", [], "( w' = %s -> ( Q ` w' ) = %s )" % (FB, QFB)), p.st("eqid", [], "%s = %s" % (KF, KF))],
                                  "( ( %s e. LW /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (FB, QFB, KF, FB, QFB))], "( %s ` %s ) = %s" % (KF, FB, QFB))
    apb = cb2.st("eqtrd", [cb2.st("eqtrd", [cb2.st("fveq2d", [Lbq(f4v, "%s = %s" % (F4s, FB))], "( %s ` %s ) = ( %s ` %s )" % (GK, F4s, GK, FB)), cb2.st("fveq1d", [gb], "( %s ` %s ) = ( %s ` %s )" % (GK, FB, KF, FB))],
                                      "( %s ` %s ) = ( %s ` %s )" % (GK, F4s, KF, FB)), kfa], "( %s ` %s ) = %s" % (GK, F4s, QFB))
    eb = cb2.st("eqtr4d", [cb2.st("eqtrd", [up(p, fkv, "%s = %s" % (FKs, BVs), [co.H, cb2.H]), bvb], "%s = %s" % (FKs, QFB)), apb], "%s = ( %s ` %s )" % (FKs, GK, F4s))
    resb = cb2.st("3jca", [eb, Lbq(f4l, "%s e. LW" % F4s), up(p, fkl, "%s e. LW" % FKs, [co.H, cb2.H])], KFLD_C)
    reso = p.st("pm2.61dan", [resa, resb], "( %s -> %s )" % (co.H, KFLD_C))
    resq = p.st("pm2.61dan", [ress, reso], "( %s -> %s )" % (cq.H, KFLD_C))
    resr = p.st("pm2.61dan", [resp, resq], "( %s -> %s )" % (cr.H, KFLD_C))
    p.st("pm2.61dan", [resr, resn], "( %s -> %s )" % (c.H, KFLD_C))
    p.done()


KZLCV_H = (KZL_CTX, EXT)


def gen_kzlcw():
    p = P("kzlcw", "v1: ` KTw ` 's fields' valuation at a tree is the conversion of k42d's fields' valuation by ` GW ` (the children's images under ` Q ` at the recursive fields with an auxiliary target other than the constructor's own former, ` (/) ` at those with its own former).")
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
    kf = kasm.apply(p, cs, "kfldcw", tinst(KFLD_H, mS), tsub(KFLD_C, mS), {"n e. %s" % fJ: nF, "%s e. %s" % (ZLK("n"), D2): ihk, "%s e. %s" % (ZLn("n"), D2): ihn})
    FKn, F4n = FLDKW("n", ZLK("n")), F42("n", ZLn("n"))
    GN = "( ( %s ` n ) ` %s )" % (GG, F4n)
    kfe = cs.st("simp1d", [kf], "%s = %s" % (FKn, GN))
    kf4 = cs.st("simp2d", [kf], "%s e. LW" % F4n)
    kfk = cs.st("simp3d", [kf], "%s e. LW" % FKn)
    zk = seq_step(p, cs, MPFK, FLDKW, "n", nO)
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
    gen_kfldcw()
    gen_kzlcw()
    open("k92c.msrc", "w").write("\n".join(kh.L) + "\n")
