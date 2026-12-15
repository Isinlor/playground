#!/usr/bin/env python3
"""Step 4d (k67, first part): small facts for KTo's injectivity (v1).
lamlel1o, lamlrel: lambdas as sets of pairs.  kmlbop: a label is a pair.
kbr0all: when the recursive fields have no binders every branch at a label
is ` <. k , (/) >. ` for a recursive field ` k ` .  kvqrec: the label's
valuation is ` (/) ` at a recursive field (its domain at ` KMut ` is a
subset of ` 1o ` ).  kzlfv: k42d's field valuation at field ` t ` is the
child at ` <. t , (/) >. ` (recursive field) or the label's value (other
fields).  Writes k67a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, up
from k13c import rsp_at, ral_intro
from k24n import xtsh2
from k40a import MLB as LB, MBR as BR
from k40b import UTD3
from k40c import G3, KVQXT_H, g3_at, LBX
from k42c import KVQXT_CX, X1, VQXT1, cg, BJ, UTt
from k42d import KZL_CTX, RPJ, fJ, dmK, VQX, BRX, PRs, ZLn, CLn, XTh, HR0, Mm
from k42d import MPF as MPF42
from k63a import D1, D2, D3, XT
from k64a import V1, KZLCV_H, F42
from k65a import STEP, KF42_H
from k65b import zl_step, shfacts, ZT
from k66a import br_body, br_eq, BODY
from k66b import fresh
del kh.L[:]

HC = ("S e. %s" % D1, "T e. %s" % D3, "D e. _V")
LBt = LB("D", "S", "T", "Z")
VQt = lambda t: "( %s ` ( KSb ` <. %s , suc %s >. ) )" % (VQX, fJ, t)
FB = lambda t: "( F \" { <. %s , (/) >. } )" % t
KZLFV_H = (KZLCV_H, ("t e. %s" % fJ, "-. %s" % PRs))
ZIF = lambda t: "if ( %s e. %s , %s , %s )" % (t, RPJ, FB(t), VQt(t))
KZLFV_C = "%s = %s" % (ZT("t"), ZIF("t"))
KVQREC_H = (KZL_CTX, "t e. %s" % RPJ)
KVQREC_C = "%s = (/)" % VQt("t")
KBR0ALL_H = (KZL_CTX, V1, "P e. %s" % BRX)
KBR0ALL_C = "( ( 1st ` P ) e. %s /\\ P = <. ( 1st ` P ) , (/) >. )" % RPJ
KMLBOP_H = (HC, ("Z e. %s" % D2, "X e. %s" % LBt))
KMLBOP_C = "X = <. ( 1st ` X ) , ( 2nd ` X ) >."


def gen_lamlel1o():
    p = P("lamlel1o", "A member of a lambda whose body is ` 1o ` is the pair of a point of the domain and ` (/) ` .")
    LAM = "LamL x e. A 1o"
    IU = "U_ x e. A ( { x } X. 1o )"
    CL = "( ( 1st ` B ) e. A /\\ B = <. ( 1st ` B ) , (/) >. )"
    e1 = p.st("eleq2i", [p.st("df-laml", [], "%s = %s" % (LAM, IU))], "( B e. %s <-> B e. %s )" % (LAM, IU))
    e2 = p.st("eliun", [], "( B e. %s <-> E. x e. A B e. ( { x } X. 1o ) )" % IU)
    xs = p.st("eqtri", [p.st("xpeq2i", [p.st("df1o2", [], "1o = { (/) }")], "( { x } X. 1o ) = ( { x } X. { (/) } )"),
                        p.st("xpsn", [p.st("vex", [], "x e. _V"), p.st("0ex", [], "(/) e. _V")], "( { x } X. { (/) } ) = { <. x , (/) >. }")], "( { x } X. 1o ) = { <. x , (/) >. }")
    e3 = p.st("bitri", [p.st("eleq2i", [xs], "( B e. ( { x } X. 1o ) <-> B e. { <. x , (/) >. } )"), p.st("elsn2", [p.st("opex", [], "<. x , (/) >. e. _V")], "( B e. { <. x , (/) >. } <-> B = <. x , (/) >. )")],
                   "( B e. ( { x } X. 1o ) <-> B = <. x , (/) >. )")
    c = Ctx(p, ("x e. A", "B = <. x , (/) >."))
    xA, bq = c.get("x e. A"), c.get("B = <. x , (/) >.")
    f1 = c.st("eqtrd", [c.st("fveq2d", [bq], "( 1st ` B ) = ( 1st ` <. x , (/) >. )"),
                        c.st("a1i", [p.st("op1st", [p.st("vex", [], "x e. _V"), p.st("0ex", [], "(/) e. _V")], "( 1st ` <. x , (/) >. ) = x")], "( 1st ` <. x , (/) >. ) = x")], "( 1st ` B ) = x")
    r1 = c.st("eqeltrd", [f1, xA], "( 1st ` B ) e. A")
    r2 = c.st("eqtr4d", [bq, c.st("opeq1d", [f1], "<. ( 1st ` B ) , (/) >. = <. x , (/) >.")], "B = <. ( 1st ` B ) , (/) >.")
    r = c.st("jca", [r1, r2], CL)
    im = p.st("ex", [r], "( x e. A -> ( B = <. x , (/) >. -> %s ) )" % CL)
    im2 = p.st("biimtrid", [e3, im], "( x e. A -> ( B e. ( { x } X. 1o ) -> %s ) )" % CL)
    rx = p.st("rexlimiv", [im2], "( E. x e. A B e. ( { x } X. 1o ) -> %s )" % CL)
    p.st("sylbi", [p.st("bitri", [e1, e2], "( B e. %s <-> E. x e. A B e. ( { x } X. 1o ) )" % LAM), rx], "( B e. %s -> %s )" % (LAM, CL))
    p.done()


def gen_lamlrel():
    p = P("lamlrel", "A lambda is a set of ordered pairs.")
    LAM = "LamL x e. A B"
    IU = "U_ x e. A ( { x } X. B )"
    ss = p.st("mpbir", [p.st("rgen", [p.st("a1i", [p.st("xpss", [], "( { x } X. B ) C_ ( _V X. _V )")], "( x e. A -> ( { x } X. B ) C_ ( _V X. _V ) )")], "A. x e. A ( { x } X. B ) C_ ( _V X. _V )"),
                        p.st("iunss", [], "( %s C_ ( _V X. _V ) <-> A. x e. A ( { x } X. B ) C_ ( _V X. _V ) )" % IU)], "%s C_ ( _V X. _V )" % IU)
    p.st("eqsstri", [p.st("df-laml", [], "%s = %s" % (LAM, IU)), ss], "%s C_ ( _V X. _V )" % LAM)
    p.done()


def gen_kmlbop():
    p = P("kmlbop", "A label is an ordered pair.")
    c = Ctx(p, KMLBOP_H)
    g = c.get
    LAMB = "LamL o e. %s %s" % (Mm, LBX("o"))
    vS, vT, vZ = c.st("elexd", [g(HC[0])], "S e. _V"), c.st("elexd", [g(HC[1])], "T e. _V"), c.st("elexd", [g("Z e. %s" % D2)], "Z e. _V")
    lv = c.st("syl2anc", [c.st("jca", [g("D e. _V"), vS], "( D e. _V /\\ S e. _V )"), c.st("jca", [vT, vZ], "( T e. _V /\\ Z e. _V )"),
                          p.st("kmlbval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V ) ) -> %s = %s )" % (LBt, LAMB))], "%s = %s" % (LBt, LAMB))
    rl = c.st("a1i", [p.st("lamlrel", [], "%s C_ ( _V X. _V )" % LAMB)], "%s C_ ( _V X. _V )" % LAMB)
    xv = c.st("sseldd", [c.st("eqsstrd", [lv, rl], "%s C_ ( _V X. _V )" % LBt), g("X e. %s" % LBt)], "X e. ( _V X. _V )")
    c.st("syl", [xv, p.st("1st2nd2", [], "( X e. ( _V X. _V ) -> %s )" % KMLBOP_C)], KMLBOP_C)
    p.done()


def gen_kbr0all():
    p = P("kbr0all", "v1: when the recursive fields have no binders, every branch at a label is ` <. k , (/) >. ` for a recursive field ` k ` .")
    c = Ctx(p, KBR0ALL_H)
    k1 = fresh(c.H)[0]
    LAM = "LamL k e. %s %s" % (RPJ, BODY("k", "J", fJ))
    LAM1 = "LamL k e. %s 1o" % RPJ
    al = ral_intro(p, c, "k", k1, RPJ, lambda k: "%s = 1o" % BODY(k, "J", fJ), lambda ck: br_body(p, ck, k1, ck.get("%s e. %s" % (k1, RPJ))))
    le = c.st("syl", [al, p.st("lamleq", [], "( A. k e. %s %s = 1o -> %s = %s )" % (RPJ, BODY("k", "J", fJ), LAM, LAM1))], "%s = %s" % (LAM, LAM1))
    pL = c.st("eleqtrd", [c.st("eleqtrd", [c.get("P e. %s" % BRX), br_eq(p, c)], "P e. %s" % LAM), le], "P e. %s" % LAM1)
    c.st("syl", [pL, p.st("lamlel1o", [], "( P e. %s -> %s )" % (LAM1, KBR0ALL_C))], KBR0ALL_C)
    p.done()


def vq_xt(p, c):
    """( c.H -> VQX e. XT ( BJ , fJ , Z , UTt ) ) in a context extending KZL_CTX"""
    g = c.get
    vq = kasm.apply(p, c, "kmvqxt", KVQXT_H, KVQXT_CX, {})
    VQJ = VQXT1.replace(X1, "J")
    assert VQJ == "%s e. %s" % (VQX, XT(BJ, fJ, "Z", UTt))
    return cg(p, c, c.st("simpld", [vq], VQXT1), g("( 1st ` X ) = J"), X1, "J", VQXT1)


def gen_kvqrec():
    p = P("kvqrec", "The label's valuation is ` (/) ` at a recursive field: the field's domain at ` KMut ` is a subset of ` 1o ` .")
    c = Ctx(p, KVQREC_H)
    g = c.get
    sS, sZ, sD, jM, g3, ut, tR = g("S e. %s" % D1), g("Z e. %s" % D2), g("D e. _V"), g("J e. %s" % Mm), g(G3), g(UTD3), g("t e. %s" % RPJ)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    vqX = vq_xt(p, c)
    jV = c.st("elexd", [jM], "J e. _V")
    tF = c.st("sseldd", [c.st("syl2anc", [sD, jV, p.st("kmrpss", [], "( ( D e. _V /\\ J e. _V ) -> %s C_ %s )" % (RPJ, fJ))], "%s C_ %s" % (RPJ, fJ)), tR], "t e. %s" % fJ)
    tO = c.st("syl2anc", [tF, fO, p.st("elnn", [], "( ( t e. %s /\\ %s e. _om ) -> t e. _om )" % (fJ, fJ))], "t e. _om")
    S3 = "( S e. %s /\\ Z e. %s /\\ %s e. %s )" % (D1, D2, UTt, D3)
    s3 = c.st("3jca", [sS, sZ, ut], S3)
    XTF = "%s e. %s" % (VQX, XT(BJ, fJ, "Z", UTt))
    PFv = "( v e. _om |-> ( %s ` ( ( KSb ` <. %s , t >. ) +o v ) ) )" % (VQX, fJ)
    KIF = lambda r: "( ( KI ` %s ) ` <. S , <. %s , %s >. >. )" % (dmK("t"), r, UTt)
    assert dmK("t") == "( 1st ` ( 2nd ` ( ( KBd ` %s ) ` t ) ) )" % BJ
    HF_ = "( %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s /\\ t e. %s ) )" % (S3, BJ, fJ, KPS(BJ, fJ), XTF, fJ)
    fl = c.st("syl", [c.st("3jca", [s3, c.st("3jca", [bK, fO, kpb], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BJ, fJ, KPS(BJ, fJ))), c.st("jca", [vqX, tF], "( %s /\\ t e. %s )" % (XTF, fJ))], HF_),
                      p.st("kxtfld", [], "( %s -> %s e. %s )" % (HF_, VQt("t"), KIF(PFv)))], "%s e. %s" % (VQt("t"), KIF(PFv)))
    # the prefix is reached through the first t fields
    KG = "( KSb ` <. %s , t >. )" % fJ
    TK = "( t +o %s )" % KG
    kg = c.st("syl2anc", [fO, tF, p.st("ksbkg", [], "( ( %s e. _om /\\ t e. %s ) -> ( %s e. _om /\\ %s = %s ) )" % (fJ, fJ, KG, TK, fJ))], "( %s e. _om /\\ %s = %s )" % (KG, TK, fJ))
    kgO, tk = c.st("simpld", [kg], "%s e. _om" % KG), c.st("simprd", [kg], "%s = %s" % (TK, fJ))
    ordf = c.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    tss = c.st("syl2anc", [ordf, tF, p.st("ordelss", [], "( ( Ord %s /\\ t e. %s ) -> t C_ %s )" % (fJ, fJ, fJ))], "t C_ %s" % fJ)
    kpt = c.st("sylc", [tss, kpb, p.st("ssralv", [], "( t C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "t")))], KPS(BJ, "t"))
    BT = "( ( KBd ` %s ) ` t )" % BJ
    bt = c.st("syl3anc", [bK, tO, kpt, p.st("kbdex", [], "( ( %s e. KEx /\\ t e. _om /\\ %s ) -> %s e. KEx )" % (BJ, KPS(BJ, "t"), BT))], "%s e. KEx" % BT)
    kpk = c.st("mpbird", [kpb, c.st("syl", [tk, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (TK, fJ, KPS(BJ, TK), KPS(BJ, fJ)))], "( %s <-> %s )" % (KPS(BJ, TK), KPS(BJ, fJ)))], KPS(BJ, TK))
    XTK = "%s e. %s" % (VQX, XT(BJ, TK, "Z", UTt))
    vqk = c.st("mpbird", [vqX, c.st("syl", [tk, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (TK, fJ, XTK, XTF))], "( %s <-> %s )" % (XTK, XTF))], XTK)
    PW = "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (VQX, KG)
    SPH = "( %s /\\ ( ( %s e. KEx /\\ %s e. KEx ) /\\ ( t e. _om /\\ %s e. _om ) /\\ %s ) /\\ %s )" % (S3, BJ, BT, KG, KPS(BJ, TK), XTK)
    SPC = "( %s e. %s /\\ %s e. %s )" % (PW, XT(BJ, "t", "Z", UTt), VQX, XT(BT, KG, PW, UTt))
    sp = c.st("syl", [c.st("3jca", [s3, c.st("3jca", [c.st("jca", [bK, bt], "( %s e. KEx /\\ %s e. KEx )" % (BJ, BT)), c.st("jca", [tO, kgO], "( t e. _om /\\ %s e. _om )" % KG), kpk],
                                                       "( ( %s e. KEx /\\ %s e. KEx ) /\\ ( t e. _om /\\ %s e. _om ) /\\ %s )" % (BJ, BT, KG, KPS(BJ, TK))), vqk], SPH),
                      p.st("kxtsplit", [], "( %s -> %s )" % (SPH, SPC))], SPC)
    pwX = c.st("simpld", [sp], "%s e. %s" % (PW, XT(BJ, "t", "Z", UTt)))
    cbw = p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o v ) ) )" % (VQX, KG, VQX, KG))], "%s = %s" % (PW, PFv))
    pfX = c.st("eqeltrrd", [c.st("a1i", [cbw], "%s = %s" % (PW, PFv)), pwX], "%s e. %s" % (PFv, XT(BJ, "t", "Z", UTt)))
    # the field's domain at KMut is a subset of 1o
    assert XTh("t", UTt) == XT(BJ, "t", "Z", UTt)
    HRb = HR0[len("A. k e. %s " % RPJ):]
    assert HR0 == "A. k e. %s %s" % (RPJ, HRb)
    h1 = rsp_at(p, c, "k", "t", RPJ, lambda k: tinst(HRb, {"k": k}), g(HR0), tR)
    HRt = tinst(HRb, {"k": "t"})
    HRtb = HRt[len("A. h e. %s " % XTh("t", UTt)):]
    assert HRt == "A. h e. %s %s" % (XTh("t", UTt), HRtb)
    h2 = rsp_at(p, c, "h", PFv, XTh("t", UTt), lambda h: tinst(HRtb, {"h": h}), h1, pfX)
    assert tinst(HRtb, {"h": PFv}) == "%s C_ 1o" % KIF(PFv)
    o1 = c.st("sseldd", [h2, fl], "%s e. 1o" % VQt("t"))
    c.st("sylib", [o1, p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (VQt("t"), VQt("t")))], KVQREC_C)
    p.done()


def gen_kzlfv():
    p = P("kzlfv", "v1: k42d's field valuation at field ` t ` is the child at the branch ` <. t , (/) >. ` (a recursive field) or the label's value (another field).")
    c = Ctx(p, KZLFV_H)
    g = c.get
    sS, sU, sZ, jM, g3, tF = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm), g(G3), g("t e. %s" % fJ)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    tO = c.st("syl2anc", [tF, fO, p.st("elnn", [], "( ( t e. %s /\\ %s e. _om ) -> t e. _om )" % (fJ, fJ))], "t e. _om")
    QS = "seqom ( %s , Z )" % MPF42
    STP = STEP.replace("Q", QS)
    assert "Q" not in QS.split()
    SB = lambda n: "( %s ` suc %s ) = ( ( %s ` %s ) KCons ( ( %s ` suc %s ) ` (/) ) )" % (QS, n, QS, n, QS, n)
    assert STP == "A. n e. _om %s" % SB("n")
    stp = ral_intro(p, c, "n", "n", "_om", SB, lambda cn: zl_step(p, cn, "n", cn.get("n e. _om"))[1])
    kpS = (("%s e. _om" % fJ, "t e. %s" % fJ), STP)
    kp = kasm.apply(p, c, "kseqpos", kpS, "( ( %s ` %s ) ` ( KSb ` <. %s , suc t >. ) ) = ( ( %s ` suc t ) ` (/) )" % (QS, fJ, fJ, QS),
                    {"%s e. _om" % fJ: fO, "t e. %s" % fJ: tF, STP: stp})
    assert "( ( %s ` %s ) ` ( KSb ` <. %s , suc t >. ) )" % (QS, fJ, fJ) == ZT("t")
    e1 = zl_step(p, c, "t", tO)[0]
    F4 = F42("t", ZLn("t"))
    z1 = c.st("eqtrd", [kp, e1], "%s = %s" % (ZT("t"), F4))
    # a recursive field
    cr = Ctx(p, (c.t, "t e. %s" % RPJ))
    Lr = lambda lab, st: up(p, lab, st, [c.H, cr.H])
    tR = cr.get("t e. %s" % RPJ)
    tsf = cr.st("syl", [Lr(tF, "t e. %s" % fJ), p.st("elelsuc", [], "( t e. %s -> t e. suc %s )" % (fJ, fJ))], "t e. suc %s" % fJ)
    zlm = kasm.apply(p, cr, "kmzlm", (KZL_CTX, "t e. suc %s" % fJ), CLn("t"), {"t e. suc %s" % fJ: tsf})
    ztX = cr.st("simpld", [zlm], "%s e. %s" % (ZLn("t"), XTh("t", "U")))
    ordf = cr.st("syl", [Lr(fO, "%s e. _om" % fJ), p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    tss = cr.st("syl2anc", [ordf, Lr(tF, "t e. %s" % fJ), p.st("ordelss", [], "( ( Ord %s /\\ t e. %s ) -> t C_ %s )" % (fJ, fJ, fJ))], "t C_ %s" % fJ)
    kpt = cr.st("sylc", [tss, Lr(kpb, KPS(BJ, fJ)), p.st("ssralv", [], "( t C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "t")))], KPS(BJ, "t"))
    assert XTh("t", "U") == XT(BJ, "t", "Z", "U")
    ztD = cr.st("simpld", [shfacts(p, cr, Lr(sS, "S e. %s" % D1), Lr(sU, "U e. %s" % D3), Lr(sZ, "Z e. %s" % D2), Lr(bK, "%s e. KEx" % BJ), "t", Lr(tO, "t e. _om"), kpt, ZLn("t"), ztX)],
                "%s e. %s" % (ZLn("t"), D2))
    mK = {"K": "t", "V": "Z", "W": ZLn("t")}
    kf = kasm.apply(p, cr, "kf42ch", tinst(KF42_H, mK), "%s = %s" % (F4, FB("t")),
                    {"t e. %s" % fJ: Lr(tF, "t e. %s" % fJ), "%s e. %s" % (ZLn("t"), D2): ztD, "t e. %s" % RPJ: tR})
    rr = cr.st("eqtr4d", [cr.st("eqtrd", [Lr(z1, "%s = %s" % (ZT("t"), F4)), kf], "%s = %s" % (ZT("t"), FB("t"))), cr.st("iftrued", [tR], "%s = %s" % (ZIF("t"), FB("t")))], KZLFV_C)
    # another field
    cn = Ctx(p, (c.t, "-. t e. %s" % RPJ))
    nR = cn.get("-. t e. %s" % RPJ)
    rn = cn.st("eqtr4d", [cn.st("eqtrd", [up(p, z1, "%s = %s" % (ZT("t"), F4), [c.H, cn.H]), cn.st("iffalsed", [nR], "%s = %s" % (F4, VQt("t")))], "%s = %s" % (ZT("t"), VQt("t"))),
                          cn.st("iffalsed", [nR], "%s = %s" % (ZIF("t"), VQt("t")))], KZLFV_C)
    p.st("pm2.61dan", [rr, rn], "( %s -> %s )" % (c.H, KZLFV_C))
    p.done()


if __name__ == "__main__":
    gen_lamlel1o()
    gen_lamlrel()
    gen_kmlbop()
    gen_kbr0all()
    gen_kvqrec()
    gen_kzlfv()
    open("k67a.msrc", "w").write("\n".join(kh.L) + "\n")
