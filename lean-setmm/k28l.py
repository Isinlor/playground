#!/usr/bin/env python3
"""Step 4b (k28, twelfth part): ` kzltree ` , the constructor's value at
the fields' valuation is the tree with the label ` X ` and the children
` F ` (Type) or ` (/) ` (Prop).  The fields' valuation ` ZLn ( f ) ` is
reached through the constructor's binders; its label is ` X ` (its blanked
valuation is the label's, ` kzlxt ` ); at a branch ` y ` of ` X ` , the
recursive field's value (the iterated lambda of the children over the
field's domain at the earlier fields) applied to the branch's valuation is
the child ` F " { y } ` : the branch tuple is reached at ` U ` over the
earlier fields' valuation ( ` HBR ` : the branch tuple sets agree there and at
the blanked valuation), ` kcuapp ` there and ` kawext ` between the two
valuations with that tuple.  Writes k28l.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, KI, up, trep, rw
from k13c import ral_intro, rsp_at
from k15d import KIg
from k15b import R0
from k24a import KXT, SH, KSB, RX, CX, ROOT, RP, NY, LB, PAR, BR, VY, LAB, ZR, CHV, FCb, ONE, VQ, DM as DM3
from k24b import Aa, Pp, Qq, Mm, NN, G3, G3R, g3_at, KVQXT_H, INNER
from k24n import dmK, NYK, xtsh2
import k28c
from k28c import BL, RPJ, UTt, CJ, fJ, BJ, PF, VQX, X1, VQXT1, KVQXT_CX, cg
import k28d
from k28d import KZL_CTX, ZLn, XTh, CHFb, PRs, BRX, CLn, KCU
from k28f import FLD, fld_ex
from k28k import fd2, xtshr

HBRb = lambda k, r: "%s = %s" % (KCU(dmK(k), NYK(k), ONE, "S", r, "U"), KCU(dmK(k), NYK(k), ONE, "S", BL(r, k), UTt))
HBRp = "A. k e. %s A. r e. %s %s" % (RPJ, XTh("k", "U"), HBRb("k", "r"))
FETA = "LamL y e. %s ( F \" { y } ) = F" % BRX
KZT_H = (KZL_CTX, (HBRp, FETA))
FCB = FCb("D", "J", "S", "T")
ZLF = ZLn(fJ)
KZT_C = "( %s ` %s ) = if ( %s , (/) , ( X LWm F ) )" % (FCB, ZLF, PRs)


def zl_field(p, c, k, kF, fO, sK):
    """( c.H -> ( ZLn ( fJ ) ` ( KSb ` <. fJ , suc k >. ) ) = FLD ( k ) ) from k e. fJ , fJ e. _om , k e. _om"""
    SBs = KSB(fJ, "suc %s" % k)
    sk1 = c.st("syl", [sK, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (k, k))], "suc %s e. _om" % k)
    sre = c.st("syl2anc", [fO, kF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fJ, k, fJ, SBs, fJ, fJ, SBs, k))],
               "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (SBs, fJ, fJ, SBs, k))
    sbF = c.st("simpld", [sre], "%s e. %s" % (SBs, fJ))
    sbO = c.st("syl2anc", [sbF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (SBs, fJ, fJ, SBs))], "%s e. _om" % SBs)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    ZS = ZLn("( suc %s +o %s )" % (k, SBs))
    zs = c.st("syl2anc", [sk1, sbO, p.st("kzlsh", [], "( ( suc %s e. _om /\\ %s e. _om ) -> A. w e. _om ( %s ` ( w +o %s ) ) = ( %s ` w ) )" % (k, SBs, ZS, SBs, ZLn("suc %s" % k)))],
              "A. w e. _om ( %s ` ( w +o %s ) ) = ( %s ` w )" % (ZS, SBs, ZLn("suc %s" % k)))
    zs0 = rsp_at(p, c, "w", "(/)", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (ZS, w, SBs, ZLn("suc %s" % k), w), zs, z0)
    inv = c.st("syl2anc", [fO, kF, p.st("ksbinvg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( suc %s +o %s ) = %s )" % (fJ, k, fJ, k, SBs, fJ))], "( suc %s +o %s ) = %s" % (k, SBs, fJ))
    zs1, ZS1 = rw(p, c, zs0, "( %s ` ( (/) +o %s ) ) = ( %s ` (/) )" % (ZS, SBs, ZLn("suc %s" % k)), inv, "( suc %s +o %s )" % (k, SBs), fJ)
    zs2, ZS2 = rw(p, c, zs1, ZS1, c.st("syl", [sbO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (SBs, SBs, SBs))], "( (/) +o %s ) = %s" % (SBs, SBs)), "( (/) +o %s )" % SBs, SBs)
    FK = FLD(k)
    ZC = "( %s KCons %s )" % (ZLn(k), FK)
    zsu = c.st("syl", [sK, p.st("kzlsuc", [], "( %s e. _om -> %s = %s )" % (k, ZLn("suc %s" % k), ZC))], "%s = %s" % (ZLn("suc %s" % k), ZC))
    fkV = fld_ex(p, k)
    CV = "( j e. _om |-> if ( j = (/) , %s , ( %s ` U. j ) ) )" % (FK, ZLn(k))
    kcv = p.st("mp2an", [p.st("fvex", [], "%s e. _V" % ZLn(k)), fkV, p.st("kconsval", [], "( ( %s e. _V /\\ %s e. _V ) -> %s = %s )" % (ZLn(k), FK, ZC, CV))], "%s = %s" % (ZC, CV))
    IF0 = lambda j: "if ( %s = (/) , %s , ( %s ` U. %s ) )" % (j, FK, ZLn(k), j)
    fv0 = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("fvmpt", [p.st("!cong", [], "( j = (/) -> %s = %s )" % (IF0("j"), IF0("(/)"))), p.st("eqid", [], "%s = %s" % (CV, CV)),
                                                                        p.st("ifex", [fkV, p.st("fvex", [], "( %s ` U. (/) ) e. _V" % ZLn(k))], "%s e. _V" % IF0("(/)"))],
                                                             "( (/) e. _om -> ( %s ` (/) ) = %s )" % (CV, IF0("(/)")))], "( %s ` (/) ) = %s" % (CV, IF0("(/)")))
    if0 = p.st("ax-mp", [p.st("eqid", [], "(/) = (/)"), p.st("iftrue", [], "( (/) = (/) -> %s = %s )" % (IF0("(/)"), FK))], "%s = %s" % (IF0("(/)"), FK))
    zc0 = p.st("eqtri", [p.st("eqtri", [p.st("fveq1i", [kcv], "( %s ` (/) ) = ( %s ` (/) )" % (ZC, CV)), fv0], "( %s ` (/) ) = %s" % (ZC, IF0("(/)"))), if0], "( %s ` (/) ) = %s" % (ZC, FK))
    zf = c.st("eqtrd", [c.st("fveq1d", [zsu], "( %s ` (/) ) = ( %s ` (/) )" % (ZLn("suc %s" % k), ZC)), c.st("a1i", [zc0], "( %s ` (/) ) = %s" % (ZC, FK))], "( %s ` (/) ) = %s" % (ZLn("suc %s" % k), FK))
    return c.st("eqtrd", [zs2, zf], "( %s ` %s ) = %s" % (ZLF, SBs, FK))


def kawext(p, cc, N, Nl, Y, Yl, a, al, b, bl, agl):
    BODY = lambda a_, b_: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> ( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (N, b_, Y, a_, N, b_, a_, N, Y)
    k = cc.st("sylc", [Nl, Yl, p.st("kawext", [], "( %s e. _om -> ( %s e. %s -> A. a e. _V A. b e. %s %s ) )" % (N, Y, D2, D2, BODY("a", "b")))], "A. a e. _V A. b e. %s %s" % (D2, BODY("a", "b")))
    k1 = rsp_at(p, cc, "a", a, "_V", lambda a_: "A. b e. %s %s" % (D2, BODY(a_, "b")), k, al)
    k2 = rsp_at(p, cc, "b", b, D2, lambda b_: BODY(a, b_), k1, bl)
    return cc.st("mpd", [agl, k2], "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. )" % (a, N, b, a, N, Y))


def gen_kzltree():
    from k24l import KVYXT_H, KVYXT_C
    from k24a import LBbody
    p = P("kzltree", "The constructor's value at the fields' valuation built from a label and its "
          "children is the tree with that label and those children (Type), or ` (/) ` (Prop).")
    c = Ctx(p, KZT_H)
    g = c.get
    sS, sT, sU, sD, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("J e. %s" % Mm)
    g3, g3r, mO, sZ, x1 = g(G3), g(G3R), g("%s e. _om" % Mm), g("Z e. %s" % D2), g("( 1st ` X ) = J")
    xL = g("X e. %s" % LB("D", "S", "T", "Z"))
    hbr, feta, fL = g(HBRp), g(FETA), g("F e. LW")
    ut = g(k28c.UTD3)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    CTXs = tstr(KZL_CTX)
    zx = kasm.apply(p, c, "kzlxt", KZL_CTX, CLn(fJ), {})
    zlX, zlB = c.st("simpld", [zx], "%s e. %s" % (ZLF, XTh(fJ, "U"))), c.st("simprd", [zx], "%s = %s" % (BL(ZLF, fJ), k28c.SHQ(fJ)))
    zsh = xtsh2(p, c, BJ, bK, "Z", sZ, fJ, fO, kpb, "U", sU, ZLF, zlX)
    zD = c.st("simpld", [zsh], "%s e. %s" % (ZLF, D2))
    ZST = "A. t e. _om ( %s ` ( %s +o t ) ) = ( Z ` t )" % (ZLF, fJ)
    zst = c.st("simprd", [zsh], ZST)
    # the shift of ZL by the fields is Z
    SHZ = SH(ZLF, fJ)
    cv = Ctx(p, (c.t, "n e. _om"))
    SHn = "( n e. _om |-> ( %s ` ( %s +o n ) ) )" % (ZLF, fJ)
    sv = rsp_at(p, cv, "t", "n", "_om", lambda t: "( %s ` ( %s +o %s ) ) = ( Z ` %s )" % (ZLF, fJ, t, t), up(p, zst, ZST, [c.H, cv.H]), cv.get("n e. _om"))
    sm = p.st("mpteq2dva", [sv], "( %s -> %s = ( n e. _om |-> ( Z ` n ) ) )" % (c.H, SHn))
    zfn = c.st("syl", [c.st("syl", [sZ, p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW"), p.st("ffn", [], "( Z : _om --> LW -> Z Fn _om )")], "Z Fn _om")
    zm = c.st("sylib", [zfn, p.st("dffn5", [], "( Z Fn _om <-> Z = ( n e. _om |-> ( Z ` n ) ) )")], "Z = ( n e. _om |-> ( Z ` n ) )")
    cbn = p.st("cbvmptv", [p.st("!cong", [], "( n = v -> ( %s ` ( %s +o n ) ) = ( %s ` ( %s +o v ) ) )" % (ZLF, fJ, ZLF, fJ))], "%s = %s" % (SHn, SHZ))
    shz = c.st("eqtr3d", [c.st("a1i", [cbn], "%s = %s" % (SHn, SHZ)), c.st("eqtr4d", [sm, zm], "%s = Z" % SHn)], "%s = Z" % SHZ)
    # the label of ZL is X
    ZRZ = ZR("D", "J", ZLF)
    assert ZRZ == BL(ZLF, fJ)
    vq = kasm.apply(p, c, "kvqxt", KVQXT_H, KVQXT_CX, {})
    X2 = "( 2nd ` X ) = ( %s KTu %s )" % (VQX, k28c.fo(X1))
    x2 = cg(p, c, c.st("simprd", [vq], X2), x1, X1, "J", X2)
    X2J = X2.replace(X1, "J")
    assert X2J == "( 2nd ` X ) = ( %s KTu %s )" % (VQX, fJ), X2J
    SB0 = KSB(fJ, fJ)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    ka = c.st("syl2anc", [fO, z0, p.st("ksbadd", [], "( ( %s e. _om /\\ (/) e. _om ) -> ( KSb ` <. ( %s +o (/) ) , %s >. ) = (/) )" % (fJ, fJ, fJ))], "( KSb ` <. ( %s +o (/) ) , %s >. ) = (/)" % (fJ, fJ))
    n0 = c.st("syl", [fO, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (fJ, fJ, fJ))], "( %s +o (/) ) = %s" % (fJ, fJ))
    sb0, SB0E = rw(p, c, ka, "( KSb ` <. ( %s +o (/) ) , %s >. ) = (/)" % (fJ, fJ), n0, "( %s +o (/) )" % fJ, fJ)
    assert SB0E == "%s = (/)" % SB0
    SQF_ = k28c.SHQ(fJ)

    def pk(ca):
        ch = [c.H, ca.H]
        aF = ca.get("a e. %s" % fJ)
        aO = ca.st("syl2anc", [aF, up(p, fO, "%s e. _om" % fJ, ch), p.st("elnn", [], "( ( a e. %s /\\ %s e. _om ) -> a e. _om )" % (fJ, fJ))], "a e. _om")
        f1 = ca.st("syl", [aO, p.st("fvmpt", [p.st("!cong", [], "( v = a -> ( %s ` ( %s +o v ) ) = ( %s ` ( %s +o a ) ) )" % (VQX, SB0, VQX, SB0)), p.st("eqid", [], "%s = %s" % (SQF_, SQF_)),
                                              p.st("fvex", [], "( %s ` ( %s +o a ) ) e. _V" % (VQX, SB0))], "( a e. _om -> ( %s ` a ) = ( %s ` ( %s +o a ) ) )" % (SQF_, VQX, SB0))],
                   "( %s ` a ) = ( %s ` ( %s +o a ) )" % (SQF_, VQX, SB0))
        f2 = ca.st("eqtrd", [f1, ca.st("fveq2d", [ca.st("oveq1d", [up(p, sb0, "%s = (/)" % SB0, ch)], "( %s +o a ) = ( (/) +o a )" % SB0)], "( %s ` ( %s +o a ) ) = ( %s ` ( (/) +o a ) )" % (VQX, SB0, VQX))],
                   "( %s ` a ) = ( %s ` ( (/) +o a ) )" % (SQF_, VQX))
        f3 = ca.st("eqtrd", [f2, ca.st("fveq2d", [ca.st("syl", [aO, p.st("nna0r", [], "( a e. _om -> ( (/) +o a ) = a )")], "( (/) +o a ) = a")], "( %s ` ( (/) +o a ) ) = ( %s ` a )" % (VQX, VQX))],
                   "( %s ` a ) = ( %s ` a )" % (SQF_, VQX))
        return f3
    agq = ral_intro(p, c, "k", "a", fJ, lambda k: "( %s ` %s ) = ( %s ` %s )" % (SQF_, k, VQX, k), pk)
    tq = c.st("syl2anc", [c.st("jca", [c.st("jca", [c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % SQF_)], "%s e. _V" % SQF_), c.st("a1i", [p.st("fvex", [], "%s e. _V" % VQX)], "%s e. _V" % VQX)],
                                                    "( %s e. _V /\\ %s e. _V )" % (SQF_, VQX)), fO], "( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om )" % (SQF_, VQX, fJ)), agq,
                          p.st("ktueq", [], "( ( ( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om ) /\\ A. k e. %s ( %s ` k ) = ( %s ` k ) ) -> ( %s KTu %s ) = ( %s KTu %s ) )" % (SQF_, VQX, fJ, fJ, SQF_, VQX, SQF_, fJ, VQX, fJ))],
              "( %s KTu %s ) = ( %s KTu %s )" % (SQF_, fJ, VQX, fJ))
    LBB = LBbody("D", "S", "T", "Z")
    lbv = c.st("syl2anc", [c.st("jca", [sD, c.st("elexd", [sS], "S e. _V")], "( D e. _V /\\ S e. _V )"), c.st("jca", [c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sZ], "Z e. _V")], "( T e. _V /\\ Z e. _V )"),
                           p.st("klbval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V ) ) -> %s = %s )" % (LB("D", "S", "T", "Z"), LBB))], "%s = %s" % (LB("D", "S", "T", "Z"), LBB))
    xLB = c.st("eleqtrd", [xL, lbv], "X e. %s" % LBB)
    assert LBB.startswith("LamL o e. ")
    dom_ = LBB[len("LamL o e. "):].split(" ( ( KCu")[0]
    LBo = lambda o: trep(LBB[len("LamL o e. %s " % dom_):], "o", o)
    li = c.st("syl", [xLB, p.st("lamlinv", [p.st("!cong", [], "( o = ( 1st ` X ) -> %s = %s )" % (LBo("o"), LBo("( 1st ` X )")))],
                                "( X e. %s -> ( X = <. ( 1st ` X ) , ( 2nd ` X ) >. /\\ ( ( 1st ` X ) e. %s /\\ ( 2nd ` X ) e. %s ) ) )" % (LBB, dom_, LBo("( 1st ` X )")))],
              "( X = <. ( 1st ` X ) , ( 2nd ` X ) >. /\\ ( ( 1st ` X ) e. %s /\\ ( 2nd ` X ) e. %s ) )" % (dom_, LBo("( 1st ` X )")))
    xp = c.st("simpld", [li], "X = <. ( 1st ` X ) , ( 2nd ` X ) >.")
    XJ = "<. J , ( %s KTu %s ) >." % (VQX, fJ)
    xj = c.st("eqtrd", [xp, c.st("opeq12d", [x1, x2], "<. ( 1st ` X ) , ( 2nd ` X ) >. = %s" % XJ)], "X = %s" % XJ)
    LABZ = LAB("D", "J", ZLF)
    assert LABZ == "<. J , ( %s KTu %s ) >." % (ZRZ, fJ)
    l1 = c.st("opeq2d", [c.st("eqtrd", [c.st("oveq1d", [zlB], "( %s KTu %s ) = ( %s KTu %s )" % (ZRZ, fJ, SQF_, fJ)), tq], "( %s KTu %s ) = ( %s KTu %s )" % (ZRZ, fJ, VQX, fJ))], "%s = %s" % (LABZ, XJ))
    lab = c.st("eqtr4d", [l1, xj], "%s = X" % LABZ)
    # the constructor's value at ZL
    IFz = FCB[len("( z e. %s |-> " % D2):-2]
    IFZ = trep(IFz, "z", ZLF)
    LWM0 = IFZ[len("if ( %s , (/) , " % PRs):-2]
    fv = c.st("syl", [zD, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> %s = %s )" % (ZLF, IFz, IFZ)), p.st("eqid", [], "%s = %s" % (FCB, FCB)),
                                         p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("ovex", [], "%s e. _V" % LWM0)], "%s e. _V" % IFZ)],
                              "( %s e. %s -> ( %s ` %s ) = %s )" % (ZLF, D2, FCB, ZLF, IFZ))], "( %s ` %s ) = %s" % (FCB, ZLF, IFZ))
    fv1, IF1 = rw(p, c, fv, "( %s ` %s ) = %s" % (FCB, ZLF, IFZ), shz, SHZ, "Z")
    fv2, IF2 = rw(p, c, fv1, IF1, lab, LABZ, "X")
    IF2r = IF2[len("( %s ` %s ) = " % (FCB, ZLF)):]
    LWM2 = IF2r[len("if ( %s , (/) , " % PRs):-2]
    assert LWM2.startswith("( X LWm LamL y e. %s " % BRX), LWM2[:200]
    CH2 = LWM2[len("( X LWm LamL y e. %s " % BRX):-2]
    CHVa = lambda y: trep(CH2, "y", y)
    # Type: the children
    cn = Ctx(p, (c.t, "-. %s" % PRs))
    chn = [c.H, cn.H]
    npr = cn.get("-. %s" % PRs)
    CTXz = CTXs
    zla = p.st("ralrimiva", [p.st("kzlm", [], "( ( %s /\\ t e. suc %s ) -> %s )" % (CTXs, fJ, CLn("t")))], "( %s -> A. t e. suc %s %s )" % (CTXs, fJ, CLn("t")))
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, k), NY(DM3("D", o, k)), KPS(DM3("D", o, k), NY(DM3("D", o, k)), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (RP("D", o), G3Rb(o, "k")), g3r, jM)
    sJ = c.st("syl2anc", [jM, mO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    RAB = "{ k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ { %s } ) ) = 1o }" % (fJ, DM3("D", "J", "k"), "( 1st ` ( 1st ` D ) )")
    rpv = c.st("syl2anc", [sD, c.st("elexd", [sJ], "J e. _V"), p.st("krpval", [], "( ( D e. _V /\\ J e. _V ) -> %s = %s )" % (RPJ, RAB))], "%s = %s" % (RPJ, RAB))
    rpf = c.st("sstrd", [c.st("eqimssd", [rpv], "%s C_ %s" % (RPJ, RAB)), c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (RAB, fJ))], "%s C_ %s" % (RAB, fJ))], "%s C_ %s" % (RPJ, fJ))
    BIM = "%s = %s" % (BRX, INNER("X"))
    bim = kasm.apply(p, c, "kbrim", (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), "Z e. %s" % D2, "X e. %s" % LB("D", "S", "T", "Z")), BIM, {})
    INX = INNER("X")
    INJ = INX.replace(X1, "J")
    bimJ = cg(p, c, bim, x1, X1, "J", BIM)
    assert INJ.startswith("LamL k e. %s " % RPJ)
    INb = lambda k: trep(INJ[len("LamL k e. %s " % RPJ):], "k", k)

    def py(ca):
        ch = chn + [ca.H]
        L = lambda lab, s_: up(p, lab, s_, ch)
        aB = ca.get("d e. %s" % BRX)
        K = "( 1st ` d )"
        aI = ca.st("eleqtrd", [aB, L(bimJ, "%s = %s" % (BRX, INJ))], "d e. %s" % INJ)
        li = ca.st("syl", [aI, p.st("lamlinv", [p.st("!cong", [], "( k = %s -> %s = %s )" % (K, INb("k"), INb(K)))],
                                    "( d e. %s -> ( d = <. %s , ( 2nd ` d ) >. /\\ ( %s e. %s /\\ ( 2nd ` d ) e. %s ) ) )" % (INJ, K, K, RPJ, INb(K)))],
                   "( d = <. %s , ( 2nd ` d ) >. /\\ ( %s e. %s /\\ ( 2nd ` d ) e. %s ) )" % (K, K, RPJ, INb(K)))
        aeq = ca.st("simpld", [li], "d = <. %s , ( 2nd ` d ) >." % K)
        kR = ca.st("simprld", [li], "%s e. %s" % (K, RPJ))
        tC = ca.st("simprrd", [li], "( 2nd ` d ) e. %s" % INb(K))
        assert INb(K) == KCU(dmK(K), NYK(K), ONE, "S", k28c.SHQ(K), UTt), INb(K)[:300]
        kF = ca.st("sseldd", [L(rpf, "%s C_ %s" % (RPJ, fJ)), kR], "%s e. %s" % (K, fJ))
        fOc = L(fO, "%s e. _om" % fJ)
        sK = ca.st("syl2anc", [kF, fOc, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (K, fJ, fJ, K))], "%s e. _om" % K)
        zl = rsp_at(p, ca, "t", K, "suc %s" % fJ, CLn, ca.st("syl", [L(g(CTXs), CTXs), zla], "A. t e. suc %s %s" % (fJ, CLn("t"))),
                    ca.st("syl", [kF, p.st("elelsuc", [], "( %s e. %s -> %s e. suc %s )" % (K, fJ, K, fJ))], "%s e. suc %s" % (K, fJ)))
        zkX = ca.st("simpld", [zl], "%s e. %s" % (ZLn(K), XTh(K, "U")))
        zkB = ca.st("simprd", [zl], "%s = %s" % (BL(ZLn(K), K), k28c.SHQ(K)))
        h1 = rsp_at(p, ca, "k", K, RPJ, lambda k: "A. r e. %s %s" % (XTh(k, "U"), HBRb(k, "r")), L(hbr, HBRp), kR)
        h2 = rsp_at(p, ca, "r", ZLn(K), XTh(K, "U"), lambda r: HBRb(K, r), h1, zkX)
        h3, H3 = rw(p, ca, h2, HBRb(K, ZLn(K)), zkB, BL(ZLn(K), K), k28c.SHQ(K))
        tU = ca.st("eleqtrrd", [tC, h3], "( 2nd ` d ) e. %s" % KCU(dmK(K), NYK(K), ONE, "S", ZLn(K), "U"))
        gK = rsp_at(p, ca, "k", K, RPJ, lambda k: G3Rb("J", k), L(gJ, "A. k e. %s %s" % (RPJ, G3Rb("J", "k"))), kR)
        dK, nY, kpd = ca.st("simp1d", [gK], "%s e. KEx" % dmK(K)), ca.st("simp2d", [gK], "%s e. _om" % NYK(K)), ca.st("simp3d", [gK], KPS(dmK(K), NYK(K), "j"))
        kpdk = ca.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (dmK(K), dmK(K)))],
                                         "( %s <-> %s )" % (KPS(dmK(K), NYK(K), "j"), KPS(dmK(K), NYK(K))))], KPS(dmK(K), NYK(K)))
        ordf = ca.st("syl", [fOc, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
        kss = ca.st("syl2anc", [ordf, kF, p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (fJ, K, fJ, K, fJ))], "%s C_ %s" % (K, fJ))
        kpbK = ca.st("mpd", [L(kpb, KPS(BJ, fJ)), ca.st("syl", [kss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (K, fJ, KPS(BJ, fJ), KPS(BJ, K)))], "( %s -> %s )" % (KPS(BJ, fJ), KPS(BJ, K)))], KPS(BJ, K))
        zksh = xtsh2(p, ca, BJ, L(bK, "%s e. KEx" % BJ), "Z", L(sZ, "Z e. %s" % D2), K, sK, kpbK, "U", L(sU, "U e. %s" % D3), ZLn(K), zkX)
        zkD = ca.st("simpld", [zksh], "%s e. %s" % (ZLn(K), D2))
        XTK = KXT(dmK(K), NYK(K), "S", ZLn(K), "U")
        IOq = "( iota_ m e. %s ( 2nd ` d ) = ( m KTu %s ) )" % (XTK, NYK(K))
        IOC = "( %s e. %s /\\ ( 2nd ` d ) = ( %s KTu %s ) )" % (IOq, XTK, IOq, NYK(K))
        io = ca.st("syl3anc", [ca.st("3jca", [L(sS, "S e. %s" % D1), zkD, L(sU, "U e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, ZLn(K), D2, D3)),
                               ca.st("3jca", [dK, nY, kpdk], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (dmK(K), NYK(K), KPS(dmK(K), NYK(K)))), tU,
                               p.st("kxtio", [], "( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( 2nd ` d ) e. %s ) -> %s )" % (
                                   D1, ZLn(K), D2, D3, dmK(K), NYK(K), KPS(dmK(K), NYK(K)), KCU(dmK(K), NYK(K), ONE, "S", ZLn(K), "U"), IOC))], IOC)
        ioX, ioT = ca.st("simpld", [io], "%s e. %s" % (IOq, XTK)), ca.st("simprd", [io], "( 2nd ` d ) = ( %s KTu %s )" % (IOq, NYK(K)))
        iosh = xtshr(p, ca, "S", L(sS, "S e. %s" % D1), ZLn(K), zkD, "U", L(sU, "U e. %s" % D3), dmK(K), dK, NYK(K), nY, kpdk, IOq, ioX)
        ioD = ca.st("simpld", [iosh], "%s e. %s" % (IOq, D2))
        # the recursive field's value
        zf = zl_field(p, ca, K, kF, fOc, sK)
        KCUq = KCU(dmK(K), NYK(K), CHFb(K, "q'"), "S", ZLn(K), "U")
        IN1 = "if ( %s , (/) , %s )" % (PRs, KCUq)
        FK = FLD(K)
        assert FK.startswith("if ( %s e. %s , %s , " % (K, RPJ, IN1)), FK[:200]
        zf2 = ca.st("eqtrd", [ca.st("eqtrd", [zf, ca.st("iftrued", [kR], "%s = %s" % (FK, IN1))], "( %s ` %s ) = %s" % (ZLF, KSB(fJ, "suc %s" % K), IN1)),
                              ca.st("iffalsed", [L(npr, "-. %s" % PRs)], "%s = %s" % (IN1, KCUq))], "( %s ` %s ) = %s" % (ZLF, KSB(fJ, "suc %s" % K), KCUq))
        # the branch's valuation and the reached valuation with its tuple
        mY = {"Y": "d"}
        VYC = tsub(KVYXT_C, mY)
        vy = kasm.apply(p, ca, "kvyxt", tinst(KVYXT_H, mY), VYC, {"d e. %s" % BRX: aB})
        VYa = VY("D", "S", "T", "Z", "<. X , d >.")
        DMy = DM3("D", X1, K)
        XTy = KXT(DMy, NY(DMy), "S", SH(VQX, KSB(k28c.fo(X1), K)), UTt)
        vyX0 = ca.st("simprld", [vy], "%s e. %s" % (VYa, XTy))
        vyT0 = ca.st("simprrd", [vy], "( 2nd ` d ) = ( %s KTu %s )" % (VYa, NY(DMy)))
        vyX = cg(p, ca, vyX0, L(x1, "( 1st ` X ) = J"), X1, "J", "%s e. %s" % (VYa, XTy))
        vyT = cg(p, ca, vyT0, L(x1, "( 1st ` X ) = J"), X1, "J", "( 2nd ` d ) = ( %s KTu %s )" % (VYa, NY(DMy)))
        XTyJ = XTy.replace(X1, "J")
        assert XTyJ == KXT(dmK(K), NYK(K), "S", k28c.SHQ(K), UTt), XTyJ[:300]
        shqD = ca.st("syl2anc", [ca.st("simpld", [xtsh2(p, ca, BJ, L(bK, "%s e. KEx" % BJ), "Z", L(sZ, "Z e. %s" % D2), fJ, fOc, L(kpb, KPS(BJ, fJ)), UTt, L(ut, k28c.UTD3), VQX,
                                                         cg(p, ca, ca.st("simpld", [kasm.apply(p, ca, "kvqxt", KVQXT_H, KVQXT_CX, {})], VQXT1), L(x1, "( 1st ` X ) = J"), X1, "J", VQXT1))], "%s e. %s" % (VQX, D2)),
                                 ca.st("simpld", [ca.st("syl2anc", [fOc, kF, p.st("ksbkg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (fJ, K, fJ, KSB(fJ, K), K, KSB(fJ, K), fJ))],
                                                          "( %s e. _om /\\ ( %s +o %s ) = %s )" % (KSB(fJ, K), K, KSB(fJ, K), fJ))], "%s e. _om" % KSB(fJ, K)),
                                 p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (VQX, D2, KSB(fJ, K), k28c.SHQ(K), D2))], "%s e. %s" % (k28c.SHQ(K), D2))
        vysh = xtsh2(p, ca, dmK(K), dK, k28c.SHQ(K), shqD, NYK(K), nY, kpdk, UTt, L(ut, k28c.UTD3), VYa, vyX)
        vyD = ca.st("simpld", [vysh], "%s e. %s" % (VYa, D2))
        tt = ca.st("eqtr3d", [vyT, ioT], "( %s KTu %s ) = ( %s KTu %s )" % (VYa, NYK(K), IOq, NYK(K)))
        ag = ca.st("mpd", [tt, ca.st("syl2anc", [ca.st("jca", [ca.st("elexd", [vyD], "%s e. _V" % VYa), ca.st("elexd", [ioD], "%s e. _V" % IOq)], "( %s e. _V /\\ %s e. _V )" % (VYa, IOq)), nY,
                                                p.st("ktuinj", [], "( ( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om ) -> ( ( %s KTu %s ) = ( %s KTu %s ) -> A. k e. %s ( %s ` k ) = ( %s ` k ) ) )" % (
                                                    VYa, IOq, NYK(K), VYa, NYK(K), IOq, NYK(K), NYK(K), VYa, IOq))],
                                        "( ( %s KTu %s ) = ( %s KTu %s ) -> A. k e. %s ( %s ` k ) = ( %s ` k ) )" % (VYa, NYK(K), IOq, NYK(K), NYK(K), VYa, IOq))],
                     "A. k e. %s ( %s ` k ) = ( %s ` k )" % (NYK(K), VYa, IOq))
        ago = ca.st("sylib", [ag, p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( ( %s ` k ) = ( %s ` k ) <-> ( %s ` o ) = ( %s ` o ) ) )" % (VYa, IOq, VYa, IOq))],
                                       "( A. k e. %s ( %s ` k ) = ( %s ` k ) <-> A. o e. %s ( %s ` o ) = ( %s ` o ) )" % (NYK(K), VYa, IOq, NYK(K), VYa, IOq))],
                      "A. o e. %s ( %s ` o ) = ( %s ` o )" % (NYK(K), VYa, IOq))
        kcV = ca.st("a1i", [p.st("fvex", [], "%s e. _V" % KCUq)], "%s e. _V" % KCUq)
        kx = kawext(p, ca, NYK(K), nY, IOq, ioD, KCUq, kcV, VYa, vyD, ago)
        CHq = CHFb(K, "q'")
        CHn = CHFb(K, "n")
        cfq = Ctx(p, (ca.t, "n e. %s" % D2))
        cfl = cfq.st("syl", [up(p, fL, "F e. LW", ch + [cfq.H]), p.st("kuima", [], "( F e. LW -> ( F \" { <. %s , ( n KTu %s ) >. } ) e. LW )" % (K, NYK(K)))], "( F \" { <. %s , ( n KTu %s ) >. } ) e. LW" % (K, NYK(K)))
        cff = p.st("fmptd", [cfl, p.st("eqid", [], "%s = %s" % (CHn, CHn))], "( %s -> %s : %s --> LW )" % (ca.H, CHn, D2))
        cfm = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                             p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, CHn, FD, CHn, D2))], "( %s e. %s <-> %s : %s --> LW )" % (CHn, FD, CHn, D2))
        cfDn = ca.st("mpbird", [cff, ca.st("a1i", [cfm], "( %s e. %s <-> %s : %s --> LW )" % (CHn, FD, CHn, D2))], "%s e. %s" % (CHn, FD))
        cbq = p.st("cbvmptv", [p.st("!cong", [], "( n = q' -> ( F \" { <. %s , ( n KTu %s ) >. } ) = ( F \" { <. %s , ( q' KTu %s ) >. } ) )" % (K, NYK(K), K, NYK(K)))], "%s = %s" % (CHn, CHq))
        cfD = ca.st("eqeltrrid", [cbq, cfDn], "%s e. %s" % (CHq, FD))
        CUB = lambda e, r: "( %s -> A. q e. %s ( KAw ` <. %s , <. %s , q >. >. ) = ( %s ` q ) )" % (KPS(e, NYK(K)), KXT(e, NYK(K), "S", r, "U"), KCU(e, NYK(K), CHq, "S", r, "U"), NYK(K), CHq)
        cu0 = ca.st("sylc", [nY, ca.st("jca", [ca.st("jca", [L(sS, "S e. %s" % D1), L(sU, "U e. %s" % D3)], "( S e. %s /\\ U e. %s )" % (D1, D3)), cfD], "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, CHq, FD)),
                             p.st("kcuapp", [], "( %s e. _om -> ( ( ( S e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NYK(K), D1, D3, CHq, FD, D2, CUB("e", "r")))],
                     "A. e e. KEx A. r e. %s %s" % (D2, CUB("e", "r")))
        cu1 = rsp_at(p, ca, "e", dmK(K), "KEx", lambda e: "A. r e. %s %s" % (D2, CUB(e, "r")), cu0, dK)
        cu2 = rsp_at(p, ca, "r", ZLn(K), D2, lambda r: CUB(dmK(K), r), cu1, zkD)
        cu3 = ca.st("mpd", [kpdk, cu2], "A. q e. %s ( KAw ` <. %s , <. %s , q >. >. ) = ( %s ` q )" % (XTK, KCUq, NYK(K), CHq))
        cu4 = rsp_at(p, ca, "q", IOq, XTK, lambda q: "( KAw ` <. %s , <. %s , %s >. >. ) = ( %s ` %s )" % (KCUq, NYK(K), q, CHq, q), cu3, ioX)
        FB = "( F \" { <. %s , ( %s KTu %s ) >. } )" % (K, IOq, NYK(K))
        fbV = ca.st("syl", [up(p, fL, "F e. LW", ch), p.st("imaexg", [], "( F e. LW -> %s e. _V )" % FB)], "%s e. _V" % FB)
        cqn = ca.st("syl2anc", [ioD, fbV, p.st("fvmptg", [p.st("!cong", [], "( n = %s -> ( F \" { <. %s , ( n KTu %s ) >. } ) = %s )" % (IOq, K, NYK(K), FB)), p.st("eqid", [], "%s = %s" % (CHn, CHn))],
                                                        "( ( %s e. %s /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (IOq, D2, FB, CHn, IOq, FB))], "( %s ` %s ) = %s" % (CHn, IOq, FB))
        cq = ca.st("eqtr3d", [ca.st("a1i", [p.st("fveq1i", [cbq], "( %s ` %s ) = ( %s ` %s )" % (CHn, IOq, CHq, IOq))], "( %s ` %s ) = ( %s ` %s )" % (CHn, IOq, CHq, IOq)), cqn], "( %s ` %s ) = %s" % (CHq, IOq, FB))
        fa = ca.st("imaeq2d", [ca.st("sneqd", [ca.st("eqtr4d", [ca.st("opeq2d", [ca.st("eqcomd", [ioT], "( %s KTu %s ) = ( 2nd ` d )" % (IOq, NYK(K)))], "<. %s , ( %s KTu %s ) >. = <. %s , ( 2nd ` d ) >." % (K, IOq, NYK(K), K)), aeq],
                                                               "<. %s , ( %s KTu %s ) >. = d" % (K, IOq, NYK(K)))], "{ <. %s , ( %s KTu %s ) >. } = { d }" % (K, IOq, NYK(K)))], "%s = ( F \" { d } )" % FB)
        CHA = CHVa("d")
        assert CHA == "( KAw ` <. ( %s ` %s ) , <. %s , %s >. >. )" % (ZLF, KSB(fJ, "suc %s" % K), NYK(K), VYa), CHA[:300]
        e0 = ca.st("syl", [zf2, p.st("!cong", [], "( ( %s ` %s ) = %s -> %s = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (ZLF, KSB(fJ, "suc %s" % K), KCUq, CHA, KCUq, NYK(K), VYa))],
                   "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (CHA, KCUq, NYK(K), VYa))
        return ca.st("eqtrd", [ca.st("eqtrd", [ca.st("eqtrd", [ca.st("eqtrd", [e0, kx], "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (CHA, KCUq, NYK(K), IOq)), cu4], "%s = ( %s ` %s )" % (CHA, CHq, IOq)), cq],
                                       "%s = %s" % (CHA, FB)), fa], "%s = ( F \" { d } )" % CHA)
    ral = ral_intro(p, cn, "y", "d", BRX, lambda y: "%s = ( F \" { %s } )" % (CHVa(y), y), py)
    le = cn.st("syl", [ral, p.st("lamleq", [], "( A. y e. %s %s = ( F \" { y } ) -> LamL y e. %s %s = LamL y e. %s ( F \" { y } ) )" % (BRX, CH2, BRX, CH2, BRX))],
               "LamL y e. %s %s = LamL y e. %s ( F \" { y } )" % (BRX, CH2, BRX))
    lf = cn.st("eqtrd", [le, up(p, feta, FETA, chn)], "LamL y e. %s %s = F" % (BRX, CH2))
    tn = cn.st("eqtr4d", [cn.st("eqtrd", [cn.st("iffalsed", [npr], "%s = %s" % (IF2r, LWM2)), cn.st("oveq2d", [lf], "%s = ( X LWm F )" % LWM2)], "%s = ( X LWm F )" % IF2r),
                          cn.st("iffalsed", [npr], "if ( %s , (/) , ( X LWm F ) ) = ( X LWm F )" % PRs)], "%s = if ( %s , (/) , ( X LWm F ) )" % (IF2r, PRs))
    cp = Ctx(p, (c.t, PRs))
    tp = cp.st("eqtr4d", [cp.st("iftrued", [cp.get(PRs)], "%s = (/)" % IF2r), cp.st("iftrued", [cp.get(PRs)], "if ( %s , (/) , ( X LWm F ) ) = (/)" % PRs)], "%s = if ( %s , (/) , ( X LWm F ) )" % (IF2r, PRs))
    tt = p.st("pm2.61dan", [tp, tn], "( %s -> %s = if ( %s , (/) , ( X LWm F ) ) )" % (c.H, IF2r, PRs))
    c.st("eqtrd", [fv2, tt], KZT_C)
    p.done()


if __name__ == "__main__":
    gen_kzltree()
    open("k28l.msrc", "w").write("\n".join(kh.L) + "\n")
