#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), fourteenth part:
` kihrb ` : a valuation ` q ` reached through the binders of the right
side's induction hypothesis of field ` K ` (the field's domain ` E ` at the
recursor's levels, lifted over the motive and the minor premises above the
earlier fields and over the later fields) is read back as the valuation of
the field's domain over the constructor's valuation ` ZC ` shifted past the
later fields, at the type's levels: the unique one with ` q ` 's tuple
( ` kxtbk ` with the read-back base computed from ` ZC ` agreeing with
` W ` on the fields and on the parameters, ` kcutu ` , ` kxtio ` ,
` kxteq ` ).  Writes k30n.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, KPS, rw, up
from k13c import ral_intro, rsp_at
from k16a import LIFT, INSL
from k16b import Mm, Fs, USp, KLO
from k16c import XTl, KIl
from k16d import elnn_l, fvmpt_at
from k24a import KSB
from k24b import one_fd
from k24a import ONE
from karith import Arith

fJ = Fs("J")
SBK = KSB(fJ, "K")
NE = "( KNy ` E )"
SGj = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` s ) )" % USp
SGp = "( j' e. _om |-> ( ( KEv ` ( %s ` j' ) ) ` s ) )" % USp
BKq = LIFT(LIFT(INSL("E", USp), "suc %s" % Mm, "K"), SBK, "(/)")
RBq = "( m e. _om |-> ( ( l e. _om |-> ( V ` if ( l e. %s , l , ( %s +o l ) ) ) ) ` if ( m e. ( K +o %s ) , m , ( suc %s +o m ) ) ) )" % (NE, SBK, NE, Mm)
RBASE = "( v e. _om |-> ( ( w e. _om |-> ( W ` ( %s +o w ) ) ) ` if ( v e. K , v , ( suc %s +o v ) ) ) )" % (SBK, Mm)
SHk = "( n e. _om |-> ( Z ` ( %s +o n ) ) )" % SBK
XTU = XTl("E", NE, SHk, SGp, "U")
IOq = "( iota_ m e. %s ( V KTu %s ) = ( m KTu %s ) )" % (XTU, NE, NE)
FVZ = "A. o e. %s ( Z ` o ) = ( W ` o )" % fJ
PRM = "A. j e. _om ( Z ` ( %s +o j ) ) = ( W ` ( %s +o ( suc %s +o j ) ) )" % (fJ, fJ, Mm)
KIHRB_H = (("s e. %s" % D1, "U e. %s" % D3, "W e. %s" % D2), (("E e. KEx", "%s e. _om" % NE, KPS("E", NE)), ("%s e. _om" % fJ, "K e. %s" % fJ, "%s e. _om" % Mm)),
           (("Z e. %s" % D2, FVZ, PRM), "V e. %s" % XTl(BKq, NE, "W", "s", "U")))
KIHRB_C = "( %s e. %s /\\ %s = %s /\\ A. o e. %s ( %s ` o ) = ( V ` o ) )" % (RBq, XTU, IOq, RBq, NE, RBq)


def gen_kihrb():
    p = P("kihrb", "A valuation of the binders of the right side's induction hypothesis of a field, read back, is the unique valuation of the field's domain over the constructor's valuation with its tuple.")
    c = Ctx(p, KIHRB_H)
    g = c.get
    sS, sU, sW, sE, nO, kpE, sF, kF, sM, sZ, fvz, prm, qX = [g(x) for x in ("s e. %s" % D1, "U e. %s" % D3, "W e. %s" % D2, "E e. KEx", "%s e. _om" % NE, KPS("E", NE), "%s e. _om" % fJ,
                                                                         "K e. %s" % fJ, "%s e. _om" % Mm, "Z e. %s" % D2, FVZ, PRM, "V e. %s" % XTl(BKq, NE, "W", "s", "U"))]
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    sK = elnn_l(p, c, "K", kF, fJ, sF)
    sm1 = c.st("syl", [sM, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Mm, Mm))], "suc %s e. _om" % Mm)
    kb = c.st("syl2anc", [sF, kF, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (fJ, fJ, SBK, SBK, fJ))], "( %s e. _om /\\ ( K +o %s ) = %s )" % (SBK, SBK, fJ))
    sB, kbf = c.st("simpld", [kb], "%s e. _om" % SBK), c.st("simprd", [kb], "( K +o %s ) = %s" % (SBK, fJ))
    # kxtbk
    H1 = "( ( ( s e. %s /\\ W e. %s /\\ U e. %s ) /\\ ( ( E e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) ) /\\ ( suc %s e. _om /\\ K e. _om /\\ %s e. _om ) /\\ V e. %s )" % (
        D1, D2, D3, NE, KPS("E", NE), USp, KLO, Mm, SBK, XTl(BKq, NE, "W", "s", "U"))
    xb = c.st("syl", [c.st("3jca", [c.st("jca", [c.st("3jca", [sS, sW, sU], "( s e. %s /\\ W e. %s /\\ U e. %s )" % (D1, D2, D3)),
                                                 c.st("jca", [c.st("3jca", [sE, nO, kpE], "( E e. KEx /\\ %s e. _om /\\ %s )" % (NE, KPS("E", NE))), us], "( ( E e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s )" % (NE, KPS("E", NE), USp, KLO))],
                                          "( ( s e. %s /\\ W e. %s /\\ U e. %s ) /\\ ( ( E e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) )" % (D1, D2, D3, NE, KPS("E", NE), USp, KLO)),
                                    c.st("3jca", [sm1, sK, sB], "( suc %s e. _om /\\ K e. _om /\\ %s e. _om )" % (Mm, SBK)), qX], H1),
                      p.st("kxtbk", [], "( %s -> %s e. %s )" % (H1, RBq, XTl("E", NE, RBASE, SGj, "U")))], "%s e. %s" % (RBq, XTl("E", NE, RBASE, SGj, "U")))
    # the read-back base is ZC shifted past the later fields
    cv = Ctx(p, (c.t, "v e. _om"))
    ch = [c.H, cv.H]
    L = lambda lab, s_: up(p, lab, s_, ch)
    vO = cv.get("v e. _om")
    IFv = "if ( v e. K , v , ( suc %s +o v ) )" % Mm
    SH = "( w e. _om |-> ( W ` ( %s +o w ) ) )" % SBK
    TGT = "( %s ` %s ) = ( Z ` ( %s +o v ) )" % (SH, IFv, SBK)
    c1 = Ctx(p, (cv.t, "v e. K"))
    ch1 = [c.H, cv.H, c1.H]
    vK = c1.get("v e. K")
    A1 = Arith(p, c1, {SBK: up(p, sB, "%s e. _om" % SBK, ch1), "v": up(p, vO, "v e. _om", [cv.H, c1.H]), "K": up(p, sK, "K e. _om", ch1)})
    f1 = c1.st("eqtrd", [c1.st("fveq2d", [c1.st("iftrued", [vK], "%s = v" % IFv)], "( %s ` %s ) = ( %s ` v )" % (SH, IFv, SH)),
                         fvmpt_at(p, c1, "w", SH, lambda w: "( W ` ( %s +o %s ) )" % (SBK, w), "v", up(p, vO, "v e. _om", [cv.H, c1.H]), p.st("fvex", [], "( W ` ( %s +o v ) ) e. _V" % SBK))],
                "( %s ` %s ) = ( W ` ( %s +o v ) )" % (SH, IFv, SBK))
    lt = c1.st("eleqtrd", [c1.st("mpbid", [vK, c1.st("syl3anc", [up(p, vO, "v e. _om", [cv.H, c1.H]), up(p, sK, "K e. _om", ch1), up(p, sB, "%s e. _om" % SBK, ch1),
                                                                 p.st("nnaord", [], "( ( v e. _om /\\ K e. _om /\\ %s e. _om ) -> ( v e. K <-> ( %s +o v ) e. ( %s +o K ) ) )" % (SBK, SBK, SBK))],
                                                       "( v e. K <-> ( %s +o v ) e. ( %s +o K ) )" % (SBK, SBK))], "( %s +o v ) e. ( %s +o K )" % (SBK, SBK)),
                           c1.st("eqtrd", [A1.eq("( %s +o K )" % SBK, "( K +o %s )" % SBK), up(p, kbf, "( K +o %s ) = %s" % (SBK, fJ), ch1)], "( %s +o K ) = %s" % (SBK, fJ))],
                "( %s +o v ) e. %s" % (SBK, fJ))
    zw = rsp_at(p, c1, "o", "( %s +o v )" % SBK, fJ, lambda o: "( Z ` %s ) = ( W ` %s )" % (o, o), up(p, fvz, FVZ, ch1), lt)
    g1 = c1.st("eqtr4d", [f1, zw], TGT)
    c2 = Ctx(p, (cv.t, "-. v e. K"))
    ch2 = [c.H, cv.H, c2.H]
    vO2, sK2 = up(p, vO, "v e. _om", [cv.H, c2.H]), up(p, sK, "K e. _om", ch2)
    nvk = c2.get("-. v e. K")
    ss = c2.st("mpbird", [nvk, c2.st("syl2anc", [c2.st("syl", [sK2, p.st("nnon", [], "( K e. _om -> K e. On )")], "K e. On"), c2.st("syl", [vO2, p.st("nnon", [], "( v e. _om -> v e. On )")], "v e. On"),
                                                 p.st("ontri1", [], "( ( K e. On /\\ v e. On ) -> ( K C_ v <-> -. v e. K ) )")], "( K C_ v <-> -. v e. K )")], "K C_ v")
    EX = "E. u e. _om ( K +o u ) = v"
    ex = c2.st("mpbid", [ss, c2.st("syl2anc", [sK2, vO2, p.st("nnawordex", [], "( ( K e. _om /\\ v e. _om ) -> ( K C_ v <-> %s ) )" % EX)], "( K C_ v <-> %s )" % EX)], EX)
    c3 = Ctx(p, (((cv.t, "-. v e. K"), "u e. _om"), "( K +o u ) = v"))
    ch3 = [c.H, c3.H]
    uO, ue = c3.get("u e. _om"), c3.get("( K +o u ) = v")
    U3 = lambda lab, s_: up(p, lab, s_, ch3)
    vO3 = up(p, vO, "v e. _om", [cv.H, c3.H])
    A3 = Arith(p, c3, {SBK: U3(sB, "%s e. _om" % SBK), "K": U3(sK, "K e. _om"), Mm: U3(sM, "%s e. _om" % Mm), "u": uO, "v": vO3})
    MV = "( suc %s +o v )" % Mm
    i3 = c3.st("iffalsed", [c3.get("-. v e. K")], "%s = %s" % (IFv, MV))
    mvO = A3.mem(MV)
    l1 = c3.st("eqtrd", [c3.st("fveq2d", [i3], "( %s ` %s ) = ( %s ` %s )" % (SH, IFv, SH, MV)),
                         fvmpt_at(p, c3, "w", SH, lambda w: "( W ` ( %s +o %s ) )" % (SBK, w), MV, mvO, p.st("fvex", [], "( W ` ( %s +o %s ) ) e. _V" % (SBK, MV)))],
                "( %s ` %s ) = ( W ` ( %s +o %s ) )" % (SH, IFv, SBK, MV))
    vku = c3.st("eqcomd", [ue], "v = ( K +o u )")
    KU = "( K +o u )"
    a1 = c3.st("oveq2d", [c3.st("oveq2d", [vku], "%s = ( suc %s +o %s )" % (MV, Mm, KU))], "( %s +o %s ) = ( %s +o ( suc %s +o %s ) )" % (SBK, MV, SBK, Mm, KU))
    KS = "( K +o %s )" % SBK
    a2 = A3.eq("( %s +o ( suc %s +o %s ) )" % (SBK, Mm, KU), "( %s +o ( suc %s +o u ) )" % (KS, Mm))
    a3 = c3.st("oveq1d", [U3(kbf, "%s = %s" % (KS, fJ))], "( %s +o ( suc %s +o u ) ) = ( %s +o ( suc %s +o u ) )" % (KS, Mm, fJ, Mm))
    ae = c3.st("eqtrd", [c3.st("eqtrd", [a1, a2], "( %s +o %s ) = ( %s +o ( suc %s +o u ) )" % (SBK, MV, KS, Mm)), a3], "( %s +o %s ) = ( %s +o ( suc %s +o u ) )" % (SBK, MV, fJ, Mm))
    l2 = c3.st("eqtrd", [l1, c3.st("fveq2d", [ae], "( W ` ( %s +o %s ) ) = ( W ` ( %s +o ( suc %s +o u ) ) )" % (SBK, MV, fJ, Mm))], "( %s ` %s ) = ( W ` ( %s +o ( suc %s +o u ) ) )" % (SH, IFv, fJ, Mm))
    pr = rsp_at(p, c3, "j", "u", "_om", lambda j: "( Z ` ( %s +o %s ) ) = ( W ` ( %s +o ( suc %s +o %s ) ) )" % (fJ, j, fJ, Mm, j), U3(prm, PRM), uO)
    b1 = c3.st("oveq2d", [vku], "( %s +o v ) = ( %s +o %s )" % (SBK, SBK, KU))
    b2 = A3.eq("( %s +o %s )" % (SBK, KU), "( %s +o u )" % KS)
    b3 = c3.st("oveq1d", [U3(kbf, "%s = %s" % (KS, fJ))], "( %s +o u ) = ( %s +o u )" % (KS, fJ))
    be = c3.st("eqtrd", [c3.st("eqtrd", [b1, b2], "( %s +o v ) = ( %s +o u )" % (SBK, KS)), b3], "( %s +o v ) = ( %s +o u )" % (SBK, fJ))
    r1 = c3.st("fveq2d", [be], "( Z ` ( %s +o v ) ) = ( Z ` ( %s +o u ) )" % (SBK, fJ))
    g3 = c3.st("eqtr4d", [l2, c3.st("eqtrd", [r1, pr], "( Z ` ( %s +o v ) ) = ( W ` ( %s +o ( suc %s +o u ) ) )" % (SBK, fJ, Mm))], TGT)
    g3e = p.st("rexlimdva2", [g3], "( ( %s /\\ -. v e. K ) -> ( %s -> %s ) )" % (cv.H, EX, TGT))
    g2 = c2.st("mpd", [ex, g3e], TGT)
    gv = p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (cv.H, TGT))
    RBf = "( v e. _om |-> ( Z ` ( %s +o v ) ) )" % SBK
    mp = p.st("mpteq2dva", [gv], "( %s -> %s = %s )" % (c.H, RBASE, RBf))
    cbn = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = n -> ( Z ` ( %s +o v ) ) = ( Z ` ( %s +o n ) ) )" % (SBK, SBK))], "%s = %s" % (RBf, SHk))], "%s = %s" % (RBf, SHk))
    rbe = c.st("eqtrd", [mp, cbn], "%s = %s" % (RBASE, SHk))
    ej = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> ( ( KEv ` ( %s ` j ) ) ` s ) = ( ( KEv ` ( %s ` j' ) ) ` s ) )" % (USp, USp))], "%s = %s" % (SGj, SGp))], "%s = %s" % (SGj, SGp))
    x1, X1 = rw(p, c, xb, "%s e. %s" % (RBq, XTl("E", NE, RBASE, SGj, "U")), rbe, RBASE, SHk)
    x2, X2 = rw(p, c, x1, X1, ej, SGj, SGp)
    assert X2 == "%s e. %s" % (RBq, XTU)
    # the entries below the binder count
    KO = "( K +o %s )" % NE
    M1l = "( l e. _om |-> ( V ` if ( l e. %s , l , ( %s +o l ) ) ) )" % (NE, SBK)
    IFm = lambda m: "if ( %s e. %s , %s , ( suc %s +o %s ) )" % (m, KO, m, Mm, m)
    IFl = lambda l: "if ( %s e. %s , %s , ( %s +o %s ) )" % (l, NE, l, SBK, l)

    def pent(c5):
        ch5 = [c.H, c5.H]
        bl = c5.get("b e. %s" % NE)
        bo = elnn_l(p, c5, "b", bl, NE, up(p, nO, "%s e. _om" % NE, ch5))
        f1_ = fvmpt_at(p, c5, "m", RBq, lambda m: "( %s ` %s )" % (M1l, IFm(m)), "b", bo, p.st("fvex", [], "( %s ` %s ) e. _V" % (M1l, IFm("b"))))
        oss = c5.st("syl2anc", [up(p, nO, "%s e. _om" % NE, ch5), up(p, sK, "K e. _om", ch5), p.st("nnaword2", [], "( ( %s e. _om /\\ K e. _om ) -> %s C_ %s )" % (NE, NE, KO))], "%s C_ %s" % (NE, KO))
        bk = c5.st("sseldd", [oss, bl], "b e. %s" % KO)
        f2_ = c5.st("fveq2d", [c5.st("iftrued", [bk], "%s = b" % IFm("b"))], "( %s ` %s ) = ( %s ` b )" % (M1l, IFm("b"), M1l))
        f3_ = fvmpt_at(p, c5, "l", M1l, lambda l: "( V ` %s )" % IFl(l), "b", bo, p.st("fvex", [], "( V ` %s ) e. _V" % IFl("b")))
        f4_ = c5.st("fveq2d", [c5.st("iftrued", [bl], "%s = b" % IFl("b"))], "( V ` %s ) = ( V ` b )" % IFl("b"))
        return c5.st("eqtrd", [c5.st("eqtrd", [c5.st("eqtrd", [f1_, f2_], "( %s ` b ) = ( %s ` b )" % (RBq, M1l)), f3_], "( %s ` b ) = ( V ` %s )" % (RBq, IFl("b"))), f4_], "( %s ` b ) = ( V ` b )" % RBq)
    ent = ral_intro(p, c, "o", "b", NE, lambda o: "( %s ` %s ) = ( V ` %s )" % (RBq, o, o), pent)
    # V e. D2 ( kbkg , kxtshr )
    from k30j import KBKG_H, KBKG_C, NPIn
    from kasm import tinst, tsub
    mB = {"X": "E", "G": USp, "A": "suc %s" % Mm, "K": "K", "L": SBK}
    KBC = tsub(KBKG_C, mB)
    NX = NPIn("E")
    BKG = tsub(LIFT(LIFT(INSL("X", "G"), "A", "K"), "L", "(/)"), mB)
    assert BKG == BKq
    kbg = c.st("syl", [c.st("jca", [c.st("jca", [sE, us], "( E e. KEx /\\ %s e. %s )" % (USp, KLO)), c.st("3jca", [sm1, sK, sB], "( suc %s e. _om /\\ K e. _om /\\ %s e. _om )" % (Mm, SBK))],
                                "( ( E e. KEx /\\ %s e. %s ) /\\ ( suc %s e. _om /\\ K e. _om /\\ %s e. _om ) )" % (USp, KLO, Mm, SBK)),
                       p.st("kbkg", [], "( ( ( E e. KEx /\\ %s e. %s ) /\\ ( suc %s e. _om /\\ K e. _om /\\ %s e. _om ) ) -> %s )" % (USp, KLO, Mm, SBK, KBC))], KBC)
    k1 = c.st("simp1d", [kbg], "( %s = %s /\\ %s = %s )" % (NE, NX, NPIn(BKq), NX))
    nyx = c.st("simpld", [k1], "%s = %s" % (NE, NX))
    k2 = c.st("simp2d", [kbg], "( %s e. KEx /\\ %s )" % (BKq, KPS(BKq, NX)))
    bkK, kpB0 = c.st("simpld", [k2], "%s e. KEx" % BKq), c.st("simprd", [k2], KPS(BKq, NX))
    kpB, _ = rw(p, c, kpB0, KPS(BKq, NX), c.st("eqcomd", [nyx], "%s = %s" % (NX, NE)), NX, NE)
    SWU = "( s e. %s /\\ W e. %s /\\ U e. %s )" % (D1, D2, D3)
    EKP = "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BKq, NE, KPS(BKq, NE))
    SHR = "( V e. %s /\\ A. v e. _om ( V ` ( %s +o v ) ) = ( W ` v ) )" % (D2, NE)
    vsh = c.st("syl", [c.st("jca", [c.st("jca", [c.st("3jca", [sS, sW, sU], SWU), c.st("3jca", [bkK, nO, kpB], EKP)], "( %s /\\ %s )" % (SWU, EKP)), qX],
                                    "( ( %s /\\ %s ) /\\ V e. %s )" % (SWU, EKP, XTl(BKq, NE, "W", "s", "U"))),
                       p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ V e. %s ) -> %s )" % (SWU, EKP, XTl(BKq, NE, "W", "s", "U"), SHR))], SHR)
    vD = c.st("simpld", [vsh], "V e. %s" % D2)
    # the tuple of the read-back valuation is V's
    VT = "( V KTu %s )" % NE
    RT = "( %s KTu %s )" % (RBq, NE)
    sgD = c.st("eqeltrd", [c.st("eqcomd", [ej], "%s = %s" % (SGp, SGj)), c.st("syl2anc", [sS, us, p.st("kusucl", [], "( ( s e. %s /\\ %s e. %s ) -> %s e. %s )" % (D1, USp, KLO, SGj, D1))], "%s e. %s" % (SGj, D1))],
               "%s e. %s" % (SGp, D1))
    SHW = "( w e. _om |-> ( W ` ( %s +o w ) ) )" % SBK
    shw = c.st("syl2anc", [sW, sB, p.st("kshncl", [], "( ( W e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, SBK, SHW, D2))], "%s e. %s" % (SHW, D2))
    rbaseD = c.st("syl3anc", [shw, sm1, sK, p.st("kmapcl", [], "( ( %s e. %s /\\ suc %s e. _om /\\ K e. _om ) -> %s e. %s )" % (SHW, D2, Mm, RBASE, D2))], "%s e. %s" % (RBASE, D2))
    shD = c.st("eqeltrrd", [rbe, rbaseD], "%s e. %s" % (SHk, D2))
    GSU = "( %s e. %s /\\ %s e. %s /\\ U e. %s )" % (SGp, D1, SHk, D2, D3)
    gsu = c.st("3jca", [sgD, shD, sU], GSU)
    EKN = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NE, KPS("E", NE))
    ekn = c.st("3jca", [sE, nO, kpE], EKN)
    rsh = c.st("syl", [c.st("jca", [c.st("jca", [gsu, ekn], "( %s /\\ %s )" % (GSU, EKN)), x2], "( ( %s /\\ %s ) /\\ %s e. %s )" % (GSU, EKN, RBq, XTU)),
                       p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ %s e. %s ) -> ( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) ) )" % (GSU, EKN, RBq, XTU, RBq, D2, RBq, NE, SHk))],
               "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (RBq, D2, RBq, NE, SHk))
    rbD = c.st("simpld", [rsh], "%s e. %s" % (RBq, D2))
    entk = ral_intro(p, c, "k", "b", NE, lambda k: "( %s ` %s ) = ( V ` %s )" % (RBq, k, k), pent)
    RVN = "( ( %s e. _V /\\ V e. _V ) /\\ %s e. _om )" % (RBq, NE)
    rvn = c.st("jca", [c.st("jca", [c.st("elexd", [rbD], "%s e. _V" % RBq), c.st("elexd", [vD], "V e. _V")], "( %s e. _V /\\ V e. _V )" % RBq), nO], RVN)
    tq = c.st("syl2anc", [rvn, entk, p.st("ktueq", [], "( ( %s /\\ A. k e. %s ( %s ` k ) = ( V ` k ) ) -> %s = %s )" % (RVN, NE, RBq, RT, VT))], "%s = %s" % (RT, VT))
    # V's tuple is a tuple of the read-back telescope
    oD = one_fd(p, c)
    o0 = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"),
                           fvmpt_at(p, c, "h", ONE, lambda h: "1o", RBq, rbD, p.st("1oex", [], "1o e. _V"), dom=D2)], "(/) e. ( %s ` %s )" % (ONE, RBq))
    CUB = lambda e, r: "( %s -> A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s ) )" % (KPS(e, NE), XTl(e, NE, r, SGp, "U"), ONE, NE, "( ( KCu ` %s ) ` <. %s , <. %s , <. %s , <. %s , U >. >. >. >. )" % (e, NE, ONE, SGp, r))
    CTXU = "( ( %s e. %s /\\ U e. %s ) /\\ %s e. %s )" % (SGp, D1, D3, ONE, "( LW ^m ( LW ^m _om ) )")
    k1_ = c.st("sylc", [nO, c.st("jca", [c.st("jca", [sgD, sU], "( %s e. %s /\\ U e. %s )" % (SGp, D1, D3)), oD], CTXU),
                        p.st("kcutu", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (NE, CTXU, D2, CUB("e", "r")))], "A. e e. KEx A. r e. %s %s" % (D2, CUB("e", "r")))
    k2_ = c.st("sylc", [c.st("jca", [sE, shD], "( E e. KEx /\\ %s e. %s )" % (SHk, D2)), k1_,
                        p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (CUB("e", "r"), CUB("E", "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (SHk, CUB("E", "r"), CUB("E", SHk)))],
                             "( ( E e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (SHk, D2, D2, CUB("e", "r"), CUB("E", SHk)))], CUB("E", SHk))
    k3_ = c.st("mpd", [kpE, k2_], CUB("E", SHk)[len("( %s -> " % KPS("E", NE)):-2])
    CUE = "( ( KCu ` E ) ` <. %s , <. %s , <. %s , <. %s , U >. >. >. >. )" % (NE, ONE, SGp, SHk)
    k4_ = rsp_at(p, c, "q", RBq, XTU, lambda q: "( (/) e. ( %s ` %s ) -> ( %s KTu %s ) e. %s )" % (ONE, q, q, NE, CUE), k3_, x2)
    rtc = c.st("mpd", [o0, k4_], "%s e. %s" % (RT, CUE))
    vtc = c.st("eqeltrrd", [tq, rtc], "%s e. %s" % (VT, CUE))
    IOQ = "( iota_ q e. %s %s = ( q KTu %s ) )" % (XTU, VT, NE)
    XIO = "( %s e. %s /\\ %s = ( %s KTu %s ) )" % (IOQ, XTU, VT, IOQ, NE)
    xio = c.st("syl3anc", [gsu, ekn, vtc, p.st("kxtio", [], "( ( %s /\\ %s /\\ %s e. %s ) -> %s )" % (GSU, EKN, VT, CUE, XIO))], XIO)
    cbi = c.st("a1i", [p.st("cbvriotavw", [p.st("!cong", [], "( q = m -> ( %s = ( q KTu %s ) <-> %s = ( m KTu %s ) ) )" % (VT, NE, VT, NE))], "%s = %s" % (IOQ, IOq))], "%s = %s" % (IOQ, IOq))
    xio2, XIO2 = rw(p, c, xio, XIO, cbi, IOQ, IOq)
    ioX = c.st("simpld", [xio2], "%s e. %s" % (IOq, XTU))
    ioT = c.st("simprd", [xio2], "%s = ( %s KTu %s )" % (VT, IOq, NE))
    it = c.st("eqtrd", [tq, ioT], "%s = ( %s KTu %s )" % (RT, IOq, NE))
    ioD = c.st("simpld", [c.st("syl", [c.st("jca", [c.st("jca", [gsu, ekn], "( %s /\\ %s )" % (GSU, EKN)), ioX], "( ( %s /\\ %s ) /\\ %s e. %s )" % (GSU, EKN, IOq, XTU)),
                                       p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ %s e. %s ) -> ( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) ) )" % (GSU, EKN, IOq, XTU, IOq, D2, IOq, NE, SHk))],
                         "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (IOq, D2, IOq, NE, SHk))], "%s e. %s" % (IOq, D2))
    RIN = "( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om )" % (RBq, IOq, NE)
    rin = c.st("jca", [c.st("jca", [c.st("elexd", [rbD], "%s e. _V" % RBq), c.st("elexd", [ioD], "%s e. _V" % IOq)], "( %s e. _V /\\ %s e. _V )" % (RBq, IOq)), nO], RIN)
    eqk = c.st("sylc", [rin, it, p.st("ktuinj", [], "( %s -> ( %s = ( %s KTu %s ) -> A. k e. %s ( %s ` k ) = ( %s ` k ) ) )" % (RIN, RT, IOq, NE, NE, RBq, IOq))],
               "A. k e. %s ( %s ` k ) = ( %s ` k )" % (NE, RBq, IOq))
    eqa = c.st("sylib", [eqk, p.st("cbvralvw", [p.st("!cong", [], "( k = a -> ( ( %s ` k ) = ( %s ` k ) <-> ( %s ` a ) = ( %s ` a ) ) )" % (RBq, IOq, RBq, IOq))],
                                   "( A. k e. %s ( %s ` k ) = ( %s ` k ) <-> A. a e. %s ( %s ` a ) = ( %s ` a ) )" % (NE, RBq, IOq, NE, RBq, IOq))], "A. a e. %s ( %s ` a ) = ( %s ` a )" % (NE, RBq, IOq))
    XH = "( ( %s /\\ ( E e. KEx /\\ E e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s ) ) /\\ ( %s e. %s /\\ %s e. %s /\\ A. a e. %s ( %s ` a ) = ( %s ` a ) ) )" % (
        GSU, NE, KPS("E", NE), KPS("E", NE), RBq, XTU, IOq, XTU, NE, RBq, IOq)
    xh = c.st("jca", [c.st("3jca", [gsu, c.st("3jca", [sE, sE, nO], "( E e. KEx /\\ E e. KEx /\\ %s e. _om )" % NE), c.st("jca", [kpE, kpE], "( %s /\\ %s )" % (KPS("E", NE), KPS("E", NE)))],
                                   "( %s /\\ ( E e. KEx /\\ E e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s ) )" % (GSU, NE, KPS("E", NE), KPS("E", NE))),
                      c.st("3jca", [x2, ioX, eqa], "( %s e. %s /\\ %s e. %s /\\ A. a e. %s ( %s ` a ) = ( %s ` a ) )" % (RBq, XTU, IOq, XTU, NE, RBq, IOq))], XH)
    req = c.st("syl", [xh, p.st("kxteq", [], "( %s -> %s = %s )" % (XH, RBq, IOq))], "%s = %s" % (RBq, IOq))
    c.st("3jca", [x2, c.st("eqcomd", [req], "%s = %s" % (IOq, RBq)), ent], KIHRB_C)
    p.done()


if __name__ == "__main__":
    gen_kihrb()
    open("k30n.msrc", "w").write("\n".join(kh.L) + "\n")
