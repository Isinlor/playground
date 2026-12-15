#!/usr/bin/env python3
"""Step 4d (k87, fourth part): kn4u, needed facts of the nested step that
follow directly from Step 4c's model: the old model is an assignment, it
agrees with the auxiliary model ` U ` on the old names, the formers'
entries ( for the original formers ) and the recursors' entries of the
auxiliary block hold at ` U ` ( ` U KMod EXTM ` at the entries of ` EXTM ` ),
and ` R0 ` is the parameters' valuation of every constructor (no
parameters, ` kxt0r ` ).  Writes k87d.msrc."""
import kh
from kh import P, IV, VS, rsp_chain
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, up, rw
from kalpha import alpha
from k13c import ral_intro, rsp_at
from k15b import R0
from k16c import KIl
from k44m import grp
from k41h import NF, Mm, Ie, Ae, Os
from k6b import MK1, MODT
import k48a
from k48a import XIF, XIC, XIR, XI1M, XI2M, EXTM, KRTe
from k87b import Gs, PP0, CK
from kn4c import DE
del kh.L[:]

AG = "A. o e. %s ( T ` o ) = ( U ` o )" % DE
RTK = "A. t1 e. %s ( D KMrt t1 ) e. KEx" % NF
INM = "A. e e. %s %s e. _om" % (NF, Ie("e"))
RNM = "A. e e. %s ( R ` e ) e. _om" % NF
FF = "A. e e. %s ( %s e. KEx /\\ ( 2nd ` ( 2nd ` ( ( 1st ` D ) ` e ) ) ) e. _om /\\ A. k e. ( ( 1st ` ( 1st ` ( 2nd ` D ) ) ) +o ( 2nd ` ( 2nd ` ( ( 1st ` D ) ` e ) ) ) ) ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o )" % (NF, Ae("e"), Ae("e"))
G0 = Gs("LJ", 0)
KN4U_H = (("T KMod E", AG, "U KMod %s" % EXTM), (("L e. _om", "M e. _om", "N C_ %s" % NF), (RTK, INM, RNM), (FF, G0, PP0)))
T26 = "T e. %s" % D3
T32 = "A. s0 e. %s A. t1 e. %s ( ( U ` ( R ` t1 ) ) ` s0 ) e. %s" % (D1, NF, KIl(KRTe("t1"), R0, "s0", "U"))
T33 = "A. e e. N A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s" % (D1, D2, Ie("e"), KIl(Ae("e"), "f", "s", "U"))
SGNb = lambda n, z: "( %s e. _om |-> ( ( KEv ` ( if ( ( 2nd ` ( 1st ` ( 2nd ` D ) ) ) = (/) , ( i' e. _om |-> <. 4o , i' >. ) , ( i' e. _om |-> <. 4o , suc i' >. ) ) ` %s ) ) ` %s ) )" % (n, n, z)
XTR = lambda j, sig: "( ( KXt ` %s ) ` <. ( 1st ` ( 1st ` ( 2nd ` D ) ) ) , <. %s , <. %s , U >. >. >. )" % (CK(j), sig, R0)
T12 = "A. s0 e. %s A. j1 e. %s %s e. %s" % (D1, Mm, R0, XTR("j1", SGNb("n1", "s0")))
T18 = "A. s0 e. %s A. j1 e. %s %s e. %s" % (D1, Mm, R0, XTR("j1", "s0"))
KN4U_C = tstr(grp([T26, AG, T32, T33, T12, T18]))
ENTI = lambda e: "<. %s , <. L , %s >. >." % (Ie(e), Ae(e))
ENTR = lambda e: "<. ( R ` %s ) , <. M , %s >. >." % (e, KRTe(e))
assert XIF == "ran ( e e. %s |-> %s )" % (NF, ENTI("e")) and XIR == "ran ( e e. %s |-> %s )" % (NF, ENTR("e"))
assert XI1M == "( ( %s u. %s ) u. %s )" % (XIF, XIC, XIR)


def gen_kn4u():
    p = P("kn4u", "v1: the facts of the nested step that follow directly from Step 4c's model of the auxiliary block: its formers' and recursors' entries, the agreement with the old model, the parameters' valuation.")
    c = Ctx(p, KN4U_H)
    g = c.get
    used = set(c.H.split()) | set(KN4U_C.split())
    FV = [v for v in ("k1", "v1", "p1", "q1", "y1", "z1", "x1") if v not in used]
    t26 = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], T26)
    # EXTM with its bound j renamed ( kmodbr has $d E j )
    XICk, XI2Mk = tsub(XIC, {"j": "k"}), tsub(XI2M, {"j": "k"})
    XI1Mk = "( ( %s u. %s ) u. %s )" % (XIF, XICk, XIR)
    A1 = "( ( 1st ` E ) u. %s )" % XI1Mk
    B1 = "( ( 2nd ` E ) u. %s )" % XI2Mk
    EXTk = "<. %s , %s >." % (A1, B1)
    al, AL = alpha(p, EXTM, {"j": "k"})
    assert AL == EXTk, AL[:200]
    uk, UK = rw(p, c, g("U KMod %s" % EXTM), "U KMod %s" % EXTM, c.st("a1i", [al], "%s = %s" % (EXTM, EXTk)), EXTM, EXTk)
    modt = c.st("syl", [uk, p.st("kmodbr", [], "( U KMod %s -> %s )" % (EXTk, MODT("U", EXTk)))], MODT("U", EXTk))
    uD = c.st("simp1d", [modt], "U e. %s" % D3)
    mk1 = c.st("simp2d", [modt], MK1("U", EXTk))
    nV = p.st("dmex", [p.st("fvex", [], "( 1st ` D ) e. _V")], "%s e. _V" % NF)
    mV = p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` D ) ) e. _V")], "%s e. _V" % Mm)
    rn = lambda X, dV: p.st("rnex", [p.st("mptex", [dV], "%s e. _V" % X[4:])], "%s e. _V" % X)
    U2 = "( %s u. %s )" % (XIF, XICk)
    x1V = p.st("unex", [p.st("unex", [rn(XIF, nV), rn(XICk, mV)], "%s e. _V" % U2), rn(XIR, nV)], "%s e. _V" % XI1Mk)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = p.st("unex", [p.st("fvex", [], "( 2nd ` E ) e. _V"), rn(XI2Mk, mV)], "%s e. _V" % B1)
    o1 = p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EXTk, A1))

    BI = lambda P_, Q_, R_: "( <. %s , <. %s , %s >. >. e. ( 1st ` %s ) -> A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s )" % (P_, Q_, R_, EXTk, D1, D2, P_, IV(R_, VS("s", "f", "U")))
    assert MK1("U", EXTk) == "A. n e. _om A. j e. _om A. y e. KEx %s" % BI("n", "j", "y")

    def entry(cc, ch, ent, n0, nlab, j0, jlab, y0, ylab, inXI):
        """( cc.H -> A. s e. D1 A. f e. D2 ( ( U ` n0 ) ` s ) e. KI ( y0 ) ) from ent = <. n0 , <. j0 , y0 >. >. e. XI1Mk"""
        assert ent == "<. %s , <. %s , %s >. >." % (n0, j0, y0)
        inA = cc.st("syl", [inXI, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, XI1Mk, ent, A1))], "%s e. %s" % (ent, A1))
        in1 = cc.st("eleqtrrd", [inA, cc.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXTk, A1))], "%s e. ( 1st ` %s )" % (ent, EXTk))
        q1 = p.st("!cong", [], "( n = %s -> ( %s <-> %s ) )" % (n0, BI("n", "j", "y"), BI(n0, "j", "y")))
        q2 = p.st("!cong", [], "( j = %s -> ( %s <-> %s ) )" % (j0, BI(n0, "j", "y"), BI(n0, j0, "y")))
        q3 = p.st("!cong", [], "( y = %s -> ( %s <-> %s ) )" % (y0, BI(n0, j0, "y"), BI(n0, j0, y0)))
        H3 = "( %s e. _om /\\ %s e. _om /\\ %s e. KEx )" % (n0, j0, y0)
        r = p.st("rspc3v", [q1, q2, q3], "( %s -> ( %s -> %s ) )" % (H3, MK1("U", EXTk), BI(n0, j0, y0)))
        bi = cc.st("sylc", [cc.st("3jca", [nlab, jlab, ylab], H3), up(p, mk1, MK1("U", EXTk), ch), r], BI(n0, j0, y0))
        return cc.st("mpd", [in1, bi], "A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s" % (D1, D2, n0, IV(y0, VS("s", "f", "U"))))

    def in_rn(cc, ent, XR, dom, EJ, v, vD):
        """( cc.H -> ent e. XR ) for XR = ran ( e e. dom |-> EJ ( e ) ) and ent = EJ ( v )"""
        MP = XR[4:]
        el = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ent), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> ( %s e. %s <-> E. e e. %s %s = %s ) )" % (ent, ent, XR, dom, ent, EJ("e")))],
                  "( %s e. %s <-> E. e e. %s %s = %s )" % (ent, XR, dom, ent, EJ("e")))
        rc = p.st("rspcev", [p.st("!cong", [], "( e = %s -> ( %s = %s <-> %s = %s ) )" % (v, ent, EJ("e"), ent, EJ(v)))], "( ( %s e. %s /\\ %s = %s ) -> E. e e. %s %s = %s )" % (v, dom, ent, EJ(v), dom, ent, EJ("e")))
        ex = cc.st("syl2anc", [vD, cc.st("a1i", [p.st("eqid", [], "%s = %s" % (ent, ent))], "%s = %s" % (ent, ent)), rc], "E. e e. %s %s = %s" % (dom, ent, EJ("e")))
        return cc.st("sylibr", [ex, el], "%s e. %s" % (ent, XR))
    ZV, TV = FV[:2]
    # T32
    B32 = lambda z, t: "( ( U ` ( R ` %s ) ) ` %s ) e. %s" % (t, z, KIl(KRTe(t), R0, z, "U"))

    def p32(c2):
        def pt(c3):
            ch = [c.H, c2.H, c3.H]
            tN = c3.get("%s e. %s" % (TV, NF))
            zD = c3.get("%s e. %s" % (ZV, D1))
            ent = ENTR(TV)
            iR = in_rn(c3, ent, XIR, NF, ENTR, TV, tN)
            iX = c3.st("syl", [iR, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, XIR, ent, XI1Mk))], "%s e. %s" % (ent, XI1Mk))
            nl = rsp_at(p, c3, "e", TV, NF, lambda e: "( R ` %s ) e. _om" % e, c3.get(RNM), tN)
            yl = rsp_at(p, c3, "t1", TV, NF, lambda t: "%s e. KEx" % KRTe(t), c3.get(RTK), tN)
            al = entry(c3, ch, ent, "( R ` %s )" % TV, nl, "M", c3.get("M e. _om"), KRTe(TV), yl, iX)
            r0 = c3.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
            a2 = rsp_at(p, c3, "s", ZV, D1, lambda s_: "A. f e. %s ( ( U ` ( R ` %s ) ) ` %s ) e. %s" % (D2, TV, s_, IV(KRTe(TV), VS(s_, "f", "U"))), al, zD)
            return rsp_at(p, c3, "f", R0, D2, lambda f_: "( ( U ` ( R ` %s ) ) ` %s ) e. %s" % (TV, ZV, IV(KRTe(TV), VS(ZV, f_, "U"))), a2, r0)
        return ral_intro(p, c2, "t1", TV, NF, lambda t: B32(ZV, t), pt)
    t32 = ral_intro(p, c, "s0", ZV, D1, lambda z: "A. t1 e. %s %s" % (NF, B32(z, "t1")), p32)
    # T33
    B33 = lambda e: "A. s e. %s A. f e. %s ( ( U ` %s ) ` s ) e. %s" % (D1, D2, Ie(e), KIl(Ae(e), "f", "s", "U"))

    def p33(c2):
        ch = [c.H, c2.H]
        eN = c2.get("%s e. N" % TV)
        eF = c2.st("sseldd", [c2.get("N C_ %s" % NF), eN], "%s e. %s" % (TV, NF))
        ent = ENTI(TV)
        iF = in_rn(c2, ent, XIF, NF, ENTI, TV, eF)
        iU = c2.st("syl", [iF, p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (ent, XIF, ent, U2))], "%s e. %s" % (ent, U2))
        iX = c2.st("syl", [iU, p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (ent, U2, ent, XI1Mk))], "%s e. %s" % (ent, XI1Mk))
        nl = rsp_at(p, c2, "e", TV, NF, lambda e: "%s e. _om" % Ie(e), c2.get(INM), eF)
        ff = rsp_at(p, c2, "e", TV, NF, lambda e: tinst(FF[len("A. e e. %s " % NF):], {"e": e}), c2.get(FF), eF)
        yl = c2.st("simp1d", [ff], "%s e. KEx" % Ae(TV))
        al = entry(c2, ch, ent, Ie(TV), nl, "L", c2.get("L e. _om"), Ae(TV), yl, iX)
        assert IV(Ae(TV), VS("s", "f", "U")) == KIl(Ae(TV), "f", "s", "U")
        return al
    t33 = ral_intro(p, c, "e", TV, "N", B33, p33)
    # T12 , T18

    def r0x(cc, j, sig, sigD, chain):
        """( cc.H -> R0 e. XTR ( j , sig ) )"""
        jM = cc.get("%s e. %s" % (j, Mm))
        ck = rsp_at(p, cc, "j", j, Mm, lambda v: "%s e. KEx" % CK(v), cc.get(G0), jM)
        XT0 = "( ( KXt ` %s ) ` <. (/) , <. %s , <. %s , U >. >. >. )" % (CK(j), sig, R0)
        r0 = cc.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
        uDc = up(p, uD, "U e. %s" % D3, chain)
        HX = "( ( %s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx )" % (sig, D1, R0, D2, D3, CK(j))
        h = cc.st("jca", [cc.st("3jca", [sigD, r0, uDc], "( %s e. %s /\\ %s e. %s /\\ U e. %s )" % (sig, D1, R0, D2, D3)), ck], HX)
        xe = cc.st("syl", [h, p.st("kxt0r", [], "( %s -> %s = { %s } )" % (HX, XT0, R0))], "%s = { %s }" % (XT0, R0))
        sn = cc.st("a1i", [p.st("snid", [p.st("elexi", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. _V" % R0)], "%s e. { %s }" % (R0, R0))], "%s e. { %s }" % (R0, R0))
        x0 = cc.st("eleqtrrd", [sn, xe], "%s e. %s" % (R0, XT0))
        DOM = XTR(j, sig)
        cg = p.st("!cong", [], "( ( 1st ` ( 1st ` ( 2nd ` D ) ) ) = (/) -> ( %s e. %s <-> %s e. %s ) )" % (R0, DOM, R0, XT0))
        return cc.st("mpbird", [x0, cc.st("syl", [cc.get(PP0), cg], "( %s e. %s <-> %s e. %s )" % (R0, DOM, R0, XT0))], "%s e. %s" % (R0, DOM))

    def p1218(sgf, sgl):
        """the target A. s0 e. D1 A. j1 e. Mm R0 e. XTR ( j1 , sgf ( s0 ) ) ; sgl ( cc , z ) gives sgf ( z ) e. D1"""
        def ps(c2):
            def pj(c3):
                return r0x(c3, TV, sgf(ZV), sgl(c3, ZV), [c.H, c2.H, c3.H])
            return ral_intro(p, c2, "j1", TV, Mm, lambda j: "%s e. %s" % (R0, XTR(j, sgf(ZV))), pj)
        return ral_intro(p, c, "s0", ZV, D1, lambda z: "A. j1 e. %s %s e. %s" % (Mm, R0, XTR("j1", sgf(z))), ps)

    def sgn_l(cc, z):
        zD = cc.get("%s e. %s" % (z, D1))
        USp = "if ( ( 2nd ` ( 1st ` ( 2nd ` D ) ) ) = (/) , ( i' e. _om |-> <. 4o , i' >. ) , ( i' e. _om |-> <. 4o , suc i' >. ) )"
        KLO = "( ( KLv ` _om ) ^m _om )"
        us = cc.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
        SGj = SGNb("j", z)
        sgj = cc.st("syl2anc", [zD, us, p.st("kusucl", [], "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (z, D1, USp, KLO, SGj, D1))], "%s e. %s" % (SGj, D1))
        SGB = lambda n: "( ( KEv ` ( %s ` %s ) ) ` %s )" % (USp, n, z)
        assert SGNb("n1", z) == "( n1 e. _om |-> %s )" % SGB("n1")
        ej = p.st("cbvmptv", [p.st("!cong", [], "( j = n1 -> %s = %s )" % (SGB("j"), SGB("n1")))], "%s = %s" % (SGj, SGNb("n1", z)))
        return cc.st("eqeltrrd", [cc.st("a1i", [ej], "%s = %s" % (SGj, SGNb("n1", z))), sgj], "%s e. %s" % (SGNb("n1", z), D1))
    t12 = p1218(lambda z: SGNb("n1", z), sgn_l)
    t18 = p1218(lambda z: z, lambda cc, z: cc.get("%s e. %s" % (z, D1)))
    kasm.build(p, c, grp([T26, AG, T32, T33, T12, T18]), {T26: t26, AG: g(AG), T32: t32, T33: t33, T12: t12, T18: t18})
    p.done()


if __name__ == "__main__":
    gen_kn4u()
    open("k87d.msrc", "w").write("\n".join(kh.L) + "\n")
