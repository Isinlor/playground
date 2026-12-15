#!/usr/bin/env python3
"""Step 4b (k35, discharging the semantic hypotheses of the environment
step): large elimination from a Prop with recursive fields ( HLEb : at
most one coherent tree has each root index valuation).  ` khle1g ` is 4a's
` khle1 ` with the index condition stated between the two valuations and
the parameters reached directly.  Writes k35f.msrc."""
import inspect
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import up, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
import k21b
import k21a as K21A
from k19a import NM, PM
import k35c as K35C
from k16b import GC, GCo
import k16b as K16B
import k20c as K20
import k33b as K33B
import k24a
from k30o import grp
from k30y import pick
from k30o import xtshr_b
import k16d as K16D
import k13b as K13B
del kh.L[:]

RPZX = "%s e. %s" % (k21b.RPz, k21b.XTs(k21b.As, k21b.Pp, k21b.R0))
IDXQV = "A. i e. %s ( ( KI ` ( %s KAg i ) ) ` <. S , <. Q , T >. >. ) = ( ( KI ` ( %s KAg i ) ) ` <. S , <. V , T >. >. )" % (k21b.Qq, k21b.BJ0, k21b.BJ0)
_H = k21b.KH1_H
KH1G_H = (_H[0], _H[1], ((("z e. %s" % D2, RPZX), (_H[2][0][1], _H[2][0][2])), IDXQV, _H[2][2]))


def _src_khle1g():
    s = inspect.getsource(k21b.gen_khle1)
    lines = s.split("\n")
    out = []
    skip = False
    for ln in lines:
        if ln.startswith('    zX = g("z e. %s" % XTs(As, NN, R0))'):
            out.append('    zD = g("z e. %s" % D2)')
            continue
        if ln.startswith('    zD = c.st("simpld", [xtshr_g(p, c, As, sA, NN,'):
            continue
        if ln.startswith('    def at_idx(Vv, vDl):'):
            skip = True
            out.extend([
                '    def kib(Vv, vDl):',
                '        return ce.st("syl3anc", [up(p, sS, "S e. %s" % D1, che), up(p, vDl, "%s e. %s" % (Vv, D2), che), up(p, tD, "T e. %s" % D3, che),',
                '                                p.st("kibt", [p.st("vex", [], "x e. _V")], "( ( S e. %s /\\\\ %s e. %s /\\\\ T e. %s ) -> ( ( KI ` <. (/) , x >. ) ` <. S , <. %s , T >. >. ) = ( %s ` x ) )" % (D1, Vv, D2, D3, Vv, Vv))],',
                '                     "( ( KI ` <. (/) , x >. ) ` <. S , <. %s , T >. >. ) = ( %s ` x )" % (Vv, Vv))',
                '    IXG = lambda i: "( ( KI ` ( %s KAg %s ) ) ` <. S , <. Q , T >. >. ) = ( ( KI ` ( %s KAg %s ) ) ` <. S , <. V , T >. >. )" % (BJ0, i, BJ0, i)',
                '    ixg = rsp_at(p, ce, "i", "t\'", Qq, IXG, up(p, g(IDXQV), IDXQV, che), ce.get("t\' e. %s" % Qq))',
                '    ixg2, _ = rw(p, ce, ixg, IXG("t\'"), ce.get(ET("t\'")), "( %s KAg t\' )" % BJ0, "<. (/) , x >.")',
                '    gd = ce.st("eqtr3d", [kib("Q", qD), ce.st("eqtrd", [ixg2, kib("V", wD)], "( ( KI ` <. (/) , x >. ) ` <. S , <. Q , T >. >. ) = ( V ` x )")], KH1)',
            ])
            continue
        if skip:
            if ln.startswith('    gd = ce.st("eqtr4d", [at_idx("Q", qD), at_idx("V", wD)], KH1)'):
                skip = False
            continue
        if ln.startswith('    HP = tinst(K21A_KPARXT_H'):
            continue
        if ln.startswith('    rA = apply(p, cp, "kparxt", HP,'):
            out.append('    rA = Lp(g(RPZX), RPZX)')
            continue
        out.append(ln)
    s = "\n".join(out)
    s = s.replace("def gen_khle1():", "def gen_khle1g():", 1)
    a = 'p = P("khle1", "Two valuations through the fields of the single constructor of a large-eliminating Prop, both meeting the index condition, agree at a field that is a proof or that is an index.")'
    assert s.count(a) == 1
    s = s.replace(a, 'p = P("khle1g", "Two valuations through the fields of the single constructor of a large-eliminating Prop, from parameters reached through the binders, with the same index values, agree at a field that is a proof or that is an index.")')
    assert s.count("c = Ctx(p, KH1_H)") == 1
    s = s.replace("c = Ctx(p, KH1_H)", "c = Ctx(p, KH1G_H)")
    assert "at_idx" not in s and "zX" not in s and "IDX(" not in s, [x for x in ("at_idx", "zX", "IDX(") if x in s]
    return s


_g = dict(vars(k21b))
_g.update(KH1G_H=KH1G_H, IDXQV=IDXQV, RPZX=RPZX)
exec(_src_khle1g(), _g)
gen_khle1g = _g["gen_khle1g"]


# ------------------------------------------------------------------ khlel
UTt = "( KUt ` <. D , T >. )"
As, Pp, Qq, NN, Mm, Cs, Fs, BD, DM = k21b.As, k21b.Pp, k21b.Qq, k21b.NN, k21b.Mm, k21b.Cs, k21b.Fs, k21b.BD, k21b.DM
Cs0, Fs0, E0, BJ0, RPz, R0, NPk = k21b.Cs0, k21b.Fs0, k21b.E0, k21b.BJ0, k21b.RPz, k21b.R0, k21b.NPk
XTu = lambda e, n, r: K35C.XTs(e, n, "S", r, UTt)
ONE = k24a.ONE
KLB = "( KLb ` <. D , <. S , <. T , %s >. >. >. )" % RPz
BLo = lambda o: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , %s >. >. >. >. )" % (BD(Cs(o), Pp), Fs(o), ONE, RPz, UTt)
KRX = lambda X: "( KRx ` <. D , <. S , <. T , <. %s , %s >. >. >. >. )" % (RPz, X)
KVQ = lambda X: "( KVq ` <. D , <. S , <. T , <. %s , %s >. >. >. >. )" % (RPz, X)
L8 = K33B.L0X[8]
RPZXU = tsub(RPZX, {"T": UTt})
CRALL = "( %s C_ 1o /\\ A. m e. %s %s )" % (Mm, Fs0, k21b.CRm("m"))
KHLEL_L = ["S e. %s" % D1, "T e. %s" % D3, "D e. _V", "%s e. KEx" % As, "%s e. _om" % Pp, "%s e. _om" % Qq, KPS(As, NN), L8, GC, K20.UNIFd,
           "z e. %s" % D2, "%s KMod F" % UTt, RPZXU, CRALL, "A e. %s" % KLB, "B e. %s" % KLB, "%s = %s" % (KRX("A"), KRX("B"))]
KHLEL_H = grp(KHLEL_L)
KHLEL = "A = B"


def gen_khlel():
    p = P("khlel", "Two labels of trees of a large-eliminating Prop with the same root index values are equal.")
    c = Ctx(p, KHLEL_H)
    g = c.get
    sS, sT, sD = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V")
    zD = g("z e. %s" % D2)
    rD = c.st("syl2anc", [zD, g("%s e. _om" % Qq), p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, Qq, RPz, D2))], "%s e. %s" % (RPz, D2))
    mm1 = c.st("simpld", [g(CRALL)], "%s C_ 1o" % Mm)
    cra = c.st("simprd", [g(CRALL)], "A. m e. %s %s" % (Fs0, k21b.CRm("m")))
    ut = c.st("syl", [g("%s KMod F" % UTt), p.st("kmodd3", [], "( %s KMod F -> %s e. %s )" % (UTt, UTt, D3))], "%s e. %s" % (UTt, D3))
    vv = lambda lab, x: c.st("elexd", [lab], "%s e. _V" % x)
    DS = c.st("jca", [sD, vv(sS, "S")], "( D e. _V /\\ S e. _V )")
    TZ = c.st("jca", [vv(sT, "T"), vv(rD, RPz)], "( T e. _V /\\ %s e. _V )" % RPz)
    LAM = "LamL o e. %s %s" % (Mm, BLo("o"))
    IU = "U_ o e. %s ( { o } X. %s )" % (Mm, BLo("o"))
    kl = c.st("syl2anc", [DS, TZ, p.st("klbval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (RPz, KLB, LAM))], "%s = %s" % (KLB, LAM))
    kli = c.st("eqtrd", [kl, c.st("a1i", [p.st("df-laml", [], "%s = %s" % (LAM, IU))], "%s = %s" % (LAM, IU))], "%s = %s" % (KLB, IU))
    toks = set(c.H.split()) | set("abcdefghijklmnopqrstuvwxyz")
    OV, XV = pick(toks, 2)
    B0 = BLo("(/)")

    def decomp(X):
        """( H -> ( (/) e. Mm /\\ X e. ( { (/) } X. B0 ) ) )"""
        xi = c.st("eleqtrd", [g("%s e. %s" % (X, KLB)), kli], "%s e. %s" % (X, IU))
        XB = lambda o: "%s e. ( { %s } X. %s )" % (X, o, BLo(o))
        e1 = c.st("sylib", [xi, p.st("eliun", [], "( %s e. %s <-> E. o e. %s %s )" % (X, IU, Mm, XB("o")))], "E. o e. %s %s" % (Mm, XB("o")))
        e2 = c.st("sylib", [e1, p.st("cbvrexvw", [p.st("!cong", [], "( o = %s -> ( %s <-> %s ) )" % (OV, XB("o"), XB(OV)))], "( E. o e. %s %s <-> E. %s e. %s %s )" % (Mm, XB("o"), OV, Mm, XB(OV)))],
                    "E. %s e. %s %s" % (OV, Mm, XB(OV)))
        cd = Ctx(p, (c.t, "%s e. %s" % (OV, Mm)))
        cdx = Ctx(p, (cd.t, XB(OV)))
        dM = cdx.get("%s e. %s" % (OV, Mm))
        d1 = cdx.st("sseldd", [up(p, mm1, "%s C_ 1o" % Mm, [c.H, cd.H, cdx.H]), dM], "%s e. 1o" % OV)
        d0 = cdx.st("sylib", [d1, p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (OV, OV))], "%s = (/)" % OV)
        zM = cdx.st("eqeltrrd", [d0, dM], "(/) e. %s" % Mm)
        x0 = cdx.st("mpbid", [cdx.get(XB(OV)), cdx.st("syl", [d0, p.st("!cong", [], "( %s = (/) -> ( %s <-> %s ) )" % (OV, XB(OV), XB("(/)")))], "( %s <-> %s )" % (XB(OV), XB("(/)")))], XB("(/)"))
        R1 = "( (/) e. %s /\\ %s )" % (Mm, XB("(/)"))
        r = cdx.st("jca", [zM, x0], R1)
        rx = p.st("rexlimdva", [p.st("ex", [r], "( %s -> ( %s -> %s ) )" % (cd.H, XB(OV), R1))], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c.H, OV, Mm, XB(OV), R1))
        return c.st("mpd", [e2, rx], R1)
    dA, dB = decomp("A"), decomp("B")
    zM = c.st("simpld", [dA], "(/) e. %s" % Mm)
    gc0 = rsp_at(p, c, "j'", "(/)", Mm, GCo, g(GC), zM)
    G2 = "( %s e. _om /\\ %s /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (K16B.Ks("(/)"), KPS(Cs0, NPk(Fs0)), Qq, K16B.Bs("(/)"))
    g1 = c.st("simpld", [gc0], "( %s e. KEx /\\ %s e. _om )" % (Cs0, Fs0))
    cK, fF = c.st("simpld", [g1], "%s e. KEx" % Cs0), c.st("simprd", [g1], "%s e. _om" % Fs0)
    kpC = c.st("simp2d", [c.st("simprd", [gc0], G2)], KPS(Cs0, NPk(Fs0)))
    un0 = rsp_at(p, c, "j", "(/)", Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), g(K20.UNIFd), zM)
    pF = c.st("syl2anc", [g("%s e. _om" % Pp), fF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs0, Pp, NPk(Fs0)))], "%s C_ %s" % (Pp, NPk(Fs0)))
    kpCP = K16D.kps_le_n(p, c, Cs0, Pp, NPk(Fs0), None, None, pF, kpC)
    hb2 = "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) )" % (Cs0, KPS(Cs0, Pp), Pp, Fs0)
    BJp = "( ( KBd ` %s ) ` %s )" % (E0, Fs0)
    bc = c.st("syl", [c.st("jca", [c.st("jca", [cK, kpCP], "( %s e. KEx /\\ %s )" % (Cs0, KPS(Cs0, Pp))), c.st("jca", [g("%s e. _om" % Pp), fF], "( %s e. _om /\\ %s e. _om )" % (Pp, Fs0))], hb2),
                      p.st("kbdcmp", [], "( %s -> %s = %s )" % (hb2, BJp, BJ0))], "%s = %s" % (BJp, BJ0))
    KVH = (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), (("%s e. KEx" % As, "%s e. _om" % Pp, "%s e. _om" % Qq), KPS(As, NN)), (L8, "%s e. %s" % (RPz, D2), "X e. %s" % KLB))

    def side(X, dX):
        """the valuation of label X: ( QX e. XT(E0, Fs0, RPz) at UT , 2nd X = QX KTu Fs0 , KRx(X) = idx at QX , X = <. (/) , 2nd X >. )"""
        xs = c.st("simprd", [dX], "%s e. ( { (/) } X. %s )" % (X, B0))
        f1 = c.st("syl", [xs, p.st("xp1st", [], "( %s e. ( { (/) } X. %s ) -> ( 1st ` %s ) e. { (/) } )" % (X, B0, X))], "( 1st ` %s ) e. { (/) }" % X)
        f0 = c.st("syl", [f1, p.st("elsni", [], "( ( 1st ` %s ) e. { (/) } -> ( 1st ` %s ) = (/) )" % (X, X))], "( 1st ` %s ) = (/)" % X)
        op = c.st("syl", [xs, p.st("1st2nd2", [], "( %s e. ( { (/) } X. %s ) -> %s = <. ( 1st ` %s ) , ( 2nd ` %s ) >. )" % (X, B0, X, X, X))], "%s = <. ( 1st ` %s ) , ( 2nd ` %s ) >." % (X, X, X))
        op0, _ = K13B.rw(p, c, op, "%s = <. ( 1st ` %s ) , ( 2nd ` %s ) >." % (X, X, X), f0, "( 1st ` %s )" % X, "(/)")
        X1 = "( 1st ` %s )" % X
        kv = kasm.apply(p, c, "kvqxt", tinst(KVH, {"X": X, "Z": RPz}),
                        "( %s e. %s /\\ ( 2nd ` %s ) = ( %s KTu %s ) )" % (KVQ(X), XTu(BD(Cs(X1), Pp), Fs(X1), RPz), X, KVQ(X), Fs(X1)),
                        {"%s e. %s" % (RPz, D2): rD})
        kv0, _ = K13B.rw(p, c, kv, "( %s e. %s /\\ ( 2nd ` %s ) = ( %s KTu %s ) )" % (KVQ(X), XTu(BD(Cs(X1), Pp), Fs(X1), RPz), X, KVQ(X), Fs(X1)), f0, X1, "(/)")
        qX = c.st("simpld", [kv0], "%s e. %s" % (KVQ(X), XTu(E0, Fs0, RPz)))
        tu = c.st("simprd", [kv0], "( 2nd ` %s ) = ( %s KTu %s )" % (X, KVQ(X), Fs0))
        IDXF = lambda bj: "( i e. %s |-> ( ( KI ` ( %s KAg i ) ) ` <. S , <. %s , %s >. >. ) )" % (Qq, bj, KVQ(X), UTt)
        BJX = "( ( KBd ` ( ( KBd ` %s ) ` %s ) ) ` %s )" % (Cs(X1), Pp, Fs(X1))
        RXV = "( i e. %s |-> ( ( KI ` ( %s KAg i ) ) ` <. S , <. %s , %s >. >. ) )" % (Qq, BJX, KVQ(X), UTt)
        xv = c.st("elexd", [g("%s e. %s" % (X, KLB))], "%s e. _V" % X)
        kr = c.st("syl2anc", [DS, c.st("3jca", [vv(sT, "T"), vv(rD, RPz), xv], "( T e. _V /\\ %s e. _V /\\ %s e. _V )" % (RPz, X)),
                              p.st("krxval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V /\\ %s e. _V ) ) -> %s = %s )" % (RPz, X, KRX(X), RXV))], "%s = %s" % (KRX(X), RXV))
        kr0, st0 = K13B.rw(p, c, kr, "%s = %s" % (KRX(X), RXV), f0, X1, "(/)")
        assert st0 == "%s = %s" % (KRX(X), IDXF(BJp)), st0[:200]
        kr1, st1 = K13B.rw(p, c, kr0, st0, bc, BJp, BJ0)
        assert st1 == "%s = %s" % (KRX(X), IDXF(BJ0))
        return qX, tu, kr1, op0, IDXF(BJ0)
    qA, tuA, krA, opA, IDA = side("A", dA)
    qB, tuB, krB, opB, IDB = side("B", dB)
    me = c.st("eqtr3d", [krA, c.st("eqtrd", [g("%s = %s" % (KRX("A"), KRX("B"))), krB], "%s = %s" % (KRX("A"), IDB))], "%s = %s" % (IDA, IDB))
    VQi = lambda X, i: "( ( KI ` ( %s KAg %s ) ) ` <. S , <. %s , %s >. >. )" % (BJ0, i, KVQ(X), UTt)
    IDXAB = "A. i e. %s %s = %s" % (Qq, VQi("A", "i"), VQi("B", "i"))
    mb = p.st("mpteqb", [], "( A. i e. %s %s e. _V -> ( %s = %s <-> %s ) )" % (Qq, VQi("A", "i"), IDA, IDB, IDXAB))
    fv = p.st("rgenw", [p.st("fvex", [], "%s e. _V" % VQi("A", "i"))], "A. i e. %s %s e. _V" % (Qq, VQi("A", "i")))
    idq = c.st("mpbid", [me, c.st("a1i", [p.st("ax-mp", [fv, mb], "( %s = %s <-> %s )" % (IDA, IDB, IDXAB))], "( %s = %s <-> %s )" % (IDA, IDB, IDXAB))], IDXAB)
    assert IDXAB == tsub(IDXQV, {"T": UTt, "Q": KVQ("A"), "V": KVQ("B")})

    def px(c2):
        ch = [c.H, c2.H]
        L = lambda lab, x: up(p, lab, x, ch)
        xl = c2.get("%s e. %s" % (XV, Fs0))
        MXv = tsub(k21b.MX, {"x": XV})
        sb = c2.st("syl2anc", [L(fF, "%s e. _om" % Fs0), xl, p.st("ksbre", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (Fs0, XV, Fs0, MXv, Fs0, Fs0, MXv, XV))],
                     "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (MXv, Fs0, Fs0, MXv, XV))
        cr = rsp_at(p, c2, "m", MXv, Fs0, k21b.CRm, L(cra, "A. m e. %s %s" % (Fs0, k21b.CRm("m"))), c2.st("simpld", [sb], "%s e. %s" % (MXv, Fs0)))
        mp = {"T": UTt, "Q": KVQ("A"), "V": KVQ("B"), "x": XV}
        H = tinst(KH1G_H, mp)
        f = {"%s e. KEx" % Cs0: L(cK, "%s e. KEx" % Cs0), "%s e. _om" % Fs0: L(fF, "%s e. _om" % Fs0), KPS(Cs0, NPk(Fs0)): L(kpC, KPS(Cs0, NPk(Fs0))), k21b.UNIF0: L(un0, k21b.UNIF0),
             "%s e. %s" % (KVQ("A"), XTu(E0, Fs0, RPz)): L(qA, "%s e. %s" % (KVQ("A"), XTu(E0, Fs0, RPz))), "%s e. %s" % (KVQ("B"), XTu(E0, Fs0, RPz)): L(qB, "%s e. %s" % (KVQ("B"), XTu(E0, Fs0, RPz))),
             IDXAB: L(idq, IDXAB), tsub(k21b.CRm(k21b.MX), {"x": XV}): cr}
        return kasm.apply(p, c2, "khle1g", H, tsub(k21b.KH1, mp), f)
    ag = ral_intro(p, c, "k", XV, Fs0, lambda k: "( %s ` %s ) = ( %s ` %s )" % (KVQ("A"), k, KVQ("B"), k), px)
    TE = "( ( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om ) /\\ A. k e. %s ( %s ` k ) = ( %s ` k ) )" % (KVQ("A"), KVQ("B"), Fs0, Fs0, KVQ("A"), KVQ("B"))
    te = c.st("jca", [c.st("jca", [c.st("jca", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KVQ("A"))], "%s e. _V" % KVQ("A")), c.st("a1i", [p.st("fvex", [], "%s e. _V" % KVQ("B"))], "%s e. _V" % KVQ("B"))],
                                                "( %s e. _V /\\ %s e. _V )" % (KVQ("A"), KVQ("B"))), fF], "( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om )" % (KVQ("A"), KVQ("B"), Fs0)), ag], TE)
    tq = c.st("syl", [te, p.st("ktueq", [], "( %s -> ( %s KTu %s ) = ( %s KTu %s ) )" % (TE, KVQ("A"), Fs0, KVQ("B"), Fs0))], "( %s KTu %s ) = ( %s KTu %s )" % (KVQ("A"), Fs0, KVQ("B"), Fs0))
    s2 = c.st("eqtr4d", [c.st("eqtrd", [tuA, tq], "( 2nd ` A ) = ( %s KTu %s )" % (KVQ("B"), Fs0)), tuB], "( 2nd ` A ) = ( 2nd ` B )")
    c.st("eqtr4d", [c.st("eqtrd", [opA, c.st("opeq2d", [s2], "<. (/) , ( 2nd ` A ) >. = <. (/) , ( 2nd ` B ) >.")], "A = <. (/) , ( 2nd ` B ) >."), opB], KHLEL)
    p.done()


# ------------------------------------------------------------------ khleb
FL = "( 1st ` ( 2nd ` ( 2nd ` D ) ) )"
EVu = K21A.EVu
LEC = "( -. %s = (/) -> ( A. s e. %s %s =/= (/) \\/ %s ) )" % (FL, D1, EVu("s"), CRALL)
NMAF = K33B.L0X[17]
AGTU = "A. o e. Y ( T ` o ) = ( %s ` o )" % UTt
KHLEB_L = ["S e. %s" % D1, "T e. %s" % D3, "D e. _V", "%s e. KEx" % As, "%s e. _om" % Pp, "%s e. _om" % Qq, KPS(As, NN), L8, GC, K20.UNIFd,
           "%s KMod F" % UTt, LEC, "Y e. %s" % PM, NMAF, AGTU]
KHLEB_H = grp(KHLEB_L)
CTz = lambda z: "{ t e. ( KCo ` <. D , <. S , <. T , %s >. >. >. ) | ( KRx ` <. D , <. S , <. T , <. %s , U. ( t \" { (/) } ) >. >. >. >. ) = ( i e. %s |-> ( %s ` i ) ) }" % (
    tsub(RPz, {"z": z}), tsub(RPz, {"z": z}), Qq, z)
GOALB = "A. z e. %s A. a e. %s A. b e. %s a = b" % (k21b.XTs(As, NN, R0), CTz("z"), CTz("z"))
KHLEB = "( ( %s = (/) /\\ -. %s = (/) ) -> %s )" % (EVu("S"), FL, GOALB)


def gen_khleb():
    p = P("khleb", "When large elimination from a Prop with recursive fields meets Lean's condition, at most one coherent tree has each root index valuation.")
    c = Ctx(p, KHLEB_H)
    g = c.get
    ND = "( %s = (/) /\\ -. %s = (/) )" % (EVu("S"), FL)
    c1 = Ctx(p, (c.t, ND))
    ev0 = c1.st("simpld", [c1.get(ND)], "%s = (/)" % EVu("S"))
    dis = c1.st("mpd", [c1.st("simprd", [c1.get(ND)], "-. %s = (/)" % FL), c1.get(LEC)], "( A. s e. %s %s =/= (/) \\/ %s )" % (D1, EVu("s"), CRALL))
    ALLNZ = "A. s e. %s %s =/= (/)" % (D1, EVu("s"))
    ca = Ctx(p, (c1.t, ALLNZ))
    nz = rsp_at(p, ca, "s", "S", D1, lambda s_: "%s =/= (/)" % EVu(s_), ca.get(ALLNZ), ca.get("S e. %s" % D1))
    gA = ca.st("pm2.21dd", [up(p, ev0, "%s = (/)" % EVu("S"), [c1.H, ca.H]), ca.st("neneqd", [nz], "-. %s = (/)" % EVu("S"))], GOALB)
    case_a = p.st("ex", [gA], "( %s -> ( %s -> %s ) )" % (c1.H, ALLNZ, GOALB))
    cb = Ctx(p, (c1.t, CRALL))
    toks = set(cb.H.split()) | set(KHLEB.split()) | set(tstr(KHLEL_H).split()) | set("abcdefghijklmnopqrstuvwxyz")
    ZV, AV, GV, CV, UV, VV, YV, TV, AA, BB, DV = pick(toks, 11)
    gb = cb.get
    sS, sT, sD = gb("S e. %s" % D1), gb("T e. %s" % D3), gb("D e. _V")
    ut = cb.st("syl", [gb("%s KMod F" % UTt), p.st("kmodd3", [], "( %s KMod F -> %s e. %s )" % (UTt, UTt, D3))], "%s e. %s" % (UTt, D3))
    r0 = cb.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    nn = cb.st("syl2anc", [gb("%s e. _om" % Pp), gb("%s e. _om" % Qq), p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    pN = cb.st("syl2anc", [gb("%s e. _om" % Pp), gb("%s e. _om" % Qq), p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN))
    kpAP = K16D.kps_le_n(p, cb, As, Pp, NN, None, None, pN, gb(KPS(As, NN)))
    NMAP = "A. k e. %s %s" % (Pp, NM(DM(As, "k"), "Y"))
    nmP = cb.st("mpd", [gb(NMAF), cb.st("syl", [pN, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NN, NMAF, NMAP))], "( %s -> %s )" % (NMAF, NMAP))], NMAP)
    XAP = lambda t: K35C.XTs(As, Pp, "S", R0, t)
    HN = ((("S e. %s" % D1, "%s e. %s" % (R0, D2)), ("T e. %s" % D3, "%s e. %s" % (UTt, D3))), (("%s e. KEx" % As, "%s e. _om" % Pp, KPS(As, Pp)), ("Y e. %s" % PM, AGTU, NMAP)))
    xn = kasm.apply(p, cb, "kxtnm", HN, "%s = %s" % (XAP("T"), XAP(UTt)), {"%s e. %s" % (R0, D2): r0, "%s e. %s" % (UTt, D3): ut, KPS(As, Pp): kpAP, NMAP: nmP})
    XZ = k21b.XTs(As, NN, R0)

    def pz(cz):
        chz = [cb.H, cz.H]
        Lz = lambda lab, x: up(p, lab, x, chz)
        zX = cz.get("%s e. %s" % (ZV, XZ))
        Zp = tsub(RPz, {"z": ZV})
        zD = cz.st("simpld", [xtshr_b(p, cz, As, cz.get("%s e. KEx" % As), NN, Lz(nn, "%s e. _om" % NN), cz.get(KPS(As, NN)), R0, Lz(r0, "%s e. %s" % (R0, D2)), ZV, zX, "S", cz.get("S e. %s" % D1), "T", cz.get("T e. %s" % D3))],
                   "%s e. %s" % (ZV, D2))
        rD = cz.st("syl2anc", [zD, cz.get("%s e. _om" % Qq), p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (ZV, D2, Qq, Zp, D2))], "%s e. %s" % (Zp, D2))
        HP = tinst(k21b.K21A_KPARXT_H, {"E": As, "N": Pp, "K": Qq, "R": R0, "X": ZV})
        rA = kasm.apply(p, cz, "kparxt", HP, "%s e. %s" % (Zp, XAP("T")), {"%s e. %s" % (R0, D2): Lz(r0, "%s e. %s" % (R0, D2)), "%s e. %s" % (ZV, XZ): zX})
        rU = cz.st("eleqtrd", [rA, Lz(xn, "%s = %s" % (XAP("T"), XAP(UTt)))], "%s e. %s" % (Zp, XAP(UTt)))
        assert "%s e. %s" % (Zp, XAP(UTt)) == tsub(RPZXU, {"z": ZV})
        W3 = "<. D , <. S , <. T , %s >. >. >." % Zp
        CO, LB, BR = "( KCo ` %s )" % W3, "( KLb ` %s )" % W3, "( KBr ` %s )" % W3
        KRxL = lambda X: "( KRx ` <. D , <. S , <. T , <. %s , %s >. >. >. >. )" % (Zp, X)
        KCxL = lambda a_, b_: "( KCx ` <. D , <. S , <. T , <. %s , <. %s , %s >. >. >. >. >. )" % (Zp, a_, b_)
        RT = lambda t: "U. ( %s \" { (/) } )" % t
        HB = lambda t: "A. %s e. %s ( %s = %s -> %s = %s )" % (CV, CO, KRxL(RT(CV)), KRxL(RT(t)), CV, t)
        Hs = "{ %s | %s }" % (TV, HB(TV))
        BRa = lambda a_: "( %s \" { %s } )" % (BR, a_)
        LAMg = lambda a_, g_: "LamL y e. %s ( %s ` y )" % (BRa(a_), g_)
        TT = lambda a_, g_: "( %s LWm %s )" % (a_, LAMg(a_, g_))
        COH = lambda a_, g_: "A. b e. %s %s = %s" % (BRa(a_), KRxL(RT("( %s ` b )" % g_)), KCxL(a_, "b"))
        CL = "A. a e. %s A. g e. ( ( %s i^i %s ) ^m %s ) ( %s -> %s e. ( %s i^i %s ) )" % (LB, CO, Hs, BRa("a"), COH("a", "g"), TT("a", "g"), CO, Hs)
        SCT = "( S e. %s /\\ T e. %s /\\ D e. _V )" % (D1, D3)
        SCTt = ("S e. %s" % D1, "T e. %s" % D3, "D e. _V")
        sct = cz.st("3jca", [cz.get("S e. %s" % D1), cz.get("T e. %s" % D3), cz.get("D e. _V")], SCT)
        hsel = lambda cx, t: cx.st("a1i", [p.st("elabg", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (TV, t, HB(TV), HB(t)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (t, t, Hs, HB(t)))],
                                       "( %s e. _V -> ( %s e. %s <-> %s ) )" % (t, t, Hs, HB(t)))

        def pa(c3):
            ch3 = chz + [c3.H]

            def pg(c4):
                ch4 = ch3 + [c4.H]
                c5 = Ctx(p, (c4.t, COH(AV, GV)))
                ch5 = ch4 + [c5.H]
                L5 = lambda lab, x: up(p, lab, x, [cz.H, c3.H, c4.H, c5.H])
                al = up(p, c3.get("%s e. %s" % (AV, LB)), "%s e. %s" % (AV, LB), [c3.H, c4.H, c5.H])
                gl = up(p, c4.get("%s e. ( ( %s i^i %s ) ^m %s )" % (GV, CO, Hs, BRa(AV))), "%s e. ( ( %s i^i %s ) ^m %s )" % (GV, CO, Hs, BRa(AV)), [c4.H, c5.H])
                coV = c5.st("a1i", [p.st("fvex", [], "%s e. _V" % CO)], "%s e. _V" % CO)
                ms = c5.st("syl2anc", [coV, c5.st("a1i", [p.st("inss1", [], "( %s i^i %s ) C_ %s" % (CO, Hs, CO))], "( %s i^i %s ) C_ %s" % (CO, Hs, CO)),
                                        p.st("mapss", [], "( ( %s e. _V /\\ ( %s i^i %s ) C_ %s ) -> ( ( %s i^i %s ) ^m %s ) C_ ( %s ^m %s ) )" % (CO, CO, Hs, CO, CO, Hs, BRa(AV), CO, BRa(AV)))],
                           "( ( %s i^i %s ) ^m %s ) C_ ( %s ^m %s )" % (CO, Hs, BRa(AV), CO, BRa(AV)))
                gC = c5.st("sseldd", [ms, gl], "%s e. ( %s ^m %s )" % (GV, CO, BRa(AV)))
                HC = ((SCT, "%s e. %s" % (Zp, D2)), ("%s e. %s" % (Zp, D2), "%s e. %s" % (AV, LB)), ("%s e. ( %s ^m %s )" % (GV, CO, BRa(AV)), COH(AV, GV)))
                HCC = ((("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), ("%s e. %s" % (Zp, D2), "%s e. %s" % (AV, LB)), ("%s e. ( %s ^m %s )" % (GV, CO, BRa(AV)), COH(AV, GV))))
                tC = kasm.apply(p, c5, "kcocl", HCC, "%s e. %s" % (TT(AV, GV), CO), {"%s e. %s" % (Zp, D2): L5(rD, "%s e. %s" % (Zp, D2)), "%s e. %s" % (AV, LB): al, "%s e. ( %s ^m %s )" % (GV, CO, BRa(AV)): gC})
                tV = c5.st("a1i", [p.st("ovex", [], "%s e. _V" % TT(AV, GV))], "%s e. _V" % TT(AV, GV))

                def pc(c6):
                    ch6 = ch5 + [c6.H]
                    L6 = lambda lab, x: up(p, lab, x, [cz.H, c3.H, c4.H, c5.H, c6.H])
                    L56 = lambda lab, x: up(p, lab, x, [c5.H, c6.H])
                    KEQ = "%s = %s" % (KRxL(RT(DV)), KRxL(RT(TT(AV, GV))))
                    c7 = Ctx(p, (c6.t, KEQ))
                    L7 = lambda lab, x: up(p, lab, x, [cz.H, c3.H, c4.H, c5.H, c6.H, c7.H])
                    L57 = lambda lab, x: up(p, lab, x, [c5.H, c6.H, c7.H])
                    cl = c7.get("%s e. %s" % (DV, CO))
                    kss = kasm.apply(p, c7, "kcoss", (SCTt, "%s e. %s" % (Zp, D2)), "%s C_ ( %s LWt %s )" % (CO, LB, BR), {"%s e. %s" % (Zp, D2): L7(rD, "%s e. %s" % (Zp, D2))})
                    cW = c7.st("sseldd", [kss, cl], "%s e. ( %s LWt %s )" % (DV, LB, BR))
                    HC_ = lambda u, v: "LamL y e. %s ( %s ` y )" % (BRa(u), v)
                    CU = lambda u, v: "( %s LWm %s )" % (u, HC_(u, v))
                    EX = "E. %s e. %s E. %s e. ( ( %s LWt %s ) ^m %s ) %s = %s" % (UV, LB, VV, LB, BR, BRa(UV), DV, CU(UV, VV))
                    li = c7.st("syl", [cW, p.st("lwtinv", [p.st("fvex", [], "%s e. _V" % LB), p.st("fvex", [], "%s e. _V" % BR)], "( %s e. ( %s LWt %s ) -> %s )" % (DV, LB, BR, EX))], EX)
                    c8t0 = (c7.t, ("%s e. %s" % (UV, LB), "%s e. ( ( %s LWt %s ) ^m %s )" % (VV, LB, BR, BRa(UV))))
                    c8 = Ctx(p, (c8t0, "%s = %s" % (DV, CU(UV, VV))))
                    ch8 = [cz.H, c3.H, c4.H, c5.H, c6.H, c7.H, tstr(c8t0), c8.H]
                    L8_ = lambda lab, x: up(p, lab, x, ch8)
                    L78 = lambda lab, x: up(p, lab, x, [c7.H, tstr(c8t0), c8.H])
                    ceq = c8.get("%s = %s" % (DV, CU(UV, VV)))
                    ul = c8.get("%s e. %s" % (UV, LB))
                    r1 = c8.st("eqtrd", [c8.st("unieqd", [c8.st("imaeq1d", [ceq], "( %s \" { (/) } ) = ( %s \" { (/) } )" % (DV, CU(UV, VV)))], "%s = %s" % (RT(DV), RT(CU(UV, VV)))),
                                         c8.st("a1i", [p.st("lwmroot2", [p.st("vex", [], "%s e. _V" % UV), p.st("lwtftex", [p.st("fvex", [], "%s e. _V" % BR)], "%s e. _V" % HC_(UV, VV))], "%s = %s" % (RT(CU(UV, VV)), UV))], "%s = %s" % (RT(CU(UV, VV)), UV))], "%s = %s" % (RT(DV), UV))
                    r2 = c8.st("a1i", [p.st("lwmroot2", [p.st("vex", [], "%s e. _V" % AV), p.st("lwtftex", [p.st("fvex", [], "%s e. _V" % BR)], "%s e. _V" % LAMg(AV, GV))], "%s = %s" % (RT(TT(AV, GV)), AV))], "%s = %s" % (RT(TT(AV, GV)), AV))
                    k1, s1 = K13B.rw(p, c8, L78(c7.get(KEQ), KEQ), KEQ, r1, RT(DV), UV)
                    k2, s2 = K13B.rw(p, c8, k1, s1, r2, RT(TT(AV, GV)), AV)
                    assert s2 == "%s = %s" % (KRxL(UV), KRxL(AV))
                    mp = {"A": UV, "B": AV, "z": ZV}
                    fl = {"%s e. %s" % (UV, tsub(KLB, {"z": ZV})): ul, "%s e. %s" % (AV, tsub(KLB, {"z": ZV})): up(p, al, "%s e. %s" % (AV, LB), [c5.H, c6.H, c7.H, tstr(c8t0), c8.H]), s2: k2,
                          "%s e. %s" % (ZV, D2): L8_(zD, "%s e. %s" % (ZV, D2)), tsub(RPZXU, {"z": ZV}): L8_(rU, "%s e. %s" % (Zp, XAP(UTt)))}
                    assert tsub(KLB, {"z": ZV}) == LB
                    ue = kasm.apply(p, c8, "khlel", tinst(KHLEL_H, mp), "%s = %s" % (UV, AV), fl)
                    cC = c8.st("eqeltrrd", [ceq, L78(cl, "%s e. %s" % (DV, CO))], "%s e. %s" % (CU(UV, VV), CO))
                    HI = ((SCTt, "%s e. %s" % (Zp, D2)), ("%s e. _V" % UV, "%s e. _V" % HC_(UV, VV)), "%s e. %s" % (CU(UV, VV), CO))
                    CI = "A. b e. %s ( ( %s \" { b } ) e. %s /\\ %s = %s )" % (BRa(UV), HC_(UV, VV), CO, KRxL(RT("( %s \" { b } )" % HC_(UV, VV))), KCxL(UV, "b"))
                    ki = kasm.apply(p, c8, "kcoinv", HI, CI, {"%s e. %s" % (Zp, D2): L8_(rD, "%s e. %s" % (Zp, D2)), "%s e. _V" % UV: c8.st("elexd", [ul], "%s e. _V" % UV),
                                                              "%s e. _V" % HC_(UV, VV): c8.st("a1i", [p.st("lwtftex", [p.st("fvex", [], "%s e. _V" % BR)], "%s e. _V" % HC_(UV, VV))], "%s e. _V" % HC_(UV, VV)), "%s e. %s" % (CU(UV, VV), CO): cC})
                    ki2, CI2 = K13B.rw(p, c8, ki, CI, ue, UV, AV)
                    HCA = HC_(AV, VV)
                    gmap = c8.st("syl", [up(p, gl, "%s e. ( ( %s i^i %s ) ^m %s )" % (GV, CO, Hs, BRa(AV)), [c5.H, c6.H, c7.H, tstr(c8t0), c8.H]), p.st("elmapi", [], "( %s e. ( ( %s i^i %s ) ^m %s ) -> %s : %s --> ( %s i^i %s ) )" % (GV, CO, Hs, BRa(AV), GV, BRa(AV), CO, Hs))],
                                 "%s : %s --> ( %s i^i %s )" % (GV, BRa(AV), CO, Hs))

                    def py(c9):
                        ch9 = [c8.H, c9.H]
                        L9 = lambda lab, x: up(p, lab, x, ch9)
                        yl = c9.get("%s e. %s" % (YV, BRa(AV)))
                        kk = rsp_at(p, c9, "b", YV, BRa(AV), lambda b_: "( ( %s \" { %s } ) e. %s /\\ %s = %s )" % (HCA, b_, CO, KRxL(RT("( %s \" { %s } )" % (HCA, b_))), KCxL(AV, b_)), L9(ki2, CI2), yl)
                        lb = c9.st("syl", [yl, p.st("lamlbeta", [p.st("!cong", [], "( y = %s -> ( %s ` y ) = ( %s ` %s ) )" % (YV, VV, VV, YV))], "( %s e. %s -> ( %s \" { %s } ) = ( %s ` %s ) )" % (YV, BRa(AV), HCA, YV, VV, YV))],
                                   "( %s \" { %s } ) = ( %s ` %s )" % (HCA, YV, VV, YV))
                        k3, s3 = K13B.rw(p, c9, kk, "( ( %s \" { %s } ) e. %s /\\ %s = %s )" % (HCA, YV, CO, KRxL(RT("( %s \" { %s } )" % (HCA, YV))), KCxL(AV, YV)), lb, "( %s \" { %s } )" % (HCA, YV), "( %s ` %s )" % (VV, YV))
                        vC = c9.st("simpld", [k3], "( %s ` %s ) e. %s" % (VV, YV, CO))
                        vK = c9.st("simprd", [k3], "%s = %s" % (KRxL(RT("( %s ` %s )" % (VV, YV))), KCxL(AV, YV)))
                        coh = rsp_at(p, c9, "b", YV, BRa(AV), lambda b_: "%s = %s" % (KRxL(RT("( %s ` %s )" % (GV, b_))), KCxL(AV, b_)), up(p, c5.get(COH(AV, GV)), COH(AV, GV), [c5.H, c6.H, c7.H, tstr(c8t0), c8.H, c9.H]), yl)
                        gy = c9.st("syl2anc", [L9(gmap, "%s : %s --> ( %s i^i %s )" % (GV, BRa(AV), CO, Hs)), yl, p.st("ffvelcdm", [], "( ( %s : %s --> ( %s i^i %s ) /\\ %s e. %s ) -> ( %s ` %s ) e. ( %s i^i %s ) )" % (GV, BRa(AV), CO, Hs, YV, BRa(AV), GV, YV, CO, Hs))],
                                    "( %s ` %s ) e. ( %s i^i %s )" % (GV, YV, CO, Hs))
                        gH = c9.st("elin2d", [gy], "( %s ` %s ) e. %s" % (GV, YV, Hs))
                        GY = "( %s ` %s )" % (GV, YV)
                        hb = c9.st("mpbid", [gH, c9.st("mpd", [c9.st("a1i", [p.st("fvex", [], "%s e. _V" % GY)], "%s e. _V" % GY), hsel(c9, GY)], "( %s e. %s <-> %s )" % (GY, Hs, HB(GY)))], HB(GY))
                        VY = "( %s ` %s )" % (VV, YV)
                        hv = rsp_at(p, c9, CV, VY, CO, lambda cc: "( %s = %s -> %s = %s )" % (KRxL(RT(cc)), KRxL(RT(GY)), cc, GY), hb, vC)
                        return c9.st("mpd", [c9.st("eqtr4d", [vK, coh], "%s = %s" % (KRxL(RT(VY)), KRxL(RT(GY)))), hv], "%s = %s" % (VY, GY))
                    allv = ral_intro(p, c8, "y", YV, BRa(AV), lambda y: "( %s ` %s ) = ( %s ` %s )" % (VV, y, GV, y), py)
                    lq = c8.st("syl", [allv, p.st("lamleq", [], "( A. y e. %s ( %s ` y ) = ( %s ` y ) -> %s = %s )" % (BRa(AV), VV, GV, HCA, LAMg(AV, GV)))], "%s = %s" % (HCA, LAMg(AV, GV)))
                    c2_, cs2 = K13B.rw(p, c8, ceq, "%s = %s" % (DV, CU(UV, VV)), ue, UV, AV)
                    fin = c8.st("eqtrd", [c2_, c8.st("oveq2d", [lq], "( %s LWm %s ) = %s" % (AV, HCA, TT(AV, GV)))], "%s = %s" % (DV, TT(AV, GV)))
                    rx = p.st("rexlimdvva", [p.st("ex", [fin], "( %s -> ( %s = %s -> %s = %s ) )" % (tstr(c8t0), DV, CU(UV, VV), DV, TT(AV, GV)))], "( %s -> ( %s -> %s = %s ) )" % (c7.H, EX, DV, TT(AV, GV)))
                    r7 = c7.st("mpd", [li, rx], "%s = %s" % (DV, TT(AV, GV)))
                    return p.st("ex", [r7], "( %s -> ( %s -> %s = %s ) )" % (c6.H, KEQ, DV, TT(AV, GV)))
                hbT = ral_intro(p, c5, CV, DV, CO, lambda cc: "( %s = %s -> %s = %s )" % (KRxL(RT(cc)), KRxL(RT(TT(AV, GV))), cc, TT(AV, GV)), pc)
                tH = c5.st("mpbird", [hbT, c5.st("mpd", [tV, hsel(c5, TT(AV, GV))], "( %s e. %s <-> %s )" % (TT(AV, GV), Hs, HB(TT(AV, GV))))], "%s e. %s" % (TT(AV, GV), Hs))
                r5 = c5.st("elind", [tC, tH], "%s e. ( %s i^i %s )" % (TT(AV, GV), CO, Hs))
                return p.st("ex", [r5], "( %s -> ( %s -> %s e. ( %s i^i %s ) ) )" % (c4.H, COH(AV, GV), TT(AV, GV), CO, Hs))
            return ral_intro(p, c3, "g", GV, "( ( %s i^i %s ) ^m %s )" % (CO, Hs, BRa(AV)), lambda g_: "( %s -> %s e. ( %s i^i %s ) )" % (COH(AV, g_), TT(AV, g_), CO, Hs), pg)
        cl = ral_intro(p, cz, "a", AV, LB, lambda a_: "A. g e. ( ( %s i^i %s ) ^m %s ) ( %s -> %s e. ( %s i^i %s ) )" % (CO, Hs, BRa(a_), COH(a_, "g"), TT(a_, "g"), CO, Hs), pa)
        KCI = (((SCT, "%s e. %s" % (Zp, D2)), CL))
        ind = kasm.apply(p, cz, "kcoind", KCI, "%s C_ %s" % (CO, Hs), {SCT: sct, "%s e. %s" % (Zp, D2): rD, CL: cl})
        IDZ = "( i e. %s |-> ( %s ` i ) )" % (Qq, ZV)
        CTZ = CTz(ZV)

        def pab(ca2):
            def pbb(cb2):
                L = lambda lab, x: up(p, lab, x, [cz.H, ca2.H, cb2.H])
                ainC = up(p, ca2.get("%s e. %s" % (AA, CTZ)), "%s e. %s" % (AA, CTZ), [ca2.H, cb2.H])
                binC = cb2.get("%s e. %s" % (BB, CTZ))
                RB_ = lambda t: "( %s e. %s /\\ %s = %s )" % (t, CO, KRxL(RT(t)), IDZ)
                er = lambda t: p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s = %s <-> %s = %s ) )" % (t, KRxL(RT("t")), IDZ, KRxL(RT(t)), IDZ))], "( %s e. %s <-> %s )" % (t, CTZ, RB_(t)))
                ra = cb2.st("sylib", [ainC, er(AA)], RB_(AA))
                rb = cb2.st("sylib", [binC, er(BB)], RB_(BB))
                aH = cb2.st("sseldd", [L(ind, "%s C_ %s" % (CO, Hs)), cb2.st("simpld", [ra], "%s e. %s" % (AA, CO))], "%s e. %s" % (AA, Hs))
                ha = cb2.st("mpbid", [aH, cb2.st("mpd", [cb2.st("a1i", [p.st("vex", [], "%s e. _V" % AA)], "%s e. _V" % AA), hsel(cb2, AA)], "( %s e. %s <-> %s )" % (AA, Hs, HB(AA)))], HB(AA))
                hb_ = rsp_at(p, cb2, CV, BB, CO, lambda cc: "( %s = %s -> %s = %s )" % (KRxL(RT(cc)), KRxL(RT(AA)), cc, AA), ha, cb2.st("simpld", [rb], "%s e. %s" % (BB, CO)))
                ke = cb2.st("eqtr4d", [cb2.st("simprd", [rb], "%s = %s" % (KRxL(RT(BB)), IDZ)), cb2.st("simprd", [ra], "%s = %s" % (KRxL(RT(AA)), IDZ))], "%s = %s" % (KRxL(RT(BB)), KRxL(RT(AA))))
                return cb2.st("eqcomd", [cb2.st("mpd", [ke, hb_], "%s = %s" % (BB, AA))], "%s = %s" % (AA, BB))
            return ral_intro(p, ca2, "b", BB, CTZ, lambda b_: "%s = %s" % (AA, b_), pbb)
        return ral_intro(p, cz, "a", AA, CTZ, lambda a_: "A. b e. %s %s = b" % (CTZ, a_), pab)
    gb_ = ral_intro(p, cb, "z", ZV, XZ, lambda z: "A. a e. %s A. b e. %s a = b" % (CTz(z), CTz(z)), pz)
    case_b = p.st("ex", [gb_], "( %s -> ( %s -> %s ) )" % (c1.H, CRALL, GOALB))
    g1 = c1.st("mpjaod", [case_a, case_b, dis], GOALB)
    p.st("ex", [g1], "( %s -> %s )" % (c.H, KHLEB))
    p.done()


if __name__ == "__main__":
    gen_khle1g()
    gen_khlel()
    gen_khleb()
    open("k35f.msrc", "w").write("\n".join(kh.L) + "\n")
