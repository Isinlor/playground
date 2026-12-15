#!/usr/bin/env python3
"""Step 4c, M5 (k50, first part), ported from k35b: the environment with
the formers of a mutual block added, ` EIM ` , where Lean checks the
constructor types, has the model ` KMut ` , which gives every former the
family of iterated lambdas into ` 1o ` ( kmutent : the entry of one former,
kmutmod ); constant values that agree with a model of ` E ` and give every
former a value in its type are a model of ` EIM ` ( kmuent , kmumod ).
Writes k50a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr, CL
from k13b import D1, D2, D3, up, KPS, KI, W
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k15b import R0
from k16a import BD
from k16c import KIl
from k19a import NM, PM
from k24a import KCU, ONE, KXT
from k24b import FD, one_fd
import k20b
import k20c as K20
import k20d as K20D
import k40b
from k35b import xtsh_s
from k40a import MTF, MTFbody, MUT as UT, MUTbody, MVI, KTG
from k41h import Pp, NF, Ie, Ae, Qe
from k42h import NMS
from k45d import FORM, IXA
from k40d import uu as uuE
from k45b import pick
from k48a import Y_, XIF
from k48b import cbv_all
from k48c import from_ran, EF
del kh.L[:]

UTt = UT("D", "T")
Aa, Qq = Ae("E"), Qe("E")
NN = "( %s +o %s )" % (Pp, Qq)
UU = lambda e: tsub(uuE, {"E": e})
SHE = lambda e: "( %s = <. 1o , %s >. /\\ %s e. ( KLv ` _om ) )" % (BD(Ae(e), "( %s +o %s )" % (Pp, Qe(e))), UU(e), UU(e))
SHA = "A. e e. %s %s" % (NF, SHE("e"))
DIST = k40b.DIST
assert DIST == "A. a e. %s A. b e. %s ( %s = %s -> a = b )" % (NF, NF, Ie("a"), Ie("b"))
NIY = lambda Y: "( %s i^i %s ) = (/)" % (Y, NMS)
NMAE = lambda Y: "A. e e. %s %s" % (NF, NM(Ae("e"), Y))
CLAA = "A. e e. %s %s" % (NF, CL(Ae("e"), "(/)"))
EIM = tsub(k20b.EX1, {"X": XIF})
assert EIM == "<. ( ( 1st ` E ) u. %s ) , ( 2nd ` E ) >." % XIF
ENTB = lambda pv, rv, s_, f_, t=UTt: "( ( %s ` %s ) ` %s ) e. %s" % (t, pv, s_, KI(rv, W(s_, f_, t)))
GLt = lambda pv, rv, t=UTt: "A. s e. %s A. f e. %s %s" % (D1, D2, ENTB(pv, rv, "s", "f", t))
assert tsub(k20b.SX1B("p", "q", "r"), {"T": UTt}) == "( <. p , <. q , r >. >. e. X -> %s )" % GLt("p", "r")


def in_nms(p, c, e, el):
    """( H -> I_e e. NMS )"""
    MP = NMS[4:]
    K0 = Ie(e)
    er = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % K0), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> ( %s e. %s <-> E. o e. %s %s = %s ) )" % (K0, K0, NMS, NF, K0, Ie("o")))],
               "( %s e. %s <-> E. o e. %s %s = %s )" % (K0, NMS, NF, K0, Ie("o")))
    ex = c.st("sylancl", [el, p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("rspcev", [p.st("!cong", [], "( o = %s -> ( %s = %s <-> %s = %s ) )" % (e, K0, Ie("o"), K0, K0))],
                                                                         "( ( %s e. %s /\\ %s = %s ) -> E. o e. %s %s = %s )" % (e, NF, K0, K0, NF, K0, Ie("o")))],
               "E. o e. %s %s = %s" % (NF, K0, Ie("o")))
    return c.st("mpbird", [ex, c.st("a1i", [er], "( %s e. %s <-> E. o e. %s %s = %s )" % (K0, NMS, NF, K0, Ie("o")))], "%s e. %s" % (K0, NMS))


# ------------------------------------------------------------------ kmutent
KMUTENT_H = ((("T e. %s" % D3, "D e. _V", "E e. %s" % NF), ("%s e. _om" % Pp, "%s e. _om" % NF, (FORM, DIST, IXA))), (("Y e. %s" % PM, NIY("Y"), NM(Aa, "Y")), (CL(Aa, "(/)"), SHE("E"))))
KMUTENT = GLt(Ie("E"), Aa)


def gen_kmutent():
    p = P("kmutent", "The entry of former ` E ` of a mutual block holds at the constant values ` KMut ` when its type mentions only names in ` Y ` , which has none of the formers' names.")
    c = Ctx(p, KMUTENT_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(KMUTENT.split()) | {"a", "b", "e", "q", "r", "s", "t", "f", "h", "n", "k", "o", "u", "v", "w", "x", "y", "z", "p"}
    SV, FV, QV = pick(toks, 3)
    tD, sD, eN, sP, sNF, fm, dist, ixa = g("T e. %s" % D3), g("D e. _V"), g("E e. %s" % NF), g("%s e. _om" % Pp), g("%s e. _om" % NF), g(FORM), g(DIST), g(IXA)
    yP, niy, nmA, clA = g("Y e. %s" % PM), g(NIY("Y")), g(NM(Aa, "Y")), g(CL(Aa, "(/)"))
    US = UU("E")
    BDA = BD(Aa, NN)
    shp = g(SHE("E"))
    shi, usl = c.st("simpld", [shp], "%s = <. 1o , %s >." % (BDA, US)), c.st("simprd", [shp], "%s e. ( KLv ` _om )" % US)
    bd = rsp_at(p, c, "e", "E", NF, lambda e: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Ae(e), Qe(e), KPS(Ae(e), "( %s +o %s )" % (Pp, Qe(e)))), fm, eN)
    sA, sQ, kpa = c.st("simp1d", [bd], "%s e. KEx" % Aa), c.st("simp2d", [bd], "%s e. _om" % Qq), c.st("simp3d", [bd], KPS(Aa, NN))
    tV = c.st("elexd", [tD], "T e. _V")
    utD = kasm.apply(p, c, "kmutd3", k40b.MUTH, "%s e. %s" % (UTt, D3), {})
    AGW = "A. w e. Y ( T ` w ) = ( %s ` w )" % UTt
    HA = "( ( D e. _V /\\ T e. _V ) /\\ ( Y e. %s /\\ %s ) )" % (PM, NIY("Y"))
    agw = c.st("syl2anc", [c.st("jca", [sD, tV], "( D e. _V /\\ T e. _V )"), c.st("jca", [yP, niy], "( Y e. %s /\\ %s )" % (PM, NIY("Y"))), p.st("kmutagr", [], "( %s -> %s )" % (HA, AGW))], AGW)
    AGE = "A. o e. Y ( T ` o ) = ( %s ` o )" % UTt
    agr = cbv_all(p, c, agw, "Y", lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UTt, o), "w", "o")
    # the former's value at KMut
    utb = MUTbody("D", "T")
    UB = lambda n: "if ( %s e. %s , %s , ( T ` %s ) )" % (n, NMS, MTF("D", "T", KTG("D", n)), n)
    assert utb == "( n e. _om |-> %s )" % UB("n")
    I0 = Ie("E")
    kv = c.st("syl2anc", [sD, tV, p.st("kmutval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (UTt, utb))], "%s = %s" % (UTt, utb))
    fvn = K20D.fv_mpt(p, "n", utb, UB, I0, p.st("ifex", [p.st("fvex", [], "%s e. _V" % MTF("D", "T", KTG("D", I0))), p.st("fvex", [], "( T ` %s ) e. _V" % I0)], "%s e. _V" % UB(I0)))
    io = rsp_at(p, c, "e", "E", NF, lambda e: "%s e. _om" % Ie(e), ixa, eN)
    ui0 = c.st("eqtrd", [c.st("fveq1d", [kv], "( %s ` %s ) = ( %s ` %s )" % (UTt, I0, utb, I0)), c.st("syl", [io, fvn], "( %s ` %s ) = %s" % (utb, I0, UB(I0)))], "( %s ` %s ) = %s" % (UTt, I0, UB(I0)))
    it = c.st("syl", [in_nms(p, c, "E", eN), p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (I0, NMS, UB(I0), MTF("D", "T", KTG("D", I0))))], "%s = %s" % (UB(I0), MTF("D", "T", KTG("D", I0))))
    tg = kasm.apply(p, c, "ktgid", (("D e. _V", "%s e. _om" % NF), (DIST, "E e. %s" % NF)), "%s = E" % KTG("D", I0), {})
    mt = c.st("syl", [tg, p.st("!cong", [], "( %s = E -> %s = %s )" % (KTG("D", I0), MTF("D", "T", KTG("D", I0)), MTF("D", "T", "E")))], "%s = %s" % (MTF("D", "T", KTG("D", I0)), MTF("D", "T", "E")))
    TFt = MTF("D", "T", "E")
    ui = c.st("eqtrd", [c.st("eqtrd", [ui0, it], "( %s ` %s ) = %s" % (UTt, I0, MTF("D", "T", KTG("D", I0)))), mt], "( %s ` %s ) = %s" % (UTt, I0, TFt))
    CUs = lambda s_: KCU(Aa, NN, ONE, s_, R0, "T")
    TMP = MTFbody("D", "T", "E")
    assert TMP == "( s e. %s |-> %s )" % (D1, CUs("s"))
    tf = c.st("syl3anc", [sD, tV, c.st("elexd", [eN], "E e. _V"), p.st("kmtfval", [], "( ( D e. _V /\\ T e. _V /\\ E e. _V ) -> %s = %s )" % (TFt, TMP))], "%s = %s" % (TFt, TMP))
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    oneF = one_fd(p, c)


    def ps(c2):
        ch2 = [c.H, c2.H]
        sl = c2.get("%s e. %s" % (SV, D1))

        def pf(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, st: up(p, lab, st, ch3)
            sl3 = up(p, sl, "%s e. %s" % (SV, D1), [c2.H, c3.H])
            fl = c3.get("%s e. %s" % (FV, D2))
            v1 = c3.st("fveq1d", [L3(ui, "( %s ` %s ) = %s" % (UTt, I0, TFt))], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (UTt, I0, SV, TFt, SV))
            fmv = c3.st("syl", [sl3, p.st("fvmpt", [p.st("!cong", [], "( s = %s -> %s = %s )" % (SV, CUs("s"), CUs(SV))), p.st("eqid", [], "%s = %s" % (TMP, TMP)), p.st("fvex", [], "%s e. _V" % CUs(SV))],
                                          "( %s e. %s -> ( %s ` %s ) = %s )" % (SV, D1, TMP, SV, CUs(SV)))], "( %s ` %s ) = %s" % (TMP, SV, CUs(SV)))
            v2 = c3.st("eqtrd", [c3.st("fveq1d", [L3(tf, "%s = %s" % (TFt, TMP))], "( %s ` %s ) = ( %s ` %s )" % (TFt, SV, TMP, SV)), fmv], "( %s ` %s ) = %s" % (TFt, SV, CUs(SV)))
            v3 = c3.st("eqtrd", [v1, v2], "( ( %s ` %s ) ` %s ) = %s" % (UTt, I0, SV, CUs(SV)))
            BODYQ = lambda q: "( %s ` %s ) e. %s" % (ONE, q, KI(BDA, W(SV, q, "T")))
            TY = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> %s e. %s )" % (KPS(e, NN), KXT(e, NN, SV, r, "T"), ONE, KI(BD(e, NN), W(SV, "q", "T")), KCU(e, NN, ONE, SV, r, "T"), KI(e, W(SV, r, "T")))
            kc = p.st("kcutyp", [], "( %s e. _om -> ( ( ( %s e. %s /\\ T e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NN, SV, D1, D3, ONE, FD, D2, TY("e", "r")))
            kc1 = c3.st("sylc", [L3(nn, "%s e. _om" % NN), c3.st("jca", [c3.st("jca", [sl3, L3(tD, "T e. %s" % D3)], "( %s e. %s /\\ T e. %s )" % (SV, D1, D3)), L3(oneF, "%s e. %s" % (ONE, FD))],
                                                                  "( ( %s e. %s /\\ T e. %s ) /\\ %s e. %s )" % (SV, D1, D3, ONE, FD)), kc], "A. e e. KEx A. r e. %s %s" % (D2, TY("e", "r")))
            r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (Aa, TY("e", "r"), TY(Aa, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, TY(Aa, "r"), TY(Aa, R0)))],
                      "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (Aa, R0, D2, D2, TY("e", "r"), TY(Aa, R0)))
            kc2 = c3.st("sylc", [c3.st("jca", [L3(sA, "%s e. KEx" % Aa), L3(r0, "%s e. %s" % (R0, D2))], "( %s e. KEx /\\ %s e. %s )" % (Aa, R0, D2)), kc1, r2], TY(Aa, R0))

            def pq(c4):
                ch4 = ch3 + [c4.H]
                L4 = lambda lab, st: up(p, lab, st, ch4)
                qX = c4.get("%s e. %s" % (QV, KXT(Aa, NN, SV, R0, "T")))
                sl4 = up(p, sl3, "%s e. %s" % (SV, D1), [c3.H, c4.H])
                qsh = xtsh_s(p, c4, Aa, L4(sA, "%s e. KEx" % Aa), R0, L4(r0, "%s e. %s" % (R0, D2)), NN, L4(nn, "%s e. _om" % NN), L4(kpa, KPS(Aa, NN)), SV, sl4, "T", L4(tD, "T e. %s" % D3), QV, qX)
                qD = c4.st("simpld", [qsh], "%s e. %s" % (QV, D2))
                o1 = c4.st("syl", [qD, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> 1o = 1o )" % QV), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                             "( %s e. %s -> ( %s ` %s ) = 1o )" % (QV, D2, ONE, QV))], "( %s ` %s ) = 1o" % (ONE, QV))
                s1 = c4.st("fveq1d", [c4.st("fveq2d", [L4(shi, "%s = <. 1o , %s >." % (BDA, US))], "( KI ` %s ) = ( KI ` <. 1o , %s >. )" % (BDA, US))], "%s = %s" % (KI(BDA, W(SV, QV, "T")), KI("<. 1o , %s >." % US, W(SV, QV, "T"))))
                s2 = c4.st("syl3anc", [sl4, qD, L4(tD, "T e. %s" % D3),
                                       p.st("kist", [p.st("fvex", [], "%s e. _V" % US)], "( ( %s e. %s /\\ %s e. %s /\\ T e. %s ) -> %s = ( LSort ` ( ( KEv ` %s ) ` %s ) ) )" % (SV, D1, QV, D2, D3, KI("<. 1o , %s >." % US, W(SV, QV, "T")), US, SV))],
                           "%s = ( LSort ` ( ( KEv ` %s ) ` %s ) )" % (KI("<. 1o , %s >." % US, W(SV, QV, "T")), US, SV))
                ev = c4.st("syl2anc", [sl4, L4(usl, "%s e. ( KLv ` _om )" % US),
                                       p.st("kevom", [], "( ( %s e. %s /\\ %s e. ( KLv ` _om ) ) -> ( ( KEv ` %s ) ` %s ) e. _om )" % (SV, D1, US, US, SV))], "( ( KEv ` %s ) ` %s ) e. _om" % (US, SV))
                ls = c4.st("syl", [ev, p.st("k1osort", [], "( ( ( KEv ` %s ) ` %s ) e. _om -> 1o e. ( LSort ` ( ( KEv ` %s ) ` %s ) ) )" % (US, SV, US, SV))], "1o e. ( LSort ` ( ( KEv ` %s ) ` %s ) )" % (US, SV))
                m1 = c4.st("eleqtrrd", [ls, c4.st("eqtrd", [s1, s2], "%s = ( LSort ` ( ( KEv ` %s ) ` %s ) )" % (KI(BDA, W(SV, QV, "T")), US, SV))], "1o e. %s" % KI(BDA, W(SV, QV, "T")))
                return c4.st("eqeltrd", [o1, m1], BODYQ(QV))
            aq = ral_intro(p, c3, "q", QV, KXT(Aa, NN, SV, R0, "T"), BODYQ, pq)
            ty = c3.st("mpd", [c3.st("jca", [L3(kpa, KPS(Aa, NN)), aq], "( %s /\\ A. q e. %s %s )" % (KPS(Aa, NN), KXT(Aa, NN, SV, R0, "T"), BODYQ("q"))), kc2], "%s e. %s" % (CUs(SV), KI(Aa, W(SV, R0, "T"))))
            HY = "( ( %s e. KEx /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ %s )" % (Aa, SV, D1, D3, R0, D2, FV, D2, CL(Aa, "(/)"))
            hy = c3.st("3jca", [c3.st("3jca", [L3(sA, "%s e. KEx" % Aa), sl3, L3(tD, "T e. %s" % D3)], "( %s e. KEx /\\ %s e. %s /\\ T e. %s )" % (Aa, SV, D1, D3)),
                                c3.st("jca", [L3(r0, "%s e. %s" % (R0, D2)), fl], "( %s e. %s /\\ %s e. %s )" % (R0, D2, FV, D2)), L3(clA, CL(Aa, "(/)"))], HY)
            dc = c3.st("syl", [hy, p.st("kdefcl0", [], "( %s -> %s = %s )" % (HY, KIl(Aa, R0, SV, "T"), KIl(Aa, FV, SV, "T")))], "%s = %s" % (KIl(Aa, R0, SV, "T"), KIl(Aa, FV, SV, "T")))
            assert KIl(Aa, R0, SV, "T") == KI(Aa, W(SV, R0, "T"))
            HK = "( ( %s e. KEx /\\ Y e. %s /\\ %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ %s e. %s ) /\\ %s ) )" % (Aa, PM, NM(Aa, "Y"), SV, D1, FV, D2, D3, UTt, D3, AGE)
            hk = c3.st("3jca", [c3.st("3jca", [L3(sA, "%s e. KEx" % Aa), L3(yP, "Y e. %s" % PM), L3(nmA, NM(Aa, "Y"))], "( %s e. KEx /\\ Y e. %s /\\ %s )" % (Aa, PM, NM(Aa, "Y"))),
                                c3.st("jca", [sl3, fl], "( %s e. %s /\\ %s e. %s )" % (SV, D1, FV, D2)),
                                c3.st("jca", [c3.st("jca", [L3(tD, "T e. %s" % D3), L3(utD, "%s e. %s" % (UTt, D3))], "( T e. %s /\\ %s e. %s )" % (D3, UTt, D3)), L3(agr, AGE)], "( ( T e. %s /\\ %s e. %s ) /\\ %s )" % (D3, UTt, D3, AGE))], HK)
            nmo = c3.st("syl", [hk, p.st("kinmo", [], "( %s -> %s = %s )" % (HK, KI(Aa, W(SV, FV, "T")), KI(Aa, W(SV, FV, UTt))))], "%s = %s" % (KI(Aa, W(SV, FV, "T")), KI(Aa, W(SV, FV, UTt))))
            t2 = c3.st("eleqtrd", [c3.st("eleqtrd", [ty, dc], "%s e. %s" % (CUs(SV), KI(Aa, W(SV, FV, "T")))), nmo], "%s e. %s" % (CUs(SV), KI(Aa, W(SV, FV, UTt))))
            return c3.st("eqeltrd", [v3, t2], ENTB(I0, Aa, SV, FV))
        return ral_intro(p, c2, "f", FV, D2, lambda f_: ENTB(I0, Aa, SV, f_), pf)
    ral_intro(p, c, "s", SV, D1, lambda s_: "A. f e. %s %s" % (D2, ENTB(I0, Aa, s_, "f")), ps)
    p.done()


def x1_model(p, c, X, xV, km, GL, ent_at, t=UTt, xv="e", dom=NF, EB=EF):
    """( H -> t KMod EX1 ( X ) ) from ( H -> t KMod E ) and the entries of X = ran ( xv e. dom |-> EB ) through ent_at(ce, ch, CV) : GL ( I_CV , A_CV ) in ce"""
    ENTX = "<. p , <. q , r >. >."
    cq = Ctx(p, (c.t, ("p e. _om", "q e. _om", "r e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. %s" % (ENTX, X)))
    toks = set(tstr(ci.t).split()) | set(GL("p", "r").split()) | {"p", "q", "r", "s", "f"}
    CV, = pick(toks, 1)

    def prove(ce, ch2):
        eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENTX, EB(CV))), ["p", "q", "r"], [Ie(CV), "L", Ae(CV)])
        g0 = ent_at(ce, [c.H, cq.H, ci.H] + ch2, CV)
        return K20.subst_goal(p, ce, g0, GL, ["p", "r"], [Ie(CV), Ae(CV)], [eqs[0], eqs[2]])
    gg = from_ran(p, ci, ENTX, xv, dom, EB, CV, prove, GL("p", "r"))
    inv = p.st("ralrimivvva", [p.st("ex", [gg], "( %s -> ( %s e. %s -> %s ) )" % (cq.H, ENTX, X, GL("p", "r")))], "( %s -> A. p e. _om A. q e. _om A. r e. KEx ( %s e. %s -> %s ) )" % (c.H, ENTX, X, GL("p", "r")))
    HX = "( ( %s KMod E /\\ %s e. _V ) /\\ A. p e. _om A. q e. _om A. r e. KEx ( %s e. %s -> %s ) )" % (t, X, ENTX, X, GL("p", "r"))
    EXT = tsub(k20b.EX1, {"X": X})
    return c.st("syl", [c.st("jca", [c.st("jca", [km, c.st("a1i", [xV], "%s e. _V" % X)], "( %s KMod E /\\ %s e. _V )" % (t, X)), inv], HX), p.st("kmodx1", [], "( %s -> %s KMod %s )" % (HX, t, EXT))], "%s KMod %s" % (t, EXT))


def xif_v(p):
    nV = p.st("dmex", [p.st("fvex", [], "( 1st ` D ) e. _V")], "%s e. _V" % NF)
    return p.st("rnex", [p.st("mptex", [nV], "%s e. _V" % XIF[4:])], "%s e. _V" % XIF)


# ------------------------------------------------------------------ kmutmod
KMUTMOD_H = ((("T KMod E", "E e. KScp"), ("%s e. %s" % (Y_, PM), NIY(Y_))), (("D e. _V", "%s e. _om" % Pp, "%s e. _om" % NF), (FORM, DIST, IXA), (NMAE(Y_), CLAA, SHA)))
KMUTMOD = "%s KMod %s" % (UTt, EIM)


def gen_kmutmod():
    p = P("kmutmod", "The constant values ` KMut ` , which give every former of a mutual block the iterated lambda into ` 1o ` over its binders, are a model of the environment with the formers added.")
    c = Ctx(p, KMUTMOD_H)
    g = c.get
    tD = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    tV = c.st("elexd", [tD], "T e. _V")
    utD = kasm.apply(p, c, "kmutd3", k40b.MUTH, "%s e. %s" % (UTt, D3), {"T e. %s" % D3: tD})
    AGW = "A. w e. %s ( T ` w ) = ( %s ` w )" % (Y_, UTt)
    HA = "( ( D e. _V /\\ T e. _V ) /\\ ( %s e. %s /\\ %s ) )" % (Y_, PM, NIY(Y_))
    agw = c.st("syl2anc", [c.st("jca", [g("D e. _V"), tV], "( D e. _V /\\ T e. _V )"), c.st("jca", [g("%s e. %s" % (Y_, PM)), g(NIY(Y_))], "( %s e. %s /\\ %s )" % (Y_, PM, NIY(Y_))),
                           p.st("kmutagr", [], "( %s -> %s )" % (HA, AGW))], AGW)
    AGE = "A. o e. %s ( T ` o ) = ( %s ` o )" % (Y_, UTt)
    agr = cbv_all(p, c, agw, Y_, lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UTt, o), "w", "o")
    km = c.st("syl2anc", [c.st("jca", [g("T KMod E"), g("E e. KScp")], "( T KMod E /\\ E e. KScp )"), c.st("jca", [utD, agr], "( %s e. %s /\\ %s )" % (UTt, D3, AGE)),
                          p.st("kmodagr", [], "( ( ( T KMod E /\\ E e. KScp ) /\\ ( %s e. %s /\\ %s ) ) -> %s KMod E )" % (UTt, D3, AGE, UTt))], "%s KMod E" % UTt)

    def ent_at(ce, ch, CV):
        L = lambda lab, st: up(p, lab, st, ch)
        cl = ce.get("%s e. %s" % (CV, NF))
        f = {"T e. %s" % D3: L(tD, "T e. %s" % D3), "%s e. %s" % (CV, NF): cl,
             NM(Ae(CV), Y_): rsp_at(p, ce, "e", CV, NF, lambda e: NM(Ae(e), Y_), L(g(NMAE(Y_)), NMAE(Y_)), cl),
             CL(Ae(CV), "(/)"): rsp_at(p, ce, "e", CV, NF, lambda e: CL(Ae(e), "(/)"), L(g(CLAA), CLAA), cl),
             SHE(CV): rsp_at(p, ce, "e", CV, NF, SHE, L(g(SHA), SHA), cl)}
        m = {"E": CV, "Y": Y_}
        return kasm.apply(p, ce, "kmutent", tinst(KMUTENT_H, m), tsub(KMUTENT, m), f)
    x1_model(p, c, XIF, xif_v(p), km, lambda pv, rv: GLt(pv, rv), ent_at)
    p.done()


# ------------------------------------------------------------------ kmuent , kmumod
AGRY = lambda Y: "A. o e. %s ( T ` o ) = ( U ` o )" % Y
VTYE = lambda e: "A. s e. %s ( %s ` s ) e. %s" % (D1, MVI("D", "T", e), KIl(Ae(e), R0, "s", "T"))
UIVE = lambda e: "( U ` %s ) = %s" % (Ie(e), MVI("D", "T", e))
KMUENT_H = ((("T e. %s" % D3, "U e. %s" % D3), ("Y e. %s" % PM, AGRY("Y"))), (("%s e. KEx" % Aa, NM(Aa, "Y"), CL(Aa, "(/)")), (UIVE("E"), VTYE("E"))))
KMUENT = GLt(Ie("E"), Aa, "U")


def gen_kmuent():
    p = P("kmuent", "The entry of former ` E ` of a mutual block holds at constant values that agree with ` T ` on names in ` Y ` , which its type mentions, and give the former a value in its type.")
    c = Ctx(p, KMUENT_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(KMUENT.split()) | {"a", "b", "e", "q", "r", "s", "t", "f", "h", "n", "k", "o", "u", "v", "w", "x", "y", "z", "p"}
    SV, FV = pick(toks, 2)
    tD, uD, yP, agr, sA, nmA, clA, uiv, vty = g("T e. %s" % D3), g("U e. %s" % D3), g("Y e. %s" % PM), g(AGRY("Y")), g("%s e. KEx" % Aa), g(NM(Aa, "Y")), g(CL(Aa, "(/)")), g(UIVE("E")), g(VTYE("E"))
    VIB = MVI("D", "T", "E")
    I0 = Ie("E")
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))

    def ps(c2):
        ch2 = [c.H, c2.H]
        sl = c2.get("%s e. %s" % (SV, D1))

        def pf(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, st: up(p, lab, st, ch3)
            sl3 = up(p, sl, "%s e. %s" % (SV, D1), [c2.H, c3.H])
            fl = c3.get("%s e. %s" % (FV, D2))
            v1 = c3.st("fveq1d", [L3(uiv, UIVE("E"))], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (I0, SV, VIB, SV))
            ty = rsp_at(p, c3, "s", SV, D1, lambda s_: "( %s ` %s ) e. %s" % (VIB, s_, KIl(Aa, R0, s_, "T")), L3(vty, VTYE("E")), sl3)
            HY = "( ( %s e. KEx /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ %s )" % (Aa, SV, D1, D3, R0, D2, FV, D2, CL(Aa, "(/)"))
            hy = c3.st("3jca", [c3.st("3jca", [L3(sA, "%s e. KEx" % Aa), sl3, L3(tD, "T e. %s" % D3)], "( %s e. KEx /\\ %s e. %s /\\ T e. %s )" % (Aa, SV, D1, D3)),
                                c3.st("jca", [L3(r0, "%s e. %s" % (R0, D2)), fl], "( %s e. %s /\\ %s e. %s )" % (R0, D2, FV, D2)), L3(clA, CL(Aa, "(/)"))], HY)
            dc = c3.st("syl", [hy, p.st("kdefcl0", [], "( %s -> %s = %s )" % (HY, KIl(Aa, R0, SV, "T"), KIl(Aa, FV, SV, "T")))], "%s = %s" % (KIl(Aa, R0, SV, "T"), KIl(Aa, FV, SV, "T")))
            HK = "( ( %s e. KEx /\\ Y e. %s /\\ %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) )" % (Aa, PM, NM(Aa, "Y"), SV, D1, FV, D2, D3, D3, AGRY("Y"))
            hk = c3.st("3jca", [c3.st("3jca", [L3(sA, "%s e. KEx" % Aa), L3(yP, "Y e. %s" % PM), L3(nmA, NM(Aa, "Y"))], "( %s e. KEx /\\ Y e. %s /\\ %s )" % (Aa, PM, NM(Aa, "Y"))),
                                c3.st("jca", [sl3, fl], "( %s e. %s /\\ %s e. %s )" % (SV, D1, FV, D2)),
                                c3.st("jca", [c3.st("jca", [L3(tD, "T e. %s" % D3), L3(uD, "U e. %s" % D3)], "( T e. %s /\\ U e. %s )" % (D3, D3)), L3(agr, AGRY("Y"))], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGRY("Y")))], HK)
            nmo = c3.st("syl", [hk, p.st("kinmo", [], "( %s -> %s = %s )" % (HK, KI(Aa, W(SV, FV, "T")), KI(Aa, W(SV, FV, "U"))))], "%s = %s" % (KI(Aa, W(SV, FV, "T")), KI(Aa, W(SV, FV, "U"))))
            assert KIl(Aa, FV, SV, "T") == KI(Aa, W(SV, FV, "T"))
            t2 = c3.st("eleqtrd", [c3.st("eleqtrd", [ty, dc], "( %s ` %s ) e. %s" % (VIB, SV, KI(Aa, W(SV, FV, "T")))), nmo], "( %s ` %s ) e. %s" % (VIB, SV, KI(Aa, W(SV, FV, "U"))))
            return c3.st("eqeltrd", [v1, t2], ENTB(I0, Aa, SV, FV, "U"))
        return ral_intro(p, c2, "f", FV, D2, lambda f_: ENTB(I0, Aa, SV, f_, "U"), pf)
    ral_intro(p, c, "s", SV, D1, lambda s_: "A. f e. %s %s" % (D2, ENTB(I0, Aa, s_, "f", "U")), ps)
    p.done()


UIVA = "A. e e. %s %s" % (NF, UIVE("e"))
VTYA = "A. e e. %s %s" % (NF, VTYE("e"))
AKA = "A. e e. %s %s e. KEx" % (NF, Ae("e"))
KMUMOD_H = (("T KMod E", "E e. KScp", "%s e. %s" % (Y_, PM)), (("U e. %s" % D3, AGRY(Y_)), (AKA, NMAE(Y_), CLAA)), (UIVA, VTYA))
KMUMOD = "U KMod %s" % EIM


def gen_kmumod():
    p = P("kmumod", "Constant values that agree with a model on the declared names and give every former of a mutual block a value in its type are a model of the environment with the formers added.")
    c = Ctx(p, KMUMOD_H)
    g = c.get
    tD = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    km = c.st("syl2anc", [c.st("jca", [g("T KMod E"), g("E e. KScp")], "( T KMod E /\\ E e. KScp )"), c.st("jca", [g("U e. %s" % D3), g(AGRY(Y_))], "( U e. %s /\\ %s )" % (D3, AGRY(Y_))),
                          p.st("kmodagr", [], "( ( ( T KMod E /\\ E e. KScp ) /\\ ( U e. %s /\\ %s ) ) -> U KMod E )" % (D3, AGRY(Y_)))], "U KMod E")

    def ent_at(ce, ch, CV):
        L = lambda lab, st: up(p, lab, st, ch)
        cl = ce.get("%s e. %s" % (CV, NF))
        f = {"T e. %s" % D3: L(tD, "T e. %s" % D3),
             "%s e. KEx" % Ae(CV): rsp_at(p, ce, "e", CV, NF, lambda e: "%s e. KEx" % Ae(e), L(g(AKA), AKA), cl),
             NM(Ae(CV), Y_): rsp_at(p, ce, "e", CV, NF, lambda e: NM(Ae(e), Y_), L(g(NMAE(Y_)), NMAE(Y_)), cl),
             CL(Ae(CV), "(/)"): rsp_at(p, ce, "e", CV, NF, lambda e: CL(Ae(e), "(/)"), L(g(CLAA), CLAA), cl),
             UIVE(CV): rsp_at(p, ce, "e", CV, NF, UIVE, L(g(UIVA), UIVA), cl),
             VTYE(CV): rsp_at(p, ce, "e", CV, NF, VTYE, L(g(VTYA), VTYA), cl)}
        m = {"E": CV, "Y": Y_}
        return kasm.apply(p, ce, "kmuent", tinst(KMUENT_H, m), tsub(KMUENT, m), f)
    x1_model(p, c, XIF, xif_v(p), km, lambda pv, rv: GLt(pv, rv, "U"), ent_at, t="U")
    p.done()


if __name__ == "__main__":
    gen_kmutent()
    gen_kmutmod()
    gen_kmuent()
    gen_kmumod()
    open("k50a.msrc", "w").write("\n".join(kh.L) + "\n")
