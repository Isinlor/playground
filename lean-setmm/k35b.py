#!/usr/bin/env python3
"""Step 4b (k35, discharging the semantic hypotheses of the environment
step): the environment with the type former added, ` E_I ` , where Lean
checks the constructor types, has the model ` KUt ` , which gives the
former the family of iterated lambdas into ` 1o ` ( kutmod ; ` k1osort ` :
` 1o ` is in every sort's value).  Writes k35b.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import up, KPS, KI, W
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub, leaves
from k15b import R0
from k16b import Mm, Cs, HD_t, As, Is, Pp, Qq, NN
from k16a import BD
from k16c import KIl
from k19a import NM, PM
from k24a import UT, KCU, ONE, TF, KXT
from k24b import FD, one_fd
import k20c as K20
import k20d as K20D
from k30y import pick
del kh.L[:]

YE = "dom ( 1st ` E )"
EI = "<. ( ( 1st ` E ) u. { <. %s , <. L , %s >. >. } ) , ( 2nd ` E ) >." % (Is, As)
UTt = UT("D", "T")
TFt = TF("D", "T")
SHI0 = K20.SHI[0]
USx = SHI0.split(" = <. 1o , ", 1)[1][:-3]
assert SHI0 == "%s = <. 1o , %s >." % (BD(As, NN), USx)

K1OSORT = "1o e. ( LSort ` N )"


def gen_k1osort():
    p = P("k1osort", "The true proposition ` 1o ` is in the value of every sort.")
    c = Ctx(p, "N e. _om")
    nl = c.get("N e. _om")
    IF = "if ( N = (/) , 2o , ( LU ` U. N ) )"
    lv = c.st("syl", [nl, p.st("lsortval", [], "( N e. _om -> ( LSort ` N ) = %s )" % IF)], "( LSort ` N ) = %s" % IF)
    c0 = Ctx(p, (c.t, "N = (/)"))
    a0 = c0.st("eleqtrrd", [c0.st("a1i", [p.st("1oel2o", [], "1o e. 2o")], "1o e. 2o"), c0.st("syl", [c0.get("N = (/)"), p.st("iftrue", [], "( N = (/) -> %s = 2o )" % IF)], "%s = 2o" % IF)], "1o e. %s" % IF)
    c1 = Ctx(p, (c.t, "-. N = (/)"))
    n1 = up(p, nl, "N e. _om", [c.H, c1.H])
    uo = c1.st("syl", [n1, p.st("nnuni", [], "( N e. _om -> U. N e. _om )")], "U. N e. _om")
    u0 = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("luuniv", [], "( (/) e. _om -> ( LU ` (/) ) e. Univ )")], "( LU ` (/) ) e. Univ")
    tr = p.st("ax-mp", [u0, p.st("grutr", [], "( ( LU ` (/) ) e. Univ -> Tr ( LU ` (/) ) )")], "Tr ( LU ` (/) )")
    trl = p.st("ax-mp", [tr, p.st("trel", [], "( Tr ( LU ` (/) ) -> ( ( 1o e. _om /\\ _om e. ( LU ` (/) ) ) -> 1o e. ( LU ` (/) ) ) )")], "( ( 1o e. _om /\\ _om e. ( LU ` (/) ) ) -> 1o e. ( LU ` (/) ) )")
    o1 = p.st("mp2an", [p.st("1onn", [], "1o e. _om"), p.st("omlu0", [], "_om e. ( LU ` (/) )"), trl], "1o e. ( LU ` (/) )")
    mono = c1.st("syl3anc", [c1.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), uo, c1.st("a1i", [p.st("0ss", [], "(/) C_ U. N")], "(/) C_ U. N"),
                             p.st("lumono", [], "( ( (/) e. _om /\\ U. N e. _om /\\ (/) C_ U. N ) -> ( LU ` (/) ) C_ ( LU ` U. N ) )")], "( LU ` (/) ) C_ ( LU ` U. N )")
    o2 = c1.st("sseldd", [mono, c1.st("a1i", [o1], "1o e. ( LU ` (/) )")], "1o e. ( LU ` U. N )")
    a1 = c1.st("eleqtrrd", [o2, c1.st("syl", [c1.get("-. N = (/)"), p.st("iffalse", [], "( -. N = (/) -> %s = ( LU ` U. N ) )" % IF)], "%s = ( LU ` U. N )" % IF)], "1o e. %s" % IF)
    b = p.st("pm2.61dan", [a0, a1], "( %s -> 1o e. %s )" % (c.H, IF))
    c.st("eleqtrrd", [b, lv], K1OSORT)
    p.done()


def xtsh_s(p, c, E, El, R, Rl, N, Nl, kpsl, Sv, Svl, T, Tl, u, ul):
    """k24n's xtsh2 at the level valuation Sv: ( H -> ( u e. D2 /\\ A. t e. _om ( u ` ( N +o t ) ) = ( R ` t ) ) )"""
    CTXs = "( %s e. %s /\\ %s e. %s )" % (Sv, D1, T, D3)
    concl = lambda e, r: "A. q e. %s ( q e. %s /\\ A. t e. _om ( q ` ( %s +o t ) ) = ( %s ` t ) )" % (KXT(e, N, Sv, r, T), D2, N, r)
    body = lambda e, r: "( %s -> %s )" % (KPS(e, N), concl(e, r))
    k = p.st("kxtsh", [], "( %s e. _om -> ( %s -> A. a e. KEx A. b e. %s %s ) )" % (N, CTXs, D2, body("a", "b")))
    ctx = c.st("jca", [Svl, Tl], CTXs)
    allr = c.st("sylc", [Nl, ctx, k], "A. a e. KEx A. b e. %s %s" % (D2, body("a", "b")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (E, body("a", "b"), body(E, "b"))),
                          p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (R, body(E, "b"), body(E, R)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. a e. KEx A. b e. %s %s -> %s ) )" % (E, R, D2, D2, body("a", "b"), body(E, R)))
    b = c.st("sylc", [c.st("jca", [El, Rl], "( %s e. KEx /\\ %s e. %s )" % (E, R, D2)), allr, r2s], body(E, R))
    cc = c.st("mpd", [kpsl, b], concl(E, R))
    return rsp_at(p, c, "q", u, KXT(E, N, Sv, R, T), lambda q: "( %s e. %s /\\ A. t e. _om ( %s ` ( %s +o t ) ) = ( %s ` t ) )" % (q, D2, q, N, R), cc, ul)


KUTMOD_H = ((("T KMod E", "E e. KScp", "%s e. %s" % (YE, PM)), HD_t[0]), (("-. %s e. %s" % (Is, YE), NM(As, YE)), (CL(As, "(/)"), SHI0, "%s e. ( KLv ` _om )" % USx)))
KUTMOD = "%s KMod %s" % (UTt, EI)
ENTB = lambda pv, rv, s_, f_: "( ( %s ` %s ) ` %s ) e. %s" % (UTt, pv, s_, KI(rv, W(s_, f_, UTt)))


def gen_kutmod():
    p = P("kutmod", "The constant values ` KUt ` , which give the type former the iterated lambda into ` 1o ` over its binders, are a model of the environment with the type former added.")
    c = Ctx(p, KUTMOD_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(KUTMOD.split()) | {"a", "b", "e", "q", "r", "s", "t", "f", "h", "n", "k", "o", "u", "v", "w", "x", "y", "z", "p"}
    SV, FV, QV = pick(toks, 3)
    assert not ({"p", "q", "r", "s", "f"} & set(tstr(c.t).split()))
    sD, sA, sP, sQ, kpa, sI = g("D e. _V"), g("%s e. KEx" % As), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g(KPS(As, NN)), g("%s e. _om" % Is)
    yP, nIY, nmA, clA, shi, usl = g("%s e. %s" % (YE, PM)), g("-. %s e. %s" % (Is, YE)), g(NM(As, YE)), g(CL(As, "(/)")), g(SHI0), g("%s e. ( KLv ` _om )" % USx)
    tD = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    tV = c.st("elexd", [tD], "T e. _V")
    HU = "( T e. %s /\\ ( D e. _V /\\ ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) ) /\\ %s )" % (D3, As, Pp, Qq, KPS(As, NN))
    hu = c.st("3jca", [tD, c.st("jca", [sD, c.st("3jca", [sA, sP, sQ], "( %s e. KEx /\\ %s e. _om /\\ %s e. _om )" % (As, Pp, Qq))], "( D e. _V /\\ ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) )" % (As, Pp, Qq)), kpa], HU)
    utD = c.st("syl", [hu, p.st("kutd3", [], "( %s -> %s e. %s )" % (HU, UTt, D3))], "%s e. %s" % (UTt, D3))
    AGE = "A. o e. %s ( T ` o ) = ( %s ` o )" % (YE, UTt)
    agr = c.st("syl2anc", [c.st("jca", [sD, tV], "( D e. _V /\\ T e. _V )"), c.st("jca", [yP, nIY], "( %s e. %s /\\ -. %s e. %s )" % (YE, PM, Is, YE)),
                           p.st("kutagr", [], "( ( ( D e. _V /\\ T e. _V ) /\\ ( %s e. %s /\\ -. %s e. %s ) ) -> %s )" % (YE, PM, Is, YE, AGE))], AGE)
    km = c.st("syl2anc", [c.st("jca", [g("T KMod E"), g("E e. KScp")], "( T KMod E /\\ E e. KScp )"), c.st("jca", [utD, agr], "( %s e. %s /\\ %s )" % (UTt, D3, AGE)),
                          p.st("kmodagr", [], "( ( ( T KMod E /\\ E e. KScp ) /\\ ( %s e. %s /\\ %s ) ) -> %s KMod E )" % (UTt, D3, AGE, UTt))], "%s KMod E" % UTt)
    # the former's value at KUt
    UB = lambda n: "if ( %s = %s , %s , ( T ` %s ) )" % (n, Is, TFt, n)
    UMP = "( n e. _om |-> %s )" % UB("n")
    kv = c.st("syl2anc", [sD, tV, p.st("kutval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (UTt, UMP))], "%s = %s" % (UTt, UMP))
    fvn = K20D.fv_mpt(p, "n", UMP, UB, Is, p.st("ifex", [p.st("fvex", [], "%s e. _V" % TFt), p.st("fvex", [], "( T ` %s ) e. _V" % Is)], "%s e. _V" % UB(Is)))
    ui0 = c.st("eqtrd", [c.st("fveq1d", [kv], "( %s ` %s ) = ( %s ` %s )" % (UTt, Is, UMP, Is)), c.st("syl", [sI, fvn], "( %s ` %s ) = %s" % (UMP, Is, UB(Is)))], "( %s ` %s ) = %s" % (UTt, Is, UB(Is)))
    it = p.st("ax-mp", [p.st("eqid", [], "%s = %s" % (Is, Is)), p.st("iftrue", [], "( %s = %s -> %s = %s )" % (Is, Is, UB(Is), TFt))], "%s = %s" % (UB(Is), TFt))
    ui = c.st("eqtrd", [ui0, c.st("a1i", [it], "%s = %s" % (UB(Is), TFt))], "( %s ` %s ) = %s" % (UTt, Is, TFt))
    CUs = lambda s_: KCU(As, NN, ONE, s_, R0, "T")
    TMP = "( s e. %s |-> %s )" % (D1, CUs("s"))
    tf = c.st("syl2anc", [sD, tV, p.st("ktfval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (TFt, TMP))], "%s = %s" % (TFt, TMP))
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    oneF = one_fd(p, c)

    def ps(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        sl = c2.get("%s e. %s" % (SV, D1))

        def pf(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, st: up(p, lab, st, ch3)
            sl3 = up(p, sl, "%s e. %s" % (SV, D1), [c2.H, c3.H])
            fl = c3.get("%s e. %s" % (FV, D2))
            v1 = c3.st("fveq1d", [L3(ui, "( %s ` %s ) = %s" % (UTt, Is, TFt))], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (UTt, Is, SV, TFt, SV))
            fm = c3.st("syl", [sl3, p.st("fvmpt", [p.st("!cong", [], "( s = %s -> %s = %s )" % (SV, CUs("s"), CUs(SV))), p.st("eqid", [], "%s = %s" % (TMP, TMP)), p.st("fvex", [], "%s e. _V" % CUs(SV))],
                                         "( %s e. %s -> ( %s ` %s ) = %s )" % (SV, D1, TMP, SV, CUs(SV)))], "( %s ` %s ) = %s" % (TMP, SV, CUs(SV)))
            v2 = c3.st("eqtrd", [c3.st("fveq1d", [L3(tf, "%s = %s" % (TFt, TMP))], "( %s ` %s ) = ( %s ` %s )" % (TFt, SV, TMP, SV)), fm], "( %s ` %s ) = %s" % (TFt, SV, CUs(SV)))
            v3 = c3.st("eqtrd", [v1, v2], "( ( %s ` %s ) ` %s ) = %s" % (UTt, Is, SV, CUs(SV)))
            # kcutyp at A from R0
            BODYQ = lambda q: "( %s ` %s ) e. %s" % (ONE, q, KI(BD(As, NN), W(SV, q, "T")))
            TY = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> %s e. %s )" % (KPS(e, NN), KXT(e, NN, SV, r, "T"), ONE, KI(BD(e, NN), W(SV, "q", "T")), KCU(e, NN, ONE, SV, r, "T"), KI(e, W(SV, r, "T")))
            kc = p.st("kcutyp", [], "( %s e. _om -> ( ( ( %s e. %s /\\ T e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NN, SV, D1, D3, ONE, FD, D2, TY("e", "r")))
            kc1 = c3.st("sylc", [L3(nn, "%s e. _om" % NN), c3.st("jca", [c3.st("jca", [sl3, L3(tD, "T e. %s" % D3)], "( %s e. %s /\\ T e. %s )" % (SV, D1, D3)), L3(oneF, "%s e. %s" % (ONE, FD))],
                                                                  "( ( %s e. %s /\\ T e. %s ) /\\ %s e. %s )" % (SV, D1, D3, ONE, FD)), kc], "A. e e. KEx A. r e. %s %s" % (D2, TY("e", "r")))
            r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (As, TY("e", "r"), TY(As, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, TY(As, "r"), TY(As, R0)))],
                      "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (As, R0, D2, D2, TY("e", "r"), TY(As, R0)))
            kc2 = c3.st("sylc", [c3.st("jca", [L3(sA, "%s e. KEx" % As), L3(r0, "%s e. %s" % (R0, D2))], "( %s e. KEx /\\ %s e. %s )" % (As, R0, D2)), kc1, r2], TY(As, R0))

            def pq(c4):
                ch4 = ch3 + [c4.H]
                L4 = lambda lab, st: up(p, lab, st, ch4)
                qX = c4.get("%s e. %s" % (QV, KXT(As, NN, SV, R0, "T")))
                qsh = xtsh_s(p, c4, As, L4(sA, "%s e. KEx" % As), R0, L4(r0, "%s e. %s" % (R0, D2)), NN, L4(nn, "%s e. _om" % NN), L4(kpa, KPS(As, NN)), SV, up(p, sl3, "%s e. %s" % (SV, D1), [c3.H, c4.H]), "T", L4(tD, "T e. %s" % D3), QV, qX)
                qD = c4.st("simpld", [qsh], "%s e. %s" % (QV, D2))
                o1 = c4.st("syl", [qD, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> 1o = 1o )" % QV), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                             "( %s e. %s -> ( %s ` %s ) = 1o )" % (QV, D2, ONE, QV))], "( %s ` %s ) = 1o" % (ONE, QV))
                s1 = c4.st("fveq1d", [c4.st("fveq2d", [L4(shi, SHI0)], "( KI ` %s ) = ( KI ` <. 1o , %s >. )" % (BD(As, NN), USx))], "%s = %s" % (KI(BD(As, NN), W(SV, QV, "T")), KI("<. 1o , %s >." % USx, W(SV, QV, "T"))))
                s2 = c4.st("syl3anc", [up(p, sl3, "%s e. %s" % (SV, D1), [c3.H, c4.H]), qD, L4(tD, "T e. %s" % D3),
                                       p.st("kist", [p.st("fvex", [], "%s e. _V" % USx)], "( ( %s e. %s /\\ %s e. %s /\\ T e. %s ) -> %s = ( LSort ` ( ( KEv ` %s ) ` %s ) ) )" % (SV, D1, QV, D2, D3, KI("<. 1o , %s >." % USx, W(SV, QV, "T")), USx, SV))],
                           "%s = ( LSort ` ( ( KEv ` %s ) ` %s ) )" % (KI("<. 1o , %s >." % USx, W(SV, QV, "T")), USx, SV))
                ev = c4.st("syl2anc", [up(p, sl3, "%s e. %s" % (SV, D1), [c3.H, c4.H]), L4(usl, "%s e. ( KLv ` _om )" % USx),
                                       p.st("kevom", [], "( ( %s e. %s /\\ %s e. ( KLv ` _om ) ) -> ( ( KEv ` %s ) ` %s ) e. _om )" % (SV, D1, USx, USx, SV))], "( ( KEv ` %s ) ` %s ) e. _om" % (USx, SV))
                ls = c4.st("syl", [ev, p.st("k1osort", [], "( ( ( KEv ` %s ) ` %s ) e. _om -> 1o e. ( LSort ` ( ( KEv ` %s ) ` %s ) ) )" % (USx, SV, USx, SV))], "1o e. ( LSort ` ( ( KEv ` %s ) ` %s ) )" % (USx, SV))
                m1 = c4.st("eleqtrrd", [ls, c4.st("eqtrd", [s1, s2], "%s = ( LSort ` ( ( KEv ` %s ) ` %s ) )" % (KI(BD(As, NN), W(SV, QV, "T")), USx, SV))], "1o e. %s" % KI(BD(As, NN), W(SV, QV, "T")))
                return c4.st("eqeltrd", [o1, m1], BODYQ(QV))
            aq = ral_intro(p, c3, "q", QV, KXT(As, NN, SV, R0, "T"), BODYQ, pq)
            ty = c3.st("mpd", [c3.st("jca", [L3(kpa, KPS(As, NN)), aq], "( %s /\\ A. q e. %s %s )" % (KPS(As, NN), KXT(As, NN, SV, R0, "T"), BODYQ("q"))), kc2], "%s e. %s" % (CUs(SV), KI(As, W(SV, R0, "T"))))
            # to the tail f , then to KUt
            HY = "( ( %s e. KEx /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ %s )" % (As, SV, D1, D3, R0, D2, FV, D2, CL(As, "(/)"))
            hy = c3.st("3jca", [c3.st("3jca", [L3(sA, "%s e. KEx" % As), sl3, L3(tD, "T e. %s" % D3)], "( %s e. KEx /\\ %s e. %s /\\ T e. %s )" % (As, SV, D1, D3)),
                                c3.st("jca", [L3(r0, "%s e. %s" % (R0, D2)), fl], "( %s e. %s /\\ %s e. %s )" % (R0, D2, FV, D2)), L3(clA, CL(As, "(/)"))], HY)
            dc = c3.st("syl", [hy, p.st("kdefcl0", [], "( %s -> %s = %s )" % (HY, KIl(As, R0, SV, "T"), KIl(As, FV, SV, "T")))], "%s = %s" % (KIl(As, R0, SV, "T"), KIl(As, FV, SV, "T")))
            assert KIl(As, R0, SV, "T") == KI(As, W(SV, R0, "T"))
            HK = "( ( %s e. KEx /\\ %s e. %s /\\ %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ %s e. %s ) /\\ %s ) )" % (As, YE, PM, NM(As, YE), SV, D1, FV, D2, D3, UTt, D3, AGE)
            hk = c3.st("3jca", [c3.st("3jca", [L3(sA, "%s e. KEx" % As), L3(yP, "%s e. %s" % (YE, PM)), L3(nmA, NM(As, YE))], "( %s e. KEx /\\ %s e. %s /\\ %s )" % (As, YE, PM, NM(As, YE))),
                                c3.st("jca", [sl3, fl], "( %s e. %s /\\ %s e. %s )" % (SV, D1, FV, D2)),
                                c3.st("jca", [c3.st("jca", [L3(tD, "T e. %s" % D3), L3(utD, "%s e. %s" % (UTt, D3))], "( T e. %s /\\ %s e. %s )" % (D3, UTt, D3)), L3(agr, AGE)], "( ( T e. %s /\\ %s e. %s ) /\\ %s )" % (D3, UTt, D3, AGE))], HK)
            nmo = c3.st("syl", [hk, p.st("kinmo", [], "( %s -> %s = %s )" % (HK, KI(As, W(SV, FV, "T")), KI(As, W(SV, FV, UTt))))], "%s = %s" % (KI(As, W(SV, FV, "T")), KI(As, W(SV, FV, UTt))))
            t2 = c3.st("eleqtrd", [c3.st("eleqtrd", [ty, dc], "%s e. %s" % (CUs(SV), KI(As, W(SV, FV, "T")))), nmo], "%s e. %s" % (CUs(SV), KI(As, W(SV, FV, UTt))))
            return c3.st("eqeltrd", [v3, t2], ENTB(Is, As, SV, FV))
        return ral_intro(p, c2, "f", FV, D2, lambda f_: ENTB(Is, As, SV, f_), pf)
    ENT = "A. s e. %s A. f e. %s %s" % (D1, D2, ENTB(Is, As, "s", "f"))
    ent = ral_intro(p, c, "s", SV, D1, lambda s_: "A. f e. %s %s" % (D2, ENTB(Is, As, s_, "f")), ps)
    # the singleton of the former's entry
    X1 = "{ <. %s , <. L , %s >. >. }" % (Is, As)
    ENTX = "<. p , <. q , r >. >."
    GL = lambda pv, rv: "A. s e. %s A. f e. %s %s" % (D1, D2, ENTB(pv, rv, "s", "f"))
    cq = Ctx(p, (c.t, ("p e. _om", "q e. _om", "r e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. %s" % (ENTX, X1)))
    ee = ci.st("syl", [ci.get("%s e. %s" % (ENTX, X1)), p.st("elsni", [], "( %s e. %s -> %s = <. %s , <. L , %s >. >. )" % (ENTX, X1, ENTX, Is, As))], "%s = <. %s , <. L , %s >. >." % (ENTX, Is, As))
    eqs = K20.ent_eq(p, ci, ee, ["p", "q", "r"], [Is, "L", As])
    gg = K20.subst_goal(p, ci, up(p, ent, ENT, [c.H, cq.H, ci.H]), GL, ["p", "r"], [Is, As], [eqs[0], eqs[2]])
    inv = p.st("ralrimivvva", [p.st("ex", [gg], "( %s -> ( %s e. %s -> %s ) )" % (cq.H, ENTX, X1, GL("p", "r")))], "( %s -> A. p e. _om A. q e. _om A. r e. KEx ( %s e. %s -> %s ) )" % (c.H, ENTX, X1, GL("p", "r")))
    xV = c.st("a1i", [p.st("snex", [], "%s e. _V" % X1)], "%s e. _V" % X1)
    HX = "( ( %s KMod E /\\ %s e. _V ) /\\ A. p e. _om A. q e. _om A. r e. KEx ( %s e. %s -> %s ) )" % (UTt, X1, ENTX, X1, GL("p", "r"))
    c.st("syl", [c.st("jca", [c.st("jca", [km, xV], "( %s KMod E /\\ %s e. _V )" % (UTt, X1)), inv], HX), p.st("kmodx1", [], "( %s -> %s )" % (HX, KUTMOD))], KUTMOD)
    p.done()



VIBt = "( KVib ` <. D , T >. )"
AGRE = "A. o e. %s ( T ` o ) = ( U ` o )" % YE
VTY = "A. s e. %s ( %s ` s ) e. %s" % (D1, VIBt, KIl(As, R0, "s", "T"))
KUMOD_H = (("T KMod E", "E e. KScp", "%s e. %s" % (YE, PM)), (("U e. %s" % D3, AGRE, "( U ` %s ) = %s" % (Is, VIBt)), ("%s e. KEx" % As, NM(As, YE), CL(As, "(/)"))), VTY)
KUMOD = "U KMod %s" % EI


def gen_kumod():
    p = P("kumod", "Constant values that agree with a model on the declared names and give the type former a value in its type are a model of the environment with the type former added.")
    c = Ctx(p, KUMOD_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(KUMOD.split()) | {"a", "b", "e", "q", "r", "s", "t", "f", "h", "n", "k", "o", "u", "v", "w", "x", "y", "z", "p"}
    SV, FV = pick(toks, 2)
    assert not ({"p", "q", "r", "s", "f"} & set(tstr(c.t).split()) - {"s"})
    sA, yP, nmA, clA, uD, agr, uiv = g("%s e. KEx" % As), g("%s e. %s" % (YE, PM)), g(NM(As, YE)), g(CL(As, "(/)")), g("U e. %s" % D3), g(AGRE), g("( U ` %s ) = %s" % (Is, VIBt))
    tD = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    km = c.st("syl2anc", [c.st("jca", [g("T KMod E"), g("E e. KScp")], "( T KMod E /\\ E e. KScp )"), c.st("jca", [uD, agr], "( U e. %s /\\ %s )" % (D3, AGRE)),
                          p.st("kmodagr", [], "( ( ( T KMod E /\\ E e. KScp ) /\\ ( U e. %s /\\ %s ) ) -> U KMod E )" % (D3, AGRE))], "U KMod E")
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    EB = lambda pv, rv, s_, f_: "( ( U ` %s ) ` %s ) e. %s" % (pv, s_, KI(rv, W(s_, f_, "U")))

    def ps(c2):
        ch2 = [c.H, c2.H]
        sl = c2.get("%s e. %s" % (SV, D1))

        def pf(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, st: up(p, lab, st, ch3)
            sl3 = up(p, sl, "%s e. %s" % (SV, D1), [c2.H, c3.H])
            fl = c3.get("%s e. %s" % (FV, D2))
            v1 = c3.st("fveq1d", [L3(uiv, "( U ` %s ) = %s" % (Is, VIBt))], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (Is, SV, VIBt, SV))
            ty = rsp_at(p, c3, "s", SV, D1, lambda s_: "( %s ` %s ) e. %s" % (VIBt, s_, KIl(As, R0, s_, "T")), L3(g(VTY), VTY), sl3)
            HY = "( ( %s e. KEx /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ %s )" % (As, SV, D1, D3, R0, D2, FV, D2, CL(As, "(/)"))
            hy = c3.st("3jca", [c3.st("3jca", [L3(sA, "%s e. KEx" % As), sl3, L3(tD, "T e. %s" % D3)], "( %s e. KEx /\\ %s e. %s /\\ T e. %s )" % (As, SV, D1, D3)),
                                c3.st("jca", [L3(r0, "%s e. %s" % (R0, D2)), fl], "( %s e. %s /\\ %s e. %s )" % (R0, D2, FV, D2)), L3(clA, CL(As, "(/)"))], HY)
            dc = c3.st("syl", [hy, p.st("kdefcl0", [], "( %s -> %s = %s )" % (HY, KIl(As, R0, SV, "T"), KIl(As, FV, SV, "T")))], "%s = %s" % (KIl(As, R0, SV, "T"), KIl(As, FV, SV, "T")))
            HK = "( ( %s e. KEx /\\ %s e. %s /\\ %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) )" % (As, YE, PM, NM(As, YE), SV, D1, FV, D2, D3, D3, AGRE)
            hk = c3.st("3jca", [c3.st("3jca", [L3(sA, "%s e. KEx" % As), L3(yP, "%s e. %s" % (YE, PM)), L3(nmA, NM(As, YE))], "( %s e. KEx /\\ %s e. %s /\\ %s )" % (As, YE, PM, NM(As, YE))),
                                c3.st("jca", [sl3, fl], "( %s e. %s /\\ %s e. %s )" % (SV, D1, FV, D2)),
                                c3.st("jca", [c3.st("jca", [L3(tD, "T e. %s" % D3), L3(uD, "U e. %s" % D3)], "( T e. %s /\\ U e. %s )" % (D3, D3)), L3(agr, AGRE)], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGRE))], HK)
            nmo = c3.st("syl", [hk, p.st("kinmo", [], "( %s -> %s = %s )" % (HK, KI(As, W(SV, FV, "T")), KI(As, W(SV, FV, "U"))))], "%s = %s" % (KI(As, W(SV, FV, "T")), KI(As, W(SV, FV, "U"))))
            assert KIl(As, FV, SV, "T") == KI(As, W(SV, FV, "T"))
            t2 = c3.st("eleqtrd", [c3.st("eleqtrd", [ty, dc], "( %s ` %s ) e. %s" % (VIBt, SV, KI(As, W(SV, FV, "T")))), nmo], "( %s ` %s ) e. %s" % (VIBt, SV, KI(As, W(SV, FV, "U"))))
            return c3.st("eqeltrd", [v1, t2], EB(Is, As, SV, FV))
        return ral_intro(p, c2, "f", FV, D2, lambda f_: EB(Is, As, SV, f_), pf)
    ENT = "A. s e. %s A. f e. %s %s" % (D1, D2, EB(Is, As, "s", "f"))
    ent = ral_intro(p, c, "s", SV, D1, lambda s_: "A. f e. %s %s" % (D2, EB(Is, As, s_, "f")), ps)
    X1 = "{ <. %s , <. L , %s >. >. }" % (Is, As)
    ENTX = "<. p , <. q , r >. >."
    GL = lambda pv, rv: "A. s e. %s A. f e. %s %s" % (D1, D2, EB(pv, rv, "s", "f"))
    cq = Ctx(p, (c.t, ("p e. _om", "q e. _om", "r e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. %s" % (ENTX, X1)))
    ee = ci.st("syl", [ci.get("%s e. %s" % (ENTX, X1)), p.st("elsni", [], "( %s e. %s -> %s = <. %s , <. L , %s >. >. )" % (ENTX, X1, ENTX, Is, As))], "%s = <. %s , <. L , %s >. >." % (ENTX, Is, As))
    eqs = K20.ent_eq(p, ci, ee, ["p", "q", "r"], [Is, "L", As])
    gg = K20.subst_goal(p, ci, up(p, ent, ENT, [c.H, cq.H, ci.H]), GL, ["p", "r"], [Is, As], [eqs[0], eqs[2]])
    inv = p.st("ralrimivvva", [p.st("ex", [gg], "( %s -> ( %s e. %s -> %s ) )" % (cq.H, ENTX, X1, GL("p", "r")))], "( %s -> A. p e. _om A. q e. _om A. r e. KEx ( %s e. %s -> %s ) )" % (c.H, ENTX, X1, GL("p", "r")))
    xV = c.st("a1i", [p.st("snex", [], "%s e. _V" % X1)], "%s e. _V" % X1)
    HX = "( ( U KMod E /\\ %s e. _V ) /\\ A. p e. _om A. q e. _om A. r e. KEx ( %s e. %s -> %s ) )" % (X1, ENTX, X1, GL("p", "r"))
    c.st("syl", [c.st("jca", [c.st("jca", [km, xV], "( U KMod E /\\ %s e. _V )" % X1), inv], HX), p.st("kmodx1", [], "( %s -> %s )" % (HX, KUMOD))], KUMOD)
    p.done()


if __name__ == "__main__":
    gen_k1osort()
    gen_kutmod()
    gen_kumod()
    open("k35b.msrc", "w").write("\n".join(kh.L) + "\n")
