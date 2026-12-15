#!/usr/bin/env python3
"""v2 (k93, eleventh part): konto2w, the induction step of ` KTw ` 's onto
direction (k69d's ` konto2 ` with a case split on the former being in ` K ` ).
A value ` u ` of the template of an auxiliary former ` x ` outside ` N ` ,
whose values of smaller rank have preimages, has one.  The template's value
is the recorded former's ( ` kfldins ` at depth ` (/) ` ).  Without a Step 4b
container ( ` x ` not in ` K ` ): v1's argument ( ` kfsel ` , ` MSURJ ` ),
` konto1a ` at the covering constructor, the preimages of the recorded
value's fields by rank ( ` ktuelrk ` ).  With one: the value is a coherent
tree of the container ( ` kstcob ` ), and induction over the coherent trees
( ` kcoind ` ) shows that every coherent tree of rank at most ` u ` 's has a
preimage: at a tree ` ( a LWm F ) ` , ` MSURJ ` covers ` a ` 's constructor,
` kontob2 ` gives the preimage from the children's (of rank at most the
tree's, ` krkch ` ) and the label's values' (of rank below the tree's,
` krklab ` ).  The block-level hypotheses: ` ktwin ` 's, ` MINJ ` , ` MSURJ ` ,
no parameters and no indices, the constructor facts of ` kontreea ` /
` kontreeb ` and ` SR1 ` for each auxiliary constructor of a former in ` K ` ,
and the nested data of each auxiliary former, split by ` K ` .  konihw: the
induction hypothesis below a smaller rank.  Writes k93k.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import up, rw, eq_sub
from k13c import rsp_at, ral_intro
from k41h import Os
from k42d import Mm, D2, RPJ, fJ
from k42n import PJm
from k40a import TGK
from k40c import G3 as G3A, g3_at
from k57a import leaves_of
from k63a import D1, D3
from k64b import RB
from k64c import KFLDINS_H, KFLDINS_C
from k65b import QQ, DVA
from k65c import SPdE, fO, PRd
from k60a import KFSEL_H, KFSEL
from k66b import COt, RF, KIC, nest, SUBm, SDIm
from k67c import MINJ
from k68b import VNP
from k69a import VNI
from k69d import SUBe, FL, TPe, EXm, MSURJ, EU, YC, XE, CV, QV, MV, _EXJ, MB, EXQ
import k92b
from k92g import KSTCOB_H, KSTCOB
from k92j import Wv
from k92l import KTWIN_H, NLC, NLA, NLB, NALLC, NALLA, NALLB, SUBmB, Bw
from k92j import HE, KCOCL
from k24b import KLBEL_H, LBX as LBX24, Mm as Mm24
from k93b import PRE, PRB, PRQ, XTQ
from k93e import KONTO1A_H, KONTO1A_C
from k93i import KONTOB2_H, KONTOB2_C, SR1E, GF, PRG, IHA
from k93i import LBE
del kh.L[:]

KTW = k92b.KTW
SUBeB = lambda e: dict(SUBe(e), **{Wv: "( %s ` %s )" % (Bw, e)})
FLC = [l for l in FL if l in NLC]
FLA = [l for l in FL if l in NLA]
FLB = [l for l in leaves_of(HE) if l in NLB]
assert len(FLC) + len(FLA) == len(FL)
FALLC = lambda l: "A. e e. dom ( 1st ` D ) ( -. e e. N -> %s )" % l
FALLA = lambda l: "A. e e. dom ( 1st ` D ) ( ( -. e e. N /\\ -. e e. K ) -> %s )" % l
FALLB = lambda l: "A. e e. dom ( 1st ` D ) ( ( -. e e. N /\\ e e. K ) -> %s )" % l
FALL2 = [FALLC(tinst(l, SUBe("e"))) for l in FLC] + [FALLC(TPe("e"))] + [FALLA(tinst(l, SUBe("e"))) for l in FLA] + [FALLB(tinst(l, SUBeB("e"))) for l in FLB]
SUBmH = lambda m: dict(SUBm(m), H="( %s ` %s )" % (Bw, Os(m)))
SR1B = lambda m: "( ( -. %s e. N /\\ %s e. K ) -> %s )" % (Os(m), Os(m), tinst(SR1E, SUBmH(m)))
SR1ALL = "A. m e. %s %s" % (Mm, SR1B("m"))
EXm2 = list(EXm) + [SR1ALL]
KONTOW_H = (KTWIN_H, ((MINJ, MSURJ), (VNI, VNP)), (nest(EXm2), nest(FALL2)))
HT = set(tstr(KONTOW_H).split())
assert not HT & set([EU, YC, XE, CV, QV, MV])
IHU = lambda u: "A. %s ( ( rank ` %s ) e. ( rank ` %s ) -> %s )" % (YC, YC, u, PRE(YC))
KONTO2W_H = (KONTOW_H, IHU(EU))
KONIHW_H = ("A. %s ( ( rank ` %s ) e. A -> %s )" % (YC, YC, PRE(YC)), "B C_ A")
KONIHW_C = "A. y ( ( rank ` y ) e. B -> %s )" % PRE("y")
KONTOW_C = "A. %s %s" % (EU, PRE(EU))
assert not set(["A", "B"]) & set(PRE("y").split())


def gen_konihw():
    p = P("konihw", "v2, ` KTw ` onto: the induction hypothesis for the values of rank below ` A ` gives it below ` B C_ A ` .")
    c = Ctx(p, KONIHW_H)
    g = c.get
    cb = p.st("cbvalvw", [p.st("!cong", [], "( %s = y -> ( ( ( rank ` %s ) e. A -> %s ) <-> ( ( rank ` y ) e. A -> %s ) ) )" % (YC, YC, PRE(YC), PRE("y")))],
              "( %s <-> A. y ( ( rank ` y ) e. A -> %s ) )" % (KONIHW_H[0], PRE("y")))
    ia = c.st("sylib", [g(KONIHW_H[0]), cb], "A. y ( ( rank ` y ) e. A -> %s )" % PRE("y"))
    ss = p.st("alrimiv", [p.st("ssel", [], "( B C_ A -> ( ( rank ` y ) e. B -> ( rank ` y ) e. A ) )")], "( B C_ A -> A. y ( ( rank ` y ) e. B -> ( rank ` y ) e. A ) )")
    sa = c.st("syl", [g("B C_ A"), ss], "A. y ( ( rank ` y ) e. B -> ( rank ` y ) e. A )")
    c.st("syl2anc", [sa, ia, p.st("alsyl", [], "( ( A. y ( ( rank ` y ) e. B -> ( rank ` y ) e. A ) /\\ A. y ( ( rank ` y ) e. A -> %s ) ) -> %s )" % (PRE("y"), KONIHW_C))], KONIHW_C)
    p.done()


def fresh(n, *ss):
    used = set()
    for s_ in ss:
        used |= set(s_.split())
    out = [v for v in ("k1", "g1", "w1", "v1", "y1", "i1", "t1", "q1", "r1", "s1", "p1", "m1", "e1", "d1", "h1", "j1", "l1", "n1", "f1", "x1", "z1", "u0", "v0", "w0", "x0", "y0") if v not in used]
    return out[:n]


def gen_konto2w():
    p = P("konto2w", "v2, ` KTw ` onto, the induction step: a value of an auxiliary former's template whose smaller-rank values have preimages has one.")
    c = Ctx(p, KONTO2W_H)
    g = c.get
    sS, sU, sZ = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2)
    c2 = Ctx(p, (c.t, "%s e. dom ( 1st ` D )" % XE))
    c3 = Ctx(p, (c2.t, ("-. %s e. N" % XE, "%s e. %s" % (EU, KIC(XE)))))
    ch3 = [c.H, c2.H, c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    xD = up(p, c2.get("%s e. dom ( 1st ` D )" % XE), "%s e. dom ( 1st ` D )" % XE, [c2.H, c3.H])
    nX, uK = c3.get("-. %s e. N" % XE), c3.get("%s e. %s" % (EU, KIC(XE)))
    ANTS = {"C": lambda e: "-. %s e. N" % e, "A": lambda e: "( -. %s e. N /\\ -. %s e. K )" % (e, e), "B": lambda e: "( -. %s e. N /\\ %s e. K )" % (e, e)}
    FAS = {"C": FALLC, "A": FALLA, "B": FALLB}

    def fe_at(cx, chain, lp, kind, ant_lab):
        """( cx.H -> lp at XE ) from the former-level hypothesis of the kind ( chain from c.H to cx.H , through c3 )"""
        body = lambda e: "( %s -> %s )" % (ANTS[kind](e), tsub(lp, {"e": e}))
        FA = FAS[kind](lp)
        assert FA == "A. e e. dom ( 1st ` D ) %s" % body("e")
        r = rsp_at(p, cx, "e", XE, "dom ( 1st ` D )", body, up(p, g(FA), FA, chain), up(p, xD, "%s e. dom ( 1st ` D )" % XE, chain[2:]))
        lx = tsub(lp, {"e": XE})
        return lx, cx.st("mpd", [ant_lab, r], lx)
    fe = {}
    for lp in [tinst(l, SUBe("e")) for l in FLC] + [TPe("e")]:
        lx, lab = fe_at(c3, ch3, lp, "C", nX)
        fe[lx] = lab
    SE = SUBe(XE)
    Ee, Ie, Ae, Le = SE["E"], SE["I"], SE["A"], SE["L"]
    QQe, SPe = tinst(QQ, SE), tinst(SPdE, SE)
    # the template's value is the recorded former's ( v1 )
    SHZ = "A. w e. _om ( Z ` ( (/) +o w ) ) = ( Z ` w )"
    sv = [v for v in ("t0", "z'", "l'", "p'", "r'", "q'") if v not in set(c3.H.split())][0]

    def ps(cs):
        return cs.st("fveq2d", [cs.st("syl", [cs.get("%s e. _om" % sv), p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (sv, sv, sv))], "( (/) +o %s ) = %s" % (sv, sv))],
                     "( Z ` ( (/) +o %s ) ) = ( Z ` %s )" % (sv, sv))
    shz = ral_intro(p, c3, "w", sv, "_om", lambda w: "( Z ` ( (/) +o %s ) ) = ( Z ` %s )" % (w, w), ps)
    mT = {"A": "( C ` %s )" % XE, "B": SPe, "D": Ae, "Y": Ie, "K": "(/)", "S": "S", "X": "Z", "U": "U", "Z": "Z"}
    facts = dict(fe)
    facts.update({"(/) e. _om": c3.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), SHZ: shz})
    miss = kasm.missing(c3, tinst(KFLDINS_H, mT), facts)
    assert not miss, [m_[:200] for m_ in miss]
    tv = kasm.apply(p, c3, "kfldins", tinst(KFLDINS_H, mT), tinst(KFLDINS_C, mT), facts)
    RB0 = RB("Z", "(/)", QQe)
    assert tinst(KFLDINS_C, mT) == "%s = ( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (KIC(XE), SPe, Le, RB0)
    dvl = c3.st("syl2anc", [fe["%s e. KEx" % Ae], c3.st("3jca", [L3(sS, "S e. %s" % D1), L3(sZ, "Z e. %s" % D2), L3(sU, "U e. %s" % D3)], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)),
                            p.st("kilw", [], "( ( %s e. KEx /\\ ( S e. %s /\\ Z e. %s /\\ U e. %s ) ) -> %s e. LW )" % (Ae, D1, D2, D3, tinst(DVA, SE)))], "%s e. LW" % tinst(DVA, SE))
    qd = c3.st("syl2anc", [L3(sZ, "Z e. %s" % D2), dvl, p.st("kconscl", [], "( ( Z e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, tinst(DVA, SE), QQe, D2))], "%s e. %s" % (QQe, D2))
    rb0 = c3.st("syl", [qd, p.st("krb0", [], "( %s e. %s -> %s = %s )" % (QQe, D2, RB0, QQe))], "%s = %s" % (RB0, QQe))
    KISe = "( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (SPe, Le, QQe)
    kk = c3.st("eqtrd", [tv, c3.st("syl", [rb0, p.st("!cong", [], "( %s = %s -> ( ( KI ` %s ) ` <. %s , <. %s , U >. >. ) = %s )" % (RB0, QQe, SPe, Le, RB0, KISe))],
                                   "( ( KI ` %s ) ` <. %s , <. %s , U >. >. ) = %s" % (SPe, Le, RB0, KISe))], "%s = %s" % (KIC(XE), KISe))
    uI = c3.st("eleqtrd", [uK, kk], "%s e. %s" % (EU, KISe))
    BD = lambda t, a_, b_: "( %s = %s /\\ %s = %s )" % (RF(t), a_, KTW(t), b_)
    EXv = "E. v e. %s %s" % (COt, BD("v", XE, EU))
    MS = lambda e: "A. c' e. dom ( 2nd ` ( 2nd ` ( 2nd ` ( W ` %s ) ) ) ) E. m e. %s ( %s = %s /\\ ( M ` m ) = c' )" % (e, Mm, Os("m"), e)
    EM = lambda cc, m: "( %s = %s /\\ ( M ` %s ) = %s )" % (Os(m), XE, m, cc)
    ordu = p.st("ax-mp", [p.st("rankon", [], "( rank ` %s ) e. On" % EU), p.st("eloni", [], "( ( rank ` %s ) e. On -> Ord ( rank ` %s ) )" % (EU, EU))], "Ord ( rank ` %s )" % EU)
    k0 = fresh(1, c3.H, PRQ, KONTO1A_C, KONTOB2_C)[0]

    def m_facts(cx, chain, mv, mM, nO, inK):
        """the constructor facts at mv from the block-level hypotheses: NLC , NLA / NLB , EXTRA 's , the equalities;
        inK : None for a former outside K ( with ( cx.H -> -. Os ( mv ) e. K ) given as nK ) , else ( cx.H -> Os ( mv ) e. K )"""
        out = {}
        for l in NLC:
            r = rsp_at(p, cx, "m", mv, Mm, lambda m, l=l: "( -. %s e. N -> %s )" % (Os(m), tinst(l, SUBm(m))), up(p, g(NALLC(l)), NALLC(l), chain), mM)
            out[tinst(l, SUBm(mv))] = cx.st("mpd", [nO, r], tinst(l, SUBm(mv)))
        kind, lab = inK
        both = cx.st("jca", [nO, lab], "( -. %s e. N /\\ %s%s e. K )" % (Os(mv), "" if kind == "B" else "-. ", Os(mv)))
        for l in (NLB if kind == "B" else NLA):
            if kind == "B":
                FA, SB = NALLB(l), SUBmB
                bd = lambda m, l=l: "( ( -. %s e. N /\\ %s e. K ) -> %s )" % (Os(m), Os(m), tinst(l, SUBmB(m)))
            else:
                FA, SB = NALLA(l), SUBm
                bd = lambda m, l=l: "( ( -. %s e. N /\\ -. %s e. K ) -> %s )" % (Os(m), Os(m), tinst(l, SUBm(m)))
            r = rsp_at(p, cx, "m", mv, Mm, bd, up(p, g(FA), FA, chain), mM)
            out[tinst(l, SB(mv))] = cx.st("mpd", [both, r], tinst(l, SB(mv)))
        if kind == "B":
            r = rsp_at(p, cx, "m", mv, Mm, SR1B, up(p, g(SR1ALL), SR1ALL, chain), mM)
            out[tinst(SR1E, SUBmH(mv))] = cx.st("mpd", [both, r], tinst(SR1E, SUBmH(mv)))
        for l in _EXJ:
            li = tinst(l, {"J": mv})
            r = rsp_at(p, cx, MB, mv, Mm, lambda m, l=l: "( -. %s e. N -> %s )" % (Os(m), tinst(l, {"J": m})), up(p, g(EXQ(l)), EXQ(l), chain), mM)
            out[li] = cx.st("mpd", [nO, r], li)
        for e_ in ("%s = %s" % (SDIm(mv), SDIm(mv)), "( M ` %s ) = ( M ` %s )" % (mv, mv)):
            out[e_] = cx.st("a1i", [p.st("eqid", [], e_)], e_)
        out["( W ` %s ) e. _V" % Os(mv)] = cx.st("a1i", [p.st("fvex", [], "( W ` %s ) e. _V" % Os(mv))], "( W ` %s ) e. _V" % Os(mv))
        out["%s e. %s" % (mv, Mm)] = mM
        out["-. %s e. N" % Os(mv)] = nO
        out["%s%s e. K" % ("" if kind == "B" else "-. ", Os(mv))] = lab
        return out

    # ---------------------------------------------------------------- not in K : v1's argument
    ca = Ctx(p, (c3.t, "-. %s e. K" % XE))
    cha = ch3 + [ca.H]
    nK = ca.get("-. %s e. K" % XE)
    nXa = ca.get("-. %s e. N" % XE)
    fa = dict((k_, up(p, v_, k_, [c3.H, ca.H])) for k_, v_ in fe.items())
    for l in FLA:
        lx, lab = fe_at(ca, cha, tinst(l, SUBe("e")), "A", ca.st("jca", [nXa, nK], "( -. %s e. N /\\ -. %s e. K )" % (XE, XE)))
        fa[lx] = lab
    mE_ = {"S": Le, "T": "U", "U": "U", "D": Ee, "Q": QQe, "X": EU}
    fs = dict(fa)
    fs["%s e. %s" % (EU, KISe)] = up(p, uI, "%s e. %s" % (EU, KISe), [c3.H, ca.H])
    fs["%s e. _V" % Ee] = ca.st("a1i", [p.st("fvex", [], "%s e. _V" % Ee)], "%s e. _V" % Ee)
    KSH = tinst(KFSEL_H, mE_)
    miss = kasm.missing(ca, KSH, fs)
    assert not miss, [m_[:200] for m_ in miss]
    KS = tinst(KFSEL, mE_)
    ks = kasm.apply(p, ca, "kfsel", KSH, KS, fs)
    DOMc = "dom ( 2nd ` ( 2nd ` ( 2nd ` %s ) ) )" % Ee
    XQ = lambda cc: tinst("( ( KXt ` ( ( KBd ` ( 1st ` ( 2nd ` ( ( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) ` c' ) ) ) ) ` ( 1st ` ( 1st ` ( 2nd ` D ) ) ) ) ) ` <. ( 2nd ` ( 2nd ` ( ( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) ` c' ) ) ) , <. S , <. Q , T >. >. >. )",
                          {"S": Le, "T": "U", "D": Ee, "Q": QQe, "c'": cc})
    fC = lambda cc: "( 2nd ` ( 2nd ` ( ( 2nd ` ( 2nd ` ( 2nd ` %s ) ) ) ` %s ) ) )" % (Ee, cc)
    PRe = tinst(PRd, SE)
    VAL = lambda cc, q: "if ( %s , (/) , <. %s , ( %s KTu %s ) >. )" % (PRe, cc, q, fC(cc))
    assert KS == "E. c' e. %s E. q e. %s %s = %s" % (DOMc, XQ("c'"), EU, VAL("c'", "q"))
    r1 = p.st("cbvrexvw", [p.st("!cong", [], "( q = %s -> ( %s = %s <-> %s = %s ) )" % (QV, EU, VAL("c'", "q"), EU, VAL("c'", QV)))],
              "( E. q e. %s %s = %s <-> E. %s e. %s %s = %s )" % (XQ("c'"), EU, VAL("c'", "q"), QV, XQ("c'"), EU, VAL("c'", QV)))
    INN = lambda cc: "E. %s e. %s %s = %s" % (QV, XQ(cc), EU, VAL(cc, QV))
    r2 = p.st("cbvrexvw", [p.st("!cong", [], "( c' = %s -> ( %s <-> %s ) )" % (CV, INN("c'"), INN(CV)))], "( E. c' e. %s %s <-> E. %s e. %s %s )" % (DOMc, INN("c'"), CV, DOMc, INN(CV)))
    ks1 = ca.st("sylib", [ks, p.st("rexbii", [r1], "( %s <-> E. c' e. %s %s )" % (KS, DOMc, INN("c'")))], "E. c' e. %s %s" % (DOMc, INN("c'")))
    ks2 = ca.st("sylib", [ks1, r2], "E. %s e. %s %s" % (CV, DOMc, INN(CV)))
    c4 = Ctx(p, (ca.t, ("%s e. %s" % (CV, DOMc), "%s e. %s" % (QV, XQ(CV)))))
    c5 = Ctx(p, (c4.t, "%s = %s" % (EU, VAL(CV, QV))))
    ch5 = cha + [c4.H, c5.H]
    L5 = lambda lab, st: up(p, lab, st, ch5)
    La5 = lambda lab, st: up(p, lab, st, [ca.H, c4.H, c5.H])
    cD = up(p, c4.get("%s e. %s" % (CV, DOMc)), "%s e. %s" % (CV, DOMc), [c4.H, c5.H])
    qX = up(p, c4.get("%s e. %s" % (QV, XQ(CV))), "%s e. %s" % (QV, XQ(CV)), [c4.H, c5.H])
    UV = "<. %s , ( %s KTu %s ) >." % (CV, QV, fC(CV))
    uv = c5.st("eqtrd", [c5.get("%s = %s" % (EU, VAL(CV, QV))), c5.st("iffalsed", [La5(fa["-. %s" % PRe], "-. %s" % PRe)], "%s = %s" % (VAL(CV, QV), UV))], "%s = %s" % (EU, UV))
    ms = c5.st("mpd", [c5.get("-. %s e. N" % XE), rsp_at(p, c5, "e", XE, "dom ( 1st ` D )", lambda e: "( -. %s e. N -> %s )" % (e, MS(e)), L5(g(MSURJ), MSURJ), up(p, xD, "%s e. dom ( 1st ` D )" % XE, [c3.H, ca.H, c4.H, c5.H]))], MS(XE))
    mc = rsp_at(p, c5, "c'", CV, DOMc, lambda cc: "E. m e. %s %s" % (Mm, EM(cc, "m")), ms, cD)
    mc2 = c5.st("sylib", [mc, p.st("cbvrexvw", [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (MV, EM(CV, "m"), EM(CV, MV)))], "( E. m e. %s %s <-> E. %s e. %s %s )" % (Mm, EM(CV, "m"), MV, Mm, EM(CV, MV)))],
                "E. %s e. %s %s" % (MV, Mm, EM(CV, MV)))
    c6 = Ctx(p, (c5.t, "%s e. %s" % (MV, Mm)))
    c7 = Ctx(p, (c6.t, EM(CV, MV)))
    ch7 = ch5 + [c6.H, c7.H]
    L7 = lambda lab, st: up(p, lab, st, ch7)
    L57 = lambda lab, st: up(p, lab, st, [c5.H, c6.H, c7.H])
    mM = up(p, c6.get("%s e. %s" % (MV, Mm)), "%s e. %s" % (MV, Mm), [c6.H, c7.H])
    em = c7.get(EM(CV, MV))
    oe = c7.st("simpld", [em], "%s = %s" % (Os(MV), XE))
    mc_ = c7.st("simprd", [em], "( M ` %s ) = %s" % (MV, CV))
    nO = c7.st("mtbird", [c7.get("-. %s e. N" % XE), c7.st("eleq1d", [oe], "( %s e. N <-> %s e. N )" % (Os(MV), XE))], "-. %s e. N" % Os(MV))
    nKm = c7.st("mtbird", [up(p, nK, "-. %s e. K" % XE, [ca.H, c4.H, c5.H, c6.H, c7.H]), c7.st("eleq1d", [oe], "( %s e. K <-> %s e. K )" % (Os(MV), XE))], "-. %s e. K" % Os(MV))
    MAP = dict(SUBm(MV), X=QV)
    K1H = tinst(KONTO1A_H, MAP)
    f1 = m_facts(c7, ch7, MV, mM, nO, ("A", nKm))
    XQm = tinst("X e. %s" % XTQ, MAP)
    s0 = "%s e. %s" % (QV, XQ(CV))
    q1, Q1 = rw(p, c7, L57(qX, s0), s0, c7.st("eqcomd", [mc_], "%s = ( M ` %s )" % (CV, MV)), CV, "( M ` %s )" % MV)
    q2, Q2 = rw(p, c7, q1, Q1, c7.st("eqcomd", [oe], "%s = %s" % (XE, Os(MV))), XE, Os(MV))
    fOm = tinst(fO, SUBm(MV))
    fJm = tinst(fJ, {"J": MV})
    q3, Q3 = rw(p, c7, q2, Q2, f1["%s = %s" % (fOm, fJm)], fOm, fJm)
    assert Q3 == XQm, (Q3[:300], XQm[:300])
    f1[XQm] = q3
    # the value's rank, above the fields' values
    uv7 = L57(uv, "%s = %s" % (EU, UV))
    TUm = "( %s KTu %s )" % (QV, fJm)
    fCm = fC("( M ` %s )" % MV)
    ef1 = c7.st("syl", [c7.st("eqcomd", [mc_], "%s = ( M ` %s )" % (CV, MV)), p.st("!cong", [], "( %s = ( M ` %s ) -> %s = %s )" % (CV, MV, fC(CV), fCm))], "%s = %s" % (fC(CV), fCm))
    ef2 = c7.st("syl", [c7.st("eqcomd", [oe], "%s = %s" % (XE, Os(MV))), p.st("!cong", [], "( %s = %s -> %s = %s )" % (XE, Os(MV), fCm, fOm))], "%s = %s" % (fCm, fOm))
    feq = c7.st("eqtrd", [c7.st("eqtrd", [ef1, ef2], "%s = %s" % (fC(CV), fOm)), f1["%s = %s" % (fOm, fJm)]], "%s = %s" % (fC(CV), fJm))
    TUc = "( %s KTu %s )" % (QV, fC(CV))
    tue = c7.st("oveq2d", [feq], "%s = %s" % (TUc, TUm))
    ro = p.st("rankopel2", [p.st("vex", [], "%s e. _V" % CV), p.st("ovex", [], "%s e. _V" % TUc)], "( rank ` %s ) e. ( rank ` %s )" % (TUc, UV))
    RKU = "( rank ` %s ) e. ( rank ` %s )" % (TUm, EU)
    rk1 = c7.st("eqeltrd", [c7.st("fveq2d", [c7.st("eqcomd", [tue], "%s = %s" % (TUm, TUc))], "( rank ` %s ) = ( rank ` %s )" % (TUm, TUc)), c7.st("a1i", [ro], "( rank ` %s ) e. ( rank ` %s )" % (TUc, UV))],
                    "( rank ` %s ) e. ( rank ` %s )" % (TUm, UV))
    rku = c7.st("eleqtrrd", [rk1, c7.st("fveq2d", [uv7], "( rank ` %s ) = ( rank ` %s )" % (EU, UV))], RKU)
    # the preimages at the recursive fields , by rank
    fOJm = g3_at(p, c7, MV, mM, L7(g(G3A), G3A))[0]
    RPJm = tinst(RPJ, {"J": MV})
    PRBm = lambda k: tinst(PRB(k), MAP)
    TGF = "A. k e. %s %s e. dom ( 1st ` D )" % (RPJ, TGK("D", "J", "k"))
    tgm = rsp_at(p, c7, "m", MV, Mm, lambda m: tinst(TGF, {"J": m}), L7(g(PJm(TGF)), PJm(TGF)), mM)
    rpm = c7.st("syl2anc", [L7(g("D e. _V"), "D e. _V"), c7.st("a1i", [p.st("vex", [], "%s e. _V" % MV)], "%s e. _V" % MV),
                            p.st("kmrpss", [], "( ( D e. _V /\\ %s e. _V ) -> %s C_ %s )" % (MV, RPJm, fJm))], "%s C_ %s" % (RPJm, fJm))

    def pkm(ck):
        chk = ch7 + [ck.H]
        Lk = lambda lab, st: up(p, lab, st, [c7.H, ck.H])
        kR = ck.get("%s e. %s" % (k0, RPJm))
        kF = ck.st("sseldd", [Lk(rpm, "%s C_ %s" % (RPJm, fJm)), kR], "%s e. %s" % (k0, fJm))
        I = "( KSb ` <. %s , suc %s >. )" % (fJm, k0)
        iF = ck.st("simpld", [ck.st("syl2anc", [Lk(fOJm, "%s e. _om" % fJm), kF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fJm, k0, fJm, I, fJm, fJm, I, k0))],
                                          "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (I, fJm, fJm, I, k0))], "%s e. %s" % (I, fJm))
        QI = "( %s ` %s )" % (QV, I)
        RKT = "( rank ` %s ) e. ( rank ` %s )" % (QI, TUm)
        r_1 = ck.st("syl21anc", [ck.st("a1i", [p.st("vex", [], "%s e. _V" % QV)], "%s e. _V" % QV), Lk(fOJm, "%s e. _om" % fJm), iF,
                                 p.st("ktuelrk", [], "( ( ( %s e. _V /\\ %s e. _om ) /\\ %s e. %s ) -> %s )" % (QV, fJm, I, fJm, RKT))], RKT)
        RKE = "( rank ` %s ) e. ( rank ` %s )" % (QI, EU)
        r_2 = ck.st("sylc", [ck.st("a1i", [ordu], "Ord ( rank ` %s )" % EU), ck.st("jca", [r_1, Lk(rku, RKU)], "( %s /\\ %s )" % (RKT, RKU)),
                             p.st("ordtr1", [], "( Ord ( rank ` %s ) -> ( ( %s /\\ %s ) -> %s ) )" % (EU, RKT, RKU, RKE))], RKE)
        IHB = lambda y: "( ( rank ` %s ) e. ( rank ` %s ) -> %s )" % (y, EU, PRE(y))
        ih = ck.st("mpd", [r_2, ck.st("syl", [up(p, g(IHU(EU)), IHU(EU), chk), p.st("spcv", [p.st("fvex", [], "%s e. _V" % QI), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (YC, QI, IHB(YC), IHB(QI)))],
                                                                                  "( %s -> %s )" % (IHU(EU), IHB(QI)))], IHB(QI))], PRE(QI))
        TGk = TGK("D", MV, k0)
        PB = lambda x: "( ( -. %s e. N /\\ %s e. %s ) -> E. v e. %s ( %s = %s /\\ %s = %s ) )" % (x, QI, KIC(x), COt, RF("v"), x, KTW("v"), QI)
        assert PRE(QI) == "A. x e. dom ( 1st ` D ) %s" % PB("x") and PB(TGk) == PRBm(k0)
        tgD = rsp_at(p, ck, "k", k0, RPJm, lambda k: "%s e. dom ( 1st ` D )" % TGK("D", MV, k), Lk(tgm, tinst(TGF, {"J": MV})), kR)
        return rsp_at(p, ck, "x", TGk, "dom ( 1st ` D )", PB, ih, tgD)
    PRQm = tinst(PRQ, MAP)
    f1[PRQm] = ral_intro(p, c7, "k", k0, RPJm, PRBm, pkm)
    assert PRQm == "A. k e. %s %s" % (RPJm, PRBm("k"))
    miss = kasm.missing(c7, K1H, f1)
    assert not miss, [m_[:200] for m_ in miss]
    K1C = tinst(KONTO1A_C, MAP)
    kt1 = kasm.apply(p, c7, "konto1a", K1H, K1C, f1)
    V1 = "<. ( M ` %s ) , ( %s KTu %s ) >." % (MV, QV, fOm)
    assert K1C == "E. t e. %s %s" % (COt, BD("t", Os(MV), V1))
    v1a, V1a = eq_sub(p, c7, mc_, "( M ` %s )" % MV, CV, V1)
    v1b, V1b = eq_sub(p, c7, oe, Os(MV), XE, V1a)
    assert V1b == UV
    veq = c7.st("eqtr4d", [c7.st("eqtrd", [v1a, v1b], "%s = %s" % (V1, UV)), uv7], "%s = %s" % (V1, EU))
    k2, K2 = rw(p, c7, kt1, K1C, veq, V1, EU)
    k3, K3 = rw(p, c7, k2, K2, oe, Os(MV), XE)
    assert K3 == "E. t e. %s %s" % (COt, BD("t", XE, EU))
    k4 = c7.st("sylib", [k3, p.st("cbvrexvw", [p.st("!cong", [], "( t = v -> ( %s <-> %s ) )" % (BD("t", XE, EU), BD("v", XE, EU)))], "( %s <-> %s )" % (K3, EXv))], EXv)
    r6 = p.st("rexlimdva", [p.st("ex", [k4], "( %s -> ( %s -> %s ) )" % (c6.H, EM(CV, MV), EXv))], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c5.H, MV, Mm, EM(CV, MV), EXv))
    e5 = c5.st("mpd", [mc2, r6], EXv)
    r4 = p.st("rexlimdvva", [p.st("ex", [e5], "( %s -> ( %s = %s -> %s ) )" % (c4.H, EU, VAL(CV, QV), EXv))], "( %s -> ( %s -> %s ) )" % (ca.H, "E. %s e. %s %s" % (CV, DOMc, INN(CV)), EXv))
    eA = ca.st("mpd", [ks2, r4], EXv)
    eB = case_k(p, c, c3, ch3, fe_at, fe, SE, qd, uI, KISe, EXv, BD, MS, EM, m_facts, ordu)
    e3 = p.st("pm2.61dan", [eB, eA], "( %s -> %s )" % (c3.H, EXv))
    PB = lambda x: "( ( -. %s e. N /\\ %s e. %s ) -> E. v e. %s %s )" % (x, EU, KIC(x), COt, BD("v", x, EU))
    im = p.st("ex", [e3], "( %s -> %s )" % (c2.H, PB(XE)))
    ral = p.st("ralrimiva", [im], "( %s -> A. %s e. dom ( 1st ` D ) %s )" % (c.H, XE, PB(XE)))
    assert PRE(EU) == "A. x e. dom ( 1st ` D ) %s" % PB("x")
    c.st("sylib", [ral, p.st("cbvralvw", [p.st("!cong", [], "( %s = x -> ( %s <-> %s ) )" % (XE, PB(XE), PB("x")))], "( A. %s e. dom ( 1st ` D ) %s <-> %s )" % (XE, PB(XE), PRE(EU)))], PRE(EU))
    p.done()


def case_k(p, c, c3, ch3, fe_at, fe, SE, qd, uI, KISe, EXv, BD, MS, EM, m_facts, ordu):
    """the former in K: ( ( c3.H /\\ XE e. K ) -> EXv ), by induction over the container's coherent trees"""
    g = c.get
    cb = Ctx(p, (c3.t, "%s e. K" % XE))
    chb = ch3 + [cb.H]
    xK = cb.get("%s e. K" % XE)
    nXb = up(p, c3.get("-. %s e. N" % XE), "-. %s e. N" % XE, [c3.H, cb.H])
    Ee, Le = SE["E"], SE["L"]
    QQe = tinst(QQ, SE)
    Be = "( %s ` %s )" % (Bw, XE)
    fb = dict((k_, up(p, v_, k_, [c3.H, cb.H])) for k_, v_ in fe.items())
    both = cb.st("jca", [nXb, xK], "( -. %s e. N /\\ %s e. K )" % (XE, XE))
    for l in FLB:
        lx, lab = fe_at(cb, chb, tinst(l, SUBeB("e")), "B", both)
        fb[lx] = lab
    qdb = up(p, qd, "%s e. %s" % (QQe, D2), [c3.H, cb.H])
    # the template's value is the container's coherent trees ( kstcob )
    mEx = {"D": Ee, "S": Le, "T": Be, "Q": QQe}
    KSH = tinst(KSTCOB_H, mEx)
    fs = dict(fb)
    eV = cb.st("a1i", [p.st("fvex", [], "%s e. _V" % Ee)], "%s e. _V" % Ee)
    fs["%s e. _V" % Ee] = eV
    fs["%s e. %s" % (QQe, D2)] = qdb
    miss = kasm.missing(cb, KSH, fs)
    assert not miss, [m_[:200] for m_ in miss]
    W3e = "<. %s , <. %s , <. %s , %s >. >. >." % (Ee, Le, Be, QQe)
    COe, LBe, BRe = "( KCo ` %s )" % W3e, "( KLb ` %s )" % W3e, "( KBr ` %s )" % W3e
    KSC = tinst(KSTCOB, mEx)
    assert KSC == "%s = %s" % (KISe, COe), KSC[:300]
    kco = kasm.apply(p, cb, "kstcob", KSH, KSC, fs)
    uC = cb.st("eleqtrd", [up(p, uI, "%s e. %s" % (EU, KISe), [c3.H, cb.H]), kco], "%s e. %s" % (EU, COe))
    lD = fb["%s e. %s" % (Le, D1)]
    bD = fb["%s e. %s" % (Be, D3)]
    SCT = "( %s e. %s /\\ %s e. %s /\\ %s e. _V )" % (Le, D1, Be, D3, Ee)
    sct = cb.st("3jca", [lD, bD, eV], SCT)
    # the class of the trees of rank at most u 's that have a preimage
    A1 = "a"
    assert A1 not in set(cb.H.split())
    G1, W1, B1, F_ = fresh(4, cb.H, COe, KTW("v"), RF("v"), EXv, "g")
    HBt = lambda t: "( ( rank ` %s ) C_ ( rank ` %s ) -> E. v e. %s %s )" % (t, EU, COt, BD("v", XE, t))
    Hs = "{ %s | %s }" % (W1, HBt(W1))

    def hs_iff(cx, t, tV):
        """( cx.H -> ( t e. Hs <-> HBt ( t ) ) ) from the closed tV : |- t e. _V"""
        el = p.st("elabg", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (W1, t, HBt(W1), HBt(t)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (t, t, Hs, HBt(t)))
        return cx.st("a1i", [p.st("ax-mp", [tV, el], "( %s e. %s <-> %s )" % (t, Hs, HBt(t)))], "( %s e. %s <-> %s )" % (t, Hs, HBt(t)))
    BRa = lambda a_: "( %s \" { %s } )" % (BRe, a_)
    LAMg = lambda a_, g_: "LamL y e. %s ( %s ` y )" % (BRa(a_), g_)
    TT = lambda a_, g_: "( %s LWm %s )" % (a_, LAMg(a_, g_))
    KRxL = lambda X: "( KRx ` <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. )" % (Ee, Le, Be, QQe, X)
    KCxL = lambda a_, b_: "( KCx ` <. %s , <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. >. )" % (Ee, Le, Be, QQe, a_, b_)
    RT = lambda t: "U. ( %s \" { (/) } )" % t
    COH = lambda a_, g_: "A. b e. %s %s = %s" % (BRa(a_), KRxL(RT("( %s ` b )" % g_)), KCxL(a_, "b"))
    COHs = "( %s i^i %s )" % (COe, Hs)
    CLb = lambda a_, g_: "( %s -> %s e. %s )" % (COH(a_, g_), TT(a_, g_), COHs)
    CL = "A. a e. %s A. g e. ( %s ^m %s ) %s" % (LBe, COHs, BRa("a"), CLb("a", "g"))
    # the closure: a tree with children in the class is in the class
    ca1 = Ctx(p, (cb.t, ("%s e. %s" % (A1, LBe), "%s e. ( %s ^m %s )" % (G1, COHs, BRa(A1)))))
    cc = Ctx(p, (ca1.t, COH(A1, G1)))
    chc = chb + [ca1.H, cc.H]
    aL = up(p, ca1.get("%s e. %s" % (A1, LBe)), "%s e. %s" % (A1, LBe), [ca1.H, cc.H])
    GM = "%s e. ( %s ^m %s )" % (G1, COHs, BRa(A1))
    gM = up(p, ca1.get(GM), GM, [ca1.H, cc.H])
    coh = cc.get(COH(A1, G1))
    MSS = "( %s ^m %s ) C_ ( %s ^m %s )" % (COHs, BRa(A1), COe, BRa(A1))
    mss = p.st("mp2an", [p.st("fvex", [], "%s e. _V" % COe), p.st("inss1", [], "%s C_ %s" % (COHs, COe)),
                         p.st("mapss", [], "( ( %s e. _V /\\ %s C_ %s ) -> %s )" % (COe, COHs, COe, MSS))], MSS)
    GC = "%s e. ( %s ^m %s )" % (G1, COe, BRa(A1))
    gC = cc.st("sseldd", [cc.st("a1i", [mss], MSS), gM], GC)
    TT1 = TT(A1, G1)
    mC = {"S": Le, "T": Be, "D": Ee, "Z": QQe, "X": A1, "F": G1}
    KCL = tinst(KCOCL, mC)
    ANT = "( %s /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( %s /\\ %s ) )" % (SCT, QQe, D2, A1, LBe, GC, COH(A1, G1))
    assert KCL == "( %s -> %s e. %s )" % (ANT, TT1, COe), KCL[:300]
    tC = cc.st("syl", [cc.st("3jca", [up(p, sct, SCT, [cb.H, ca1.H, cc.H]), cc.st("jca", [up(p, qdb, "%s e. %s" % (QQe, D2), [cb.H, ca1.H, cc.H]), aL], "( %s e. %s /\\ %s e. %s )" % (QQe, D2, A1, LBe)),
                                      cc.st("jca", [gC, coh], "( %s /\\ %s )" % (GC, COH(A1, G1)))], ANT), p.st("kcocl", [], KCL)], "%s e. %s" % (TT1, COe))
    # the tree has a preimage when its rank is at most u 's
    RTU = "( rank ` %s ) C_ ( rank ` %s )" % (TT1, EU)
    cr = Ctx(p, (cc.t, RTU))
    chr_ = chc + [cr.H]
    Lr = lambda lab, st: up(p, lab, st, chr_)
    rtu = cr.get(RTU)
    F1 = LAMg(A1, G1)
    f1v = p.st("mp2an", [p.st("imaex", [p.st("fvex", [], "%s e. _V" % BRe)], "%s e. _V" % BRa(A1)), p.st("rgenw", [p.st("fvex", [], "( %s ` y ) e. _V" % G1)], "A. y e. %s ( %s ` y ) e. _V" % (BRa(A1), G1)),
                         p.st("lamlex", [], "( ( %s e. _V /\\ A. y e. %s ( %s ` y ) e. _V ) -> %s e. _V )" % (BRa(A1), BRa(A1), G1, F1))], "%s e. _V" % F1)
    KL0 = "( rank ` %s ) e. ( rank ` ( %s LWm %s ) )" % (A1, A1, F_)
    KL1 = "( rank ` %s ) e. ( rank ` %s )" % (A1, TT1)
    kl = p.st("vtocl", [f1v, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (F_, F1, KL0, KL1)), p.st("krklab", [], KL0)], KL1)
    ra = cr.st("sseldd", [rtu, cr.st("a1i", [kl], KL1)], "( rank ` %s ) e. ( rank ` %s )" % (A1, EU))
    rass = cr.st("syl2anc", [cr.st("a1i", [ordu], "Ord ( rank ` %s )" % EU), ra, p.st("ordelss", [], "( ( Ord ( rank ` %s ) /\\ ( rank ` %s ) e. ( rank ` %s ) ) -> ( rank ` %s ) C_ ( rank ` %s ) )" % (EU, A1, EU, A1, EU))],
                 "( rank ` %s ) C_ ( rank ` %s )" % (A1, EU))
    mI = {"A": "( rank ` %s )" % EU, "B": "( rank ` %s )" % A1}
    assert tinst(KONIHW_H[0], mI) == IHU(EU)
    iha = kasm.apply(p, cr, "konihw", tinst(KONIHW_H, mI), tinst(KONIHW_C, mI), {IHU(EU): Lr(g(IHU(EU)), IHU(EU)), "( rank ` %s ) C_ ( rank ` %s )" % (A1, EU): rass})
    # the children's preimages , their rank being at most the tree's
    PGx = lambda b: "E. v e. %s %s" % (COt, BD("v", XE, "( %s ` %s )" % (G1, b)))
    gfH = cr.st("syl", [up(p, gM, GM, [cc.H, cr.H]), p.st("elmapi", [], "( %s -> %s : %s --> %s )" % (GM, G1, BRa(A1), COHs))], "%s : %s --> %s" % (G1, BRa(A1), COHs))

    def pb(cbb):
        bB = cbb.get("%s e. %s" % (B1, BRa(A1)))
        GB = "( %s ` %s )" % (G1, B1)
        gH = cbb.st("ffvelcdmd", [up(p, gfH, "%s : %s --> %s" % (G1, BRa(A1), COHs), [cr.H, cbb.H]), bB], "%s e. %s" % (GB, COHs))
        gHs = cbb.st("elin2d", [gH], "%s e. %s" % (GB, Hs))
        hb = cbb.st("mpbid", [gHs, hs_iff(cbb, GB, p.st("fvex", [], "%s e. _V" % GB))], HBt(GB))
        IM0 = "( %s \" { %s } )" % (F_, B1)
        IM1 = "( %s \" { %s } )" % (F1, B1)
        KC0 = "( rank ` %s ) C_ ( rank ` ( %s LWm %s ) )" % (IM0, A1, F_)
        KC1 = "( rank ` %s ) C_ ( rank ` %s )" % (IM1, TT1)
        kc = p.st("vtocl", [f1v, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (F_, F1, KC0, KC1)), p.st("krkch", [], KC0)], KC1)
        lb = cbb.st("syl", [bB, p.st("lamlbeta", [p.st("!cong", [], "( y = %s -> ( %s ` y ) = %s )" % (B1, G1, GB))], "( %s e. %s -> %s = %s )" % (B1, BRa(A1), IM1, GB))], "%s = %s" % (IM1, GB))
        rc = cbb.st("eqsstrrd", [cbb.st("fveq2d", [lb], "( rank ` %s ) = ( rank ` %s )" % (IM1, GB)), cbb.st("a1i", [kc], KC1)], "( rank ` %s ) C_ ( rank ` %s )" % (GB, TT1))
        re = cbb.st("sstrd", [rc, up(p, rtu, RTU, [cr.H, cbb.H])], "( rank ` %s ) C_ ( rank ` %s )" % (GB, EU))
        return cbb.st("mpd", [re, hb], PGx(B1))
    prgx = ral_intro(p, cr, "b", B1, BRa(A1), PGx, pb)
    # the label's constructor and the covering auxiliary constructor
    KLH = tinst(KLBEL_H, {"S": Le, "T": Be, "D": Ee, "Z": QQe, "X": A1})
    MEe = tinst(Mm24, {"D": Ee})
    O1 = "( 1st ` %s )" % A1
    KLC = "( %s e. %s /\\ ( 2nd ` %s ) e. %s )" % (O1, MEe, A1, tinst(LBX24(O1), {"S": Le, "T": Be, "D": Ee, "Z": QQe}))
    Lbr = lambda lab, st: up(p, lab, st, [cb.H, ca1.H, cc.H, cr.H])
    flb = {"%s e. %s" % (QQe, D2): Lbr(qdb, "%s e. %s" % (QQe, D2)), "%s e. %s" % (A1, LBe): up(p, aL, "%s e. %s" % (A1, LBe), [cc.H, cr.H]),
           "%s e. %s" % (Le, D1): Lbr(lD, "%s e. %s" % (Le, D1)), "%s e. %s" % (Be, D3): Lbr(bD, "%s e. %s" % (Be, D3)), "%s e. _V" % Ee: Lbr(eV, "%s e. _V" % Ee)}
    kl_ = kasm.apply(p, cr, "klbel", KLH, KLC, flb)
    o1M = cr.st("simpld", [kl_], "%s e. %s" % (O1, MEe))
    XD = "%s e. dom ( 1st ` D )" % XE
    ms = cr.st("mpd", [cr.get("-. %s e. N" % XE), rsp_at(p, cr, "e", XE, "dom ( 1st ` D )", lambda e: "( -. %s e. N -> %s )" % (e, MS(e)), Lr(g(MSURJ), MSURJ), cr.get(XD))], MS(XE))
    assert MS(XE).startswith("A. c' e. %s " % MEe)
    mc = rsp_at(p, cr, "c'", O1, MEe, lambda cc_: "E. m e. %s %s" % (Mm, EM(cc_, "m")), ms, o1M)
    mc2 = cr.st("sylib", [mc, p.st("cbvrexvw", [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (MV, EM(O1, "m"), EM(O1, MV)))], "( E. m e. %s %s <-> E. %s e. %s %s )" % (Mm, EM(O1, "m"), MV, Mm, EM(O1, MV)))],
                "E. %s e. %s %s" % (MV, Mm, EM(O1, MV)))
    cm6 = Ctx(p, (cr.t, "%s e. %s" % (MV, Mm)))
    cm7 = Ctx(p, (cm6.t, EM(O1, MV)))
    chm = chr_ + [cm6.H, cm7.H]
    mM = up(p, cm6.get("%s e. %s" % (MV, Mm)), "%s e. %s" % (MV, Mm), [cm6.H, cm7.H])
    em = cm7.get(EM(O1, MV))
    oe = cm7.st("simpld", [em], "%s = %s" % (Os(MV), XE))
    mc_ = cm7.st("simprd", [em], "( M ` %s ) = %s" % (MV, O1))
    nO = cm7.st("mtbird", [cm7.get("-. %s e. N" % XE), cm7.st("eleq1d", [oe], "( %s e. N <-> %s e. N )" % (Os(MV), XE))], "-. %s e. N" % Os(MV))
    oK = cm7.st("mpbird", [cm7.get("%s e. K" % XE), cm7.st("eleq1d", [oe], "( %s e. K <-> %s e. K )" % (Os(MV), XE))], "%s e. K" % Os(MV))
    MAPB = dict(SUBmH(MV), P=A1, G=G1)
    KB2H = tinst(KONTOB2_H, MAPB)
    f2 = m_facts(cm7, chm, MV, mM, nO, ("B", oK))
    xeo = cm7.st("eqcomd", [oe], "%s = %s" % (XE, Os(MV)))
    ccm = [cc.H, cr.H, cm6.H, cm7.H]
    l2, L2 = rw(p, cm7, up(p, aL, "%s e. %s" % (A1, LBe), ccm), "%s e. %s" % (A1, LBe), xeo, XE, Os(MV))
    assert L2 == tinst("P e. %s" % LBE, MAPB)
    f2[L2] = l2
    f2["%s = ( M ` %s )" % (O1, MV)] = cm7.st("eqcomd", [mc_], "%s = ( M ` %s )" % (O1, MV))
    g2, G2 = rw(p, cm7, up(p, gC, GC, ccm), GC, xeo, XE, Os(MV))
    assert G2 == tinst(GF, MAPB)
    f2[G2] = g2
    PGA = "A. b e. %s %s" % (BRa(A1), PGx("b"))
    p2, P2 = rw(p, cm7, up(p, prgx, PGA, [cr.H, cm6.H, cm7.H]), PGA, xeo, XE, Os(MV))
    assert P2 == tinst(PRG, MAPB), (P2[:300], tinst(PRG, MAPB)[:300])
    f2[P2] = p2
    IHAm = tinst(KONIHW_C, mI)
    assert IHAm == tinst(IHA, MAPB)
    f2[IHAm] = up(p, iha, IHAm, [cr.H, cm6.H, cm7.H])
    miss = kasm.missing(cm7, KB2H, f2)
    assert not miss, [m_[:200] for m_ in miss]
    KB2C = tinst(KONTOB2_C, MAPB)
    kb2 = kasm.apply(p, cm7, "kontob2", KB2H, KB2C, f2)
    k3, K3 = rw(p, cm7, kb2, KB2C, oe, Os(MV), XE)
    EXT1 = "E. v e. %s %s" % (COt, BD("v", XE, TT1))
    assert K3 == EXT1, K3[:300]
    r6 = p.st("rexlimdva", [p.st("ex", [k3], "( %s -> ( %s -> %s ) )" % (cm6.H, EM(O1, MV), EXT1))], "( %s -> ( E. %s e. %s %s -> %s ) )" % (cr.H, MV, Mm, EM(O1, MV), EXT1))
    e5 = cr.st("mpd", [mc2, r6], EXT1)
    hbT = p.st("ex", [e5], "( %s -> %s )" % (cc.H, HBt(TT1)))
    assert HBt(TT1) == "( %s -> %s )" % (RTU, EXT1)
    tH = cc.st("mpbird", [hbT, hs_iff(cc, TT1, p.st("ovex", [], "%s e. _V" % TT1))], "%s e. %s" % (TT1, Hs))
    tCH = cc.st("elind", [tC, tH], "%s e. %s" % (TT1, COHs))
    im1 = p.st("ex", [tCH], "( %s -> %s )" % (ca1.H, CLb(A1, G1)))
    CL1 = "A. a e. %s A. %s e. ( %s ^m %s ) %s" % (LBe, G1, COHs, BRa("a"), CLb("a", G1))
    cl1 = p.st("ralrimivva", [im1], "( %s -> %s )" % (cb.H, CL1))
    gb = p.st("cbvralvw", [p.st("!cong", [], "( %s = g -> ( %s <-> %s ) )" % (G1, CLb("a", G1), CLb("a", "g")))],
              "( A. %s e. ( %s ^m %s ) %s <-> A. g e. ( %s ^m %s ) %s )" % (G1, COHs, BRa("a"), CLb("a", G1), COHs, BRa("a"), CLb("a", "g")))
    cl = cb.st("sylib", [cl1, p.st("ralbii", [gb], "( %s <-> %s )" % (CL1, CL))], CL)
    # induction over the coherent trees
    KCI = ((SCT, "%s e. %s" % (QQe, D2)), CL)
    ind = kasm.apply(p, cb, "kcoind", KCI, "%s C_ %s" % (COe, Hs), {SCT: sct, "%s e. %s" % (QQe, D2): qdb, CL: cl})
    uH = cb.st("sseldd", [ind, uC], "%s e. %s" % (EU, Hs))
    hu = cb.st("mpbid", [uH, hs_iff(cb, EU, p.st("vex", [], "%s e. _V" % EU))], HBt(EU))
    assert HBt(EU) == "( ( rank ` %s ) C_ ( rank ` %s ) -> %s )" % (EU, EU, EXv)
    return cb.st("mpi", [p.st("ssid", [], "( rank ` %s ) C_ ( rank ` %s )" % (EU, EU)), hu], EXv)


if __name__ == "__main__":
    gen_konihw()
    gen_konto2w()
    open("k93k.msrc", "w").write("\n".join(kh.L) + "\n")
