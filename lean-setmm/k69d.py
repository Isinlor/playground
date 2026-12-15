#!/usr/bin/env python3
"""Step 4d (k69, fourth part): konto, KTo's onto direction (v1).
Every value ` y ` in the template value of an auxiliary former ` x ` at ` Z `
is ` KTo ` of a coherent tree of ` x ` .  By induction on the rank of the
value (` tfis2 ` ): the template's value is the recorded former's value
(` kfldins ` at depth ` (/) ` ), so ` kfsel ` writes the value as
` <. c' , ( q KTu f ) >. ` ; the auxiliary constructors of ` x ` cover the
recorded constructors (` MSURJ ` ), and ` konto1 ` at the covering
constructor gives the tree, its induction hypothesis for the values of rank
below ` ( q KTu f ) ` 's (` konih ` , ` rankopel2 ` ).  The block-level
hypotheses: ` ktoin ` 's, ` MINJ ` , ` MSURJ ` , no parameters and no indices,
` kontree ` 's constructor facts for each auxiliary constructor, and the
nested data of each auxiliary former.  Writes k69d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import up, trep, rw, eq_sub
from k13c import rsp_at, ral_intro
from k15b import R0
from k41h import Os
from k42d import Mm, D2
from k57a import leaves_of
from k63a import D1, D3
from k64a import KTO
from k64b import RB
from k64c import KFLDINS_H, KFLDINS_C
from k65b import QQ, SDI, DVA
from k65c import TPJ, SPdE, fO, PRd, OJ
from k60a import KFSEL_H, KFSEL
from k66b import KTOIN_H, NL, COt, RF, KIC, nest, SUBm, NALLm, SDIm
from k67c import MINJ
from k68b import VNP
from k68c import EXTRA
from k69a import VNI
from k69b import PRE, IHQ, KONTOF_CTX
from k69c import KONTO1_H, KONTO1_C
del kh.L[:]

SUBe = lambda e: {"E": "( W ` %s )" % e, "I": "( V ` %s )" % e, "A": "( R ` %s )" % e, "L": "( j e. _om |-> ( ( KEv ` ( ( V ` %s ) ` j ) ) ` S ) )" % e}
FL = [l for l in NL if not set(l.split()) & set(["J", "O", "C"])]
TPe = lambda e: tinst(TPJ.replace(OJ, e), SUBe(e))
FALLq = lambda l: "A. e e. dom ( 1st ` D ) ( -. e e. N -> %s )" % l
FALL = [FALLq(tinst(l, SUBe("e"))) for l in FL] + [FALLq(TPe("e"))]
_EXJ = [l for l in EXTRA if l != "J e. %s" % Mm and l not in set(leaves_of(KTOIN_H)) and "J" in l.split()]
_EX0 = [l for l in EXTRA if l != "J e. %s" % Mm and l not in set(leaves_of(KTOIN_H)) and "J" not in l.split()]
MB = [v for v in ("j'", "h'", "g'", "f'", "p'") if v not in set(" ".join(_EXJ).split()) and v not in set(Os("J").split())][0]
EXQ = lambda l: "A. %s e. %s ( -. %s e. N -> %s )" % (MB, Mm, Os(MB), tinst(l, {"J": MB}))
EXm = [EXQ(l) for l in _EXJ] + _EX0
MSURJ = "A. e e. dom ( 1st ` D ) ( -. e e. N -> A. c' e. dom ( 2nd ` ( 2nd ` ( 2nd ` ( W ` e ) ) ) ) E. m e. %s ( %s = e /\\ ( M ` m ) = c' ) )" % (Mm, Os("m"))
KONTO_H = (KTOIN_H, ((MINJ, MSURJ), (VNI, VNP)), (nest(EXm), nest(FALL)))
HT = set(tstr(KONTO_H).split())
EU, YC, TX, TY, XE, CV, QV, MV = "z0", "e0", "l0", "d0", "x'", "a'", "b'", "d'"
assert not HT & set([EU, YC, TX, TY, XE, CV, QV, MV])
for _l in FL:
    assert "e" not in _l.split() and "j" not in _l.split()
IHU = lambda u: "A. %s ( ( rank ` %s ) e. ( rank ` %s ) -> %s )" % (YC, YC, u, PRE(YC))
KONTO2_H = (KONTO_H, IHU(EU))
KONIH_H = ("A. %s ( ( rank ` %s ) e. A -> %s )" % (YC, YC, PRE(YC)), "B C_ A")
KONIH_C = "A. y ( ( rank ` y ) e. B -> %s )" % PRE("y")
KONTO_C = "A. %s %s" % (EU, PRE(EU))


def gen_konih():
    p = P("konih", "v1, ` KTo ` onto: the induction hypothesis for the values of rank below ` A ` gives it below ` B C_ A ` .")
    c = Ctx(p, KONIH_H)
    g = c.get
    cb = p.st("cbvalvw", [p.st("!cong", [], "( %s = y -> ( ( ( rank ` %s ) e. A -> %s ) <-> ( ( rank ` y ) e. A -> %s ) ) )" % (YC, YC, PRE(YC), PRE("y")))],
              "( %s <-> A. y ( ( rank ` y ) e. A -> %s ) )" % (KONIH_H[0], PRE("y")))
    ia = c.st("sylib", [g(KONIH_H[0]), cb], "A. y ( ( rank ` y ) e. A -> %s )" % PRE("y"))
    ss = p.st("alrimiv", [p.st("ssel", [], "( B C_ A -> ( ( rank ` y ) e. B -> ( rank ` y ) e. A ) )")], "( B C_ A -> A. y ( ( rank ` y ) e. B -> ( rank ` y ) e. A ) )")
    sa = c.st("syl", [g("B C_ A"), ss], "A. y ( ( rank ` y ) e. B -> ( rank ` y ) e. A )")
    c.st("syl2anc", [sa, ia, p.st("alsyl", [], "( ( A. y ( ( rank ` y ) e. B -> ( rank ` y ) e. A ) /\\ A. y ( ( rank ` y ) e. A -> %s ) ) -> %s )" % (PRE("y"), KONIH_C))], KONIH_C)
    p.done()


def gen_konto2():
    p = P("konto2", "v1, ` KTo ` onto, the induction step: a value of an auxiliary former's template whose smaller-rank values have preimages has one.")
    c = Ctx(p, KONTO2_H)
    g = c.get
    sS, sU, sZ = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2)
    c2 = Ctx(p, (c.t, "%s e. dom ( 1st ` D )" % XE))
    c3 = Ctx(p, (c2.t, ("-. %s e. N" % XE, "%s e. %s" % (EU, KIC(XE)))))
    ch3 = [c.H, c2.H, c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    xD = up(p, c2.get("%s e. dom ( 1st ` D )" % XE), "%s e. dom ( 1st ` D )" % XE, [c2.H, c3.H])
    nX, uK = c3.get("-. %s e. N" % XE), c3.get("%s e. %s" % (EU, KIC(XE)))
    # the former's nested data
    fe = {}
    for le in [tinst(l, SUBe("e")) for l in FL] + [TPe("e")]:
        r = rsp_at(p, c3, "e", XE, "dom ( 1st ` D )", lambda e, le=le: "( -. %s e. N -> %s )" % (e, tsub(le, {"e": e})), L3(g(FALLq(le)), FALLq(le)), xD)
        lx = tsub(le, {"e": XE})
        fe[lx] = c3.st("mpd", [nX, r], lx)
    SE = SUBe(XE)
    Ee, Ie, Ae, Le = SE["E"], SE["I"], SE["A"], SE["L"]
    QQe, SPe = tinst(QQ, SE), tinst(SPdE, SE)
    # the template's value is the recorded former's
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
    # kfsel
    mE = {"S": Le, "T": "U", "U": "U", "D": Ee, "Q": QQe, "X": EU}
    fs = dict(fe)
    fs["%s e. %s" % (EU, KISe)] = uI
    fs["%s e. _V" % Ee] = c3.st("a1i", [p.st("fvex", [], "%s e. _V" % Ee)], "%s e. _V" % Ee)
    KSH = tinst(KFSEL_H, mE)
    miss = kasm.missing(c3, KSH, fs)
    assert not miss, [m_[:200] for m_ in miss]
    KS = tinst(KFSEL, mE)
    ks = kasm.apply(p, c3, "kfsel", KSH, KS, fs)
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
    ks1 = c3.st("sylib", [ks, p.st("rexbii", [r1], "( %s <-> E. c' e. %s %s )" % (KS, DOMc, INN("c'")))], "E. c' e. %s %s" % (DOMc, INN("c'")))
    ks2 = c3.st("sylib", [ks1, r2], "E. %s e. %s %s" % (CV, DOMc, INN(CV)))
    c4 = Ctx(p, (c3.t, ("%s e. %s" % (CV, DOMc), "%s e. %s" % (QV, XQ(CV)))))
    c5 = Ctx(p, (c4.t, "%s = %s" % (EU, VAL(CV, QV))))
    ch5 = ch3 + [c4.H, c5.H]
    L5 = lambda lab, st: up(p, lab, st, ch5)
    L35 = lambda lab, st: up(p, lab, st, [c3.H, c4.H, c5.H])
    cD = up(p, c4.get("%s e. %s" % (CV, DOMc)), "%s e. %s" % (CV, DOMc), [c4.H, c5.H])
    qX = up(p, c4.get("%s e. %s" % (QV, XQ(CV))), "%s e. %s" % (QV, XQ(CV)), [c4.H, c5.H])
    UV = "<. %s , ( %s KTu %s ) >." % (CV, QV, fC(CV))
    uv = c5.st("eqtrd", [c5.get("%s = %s" % (EU, VAL(CV, QV))), c5.st("iffalsed", [L35(fe["-. %s" % PRe], "-. %s" % PRe)], "%s = %s" % (VAL(CV, QV), UV))], "%s = %s" % (EU, UV))
    # the covering auxiliary constructor
    MS = lambda e: "A. c' e. dom ( 2nd ` ( 2nd ` ( 2nd ` ( W ` %s ) ) ) ) E. m e. %s ( %s = %s /\\ ( M ` m ) = c' )" % (e, Mm, Os("m"), e)
    ms = c5.st("mpd", [L35(nX, "-. %s e. N" % XE), rsp_at(p, c5, "e", XE, "dom ( 1st ` D )", lambda e: "( -. %s e. N -> %s )" % (e, MS(e)), L5(g(MSURJ), MSURJ), L35(xD, "%s e. dom ( 1st ` D )" % XE))], MS(XE))
    EM = lambda cc, m: "( %s = %s /\\ ( M ` %s ) = %s )" % (Os(m), XE, m, cc)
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
    nO = c7.st("mtbird", [up(p, nX, "-. %s e. N" % XE, [c3.H, c4.H, c5.H, c6.H, c7.H]), c7.st("eleq1d", [oe], "( %s e. N <-> %s e. N )" % (Os(MV), XE))], "-. %s e. N" % Os(MV))
    # konto1 at the constructor MV and the valuation QV
    MAP = dict(SUBm(MV), Q=QV)
    K1H = tinst(KONTO1_H, MAP)
    need = set(leaves_of(K1H))
    f1 = {}
    for l in NL:
        li = tinst(l, SUBm(MV))
        if li in need:
            r = rsp_at(p, c7, "m", MV, Mm, lambda m, l=l: "( -. %s e. N -> %s )" % (Os(m), tinst(l, SUBm(m))), L7(g(NALLm(l)), NALLm(l)), mM)
            f1[li] = c7.st("mpd", [nO, r], li)
    for l in _EXJ:
        li = tinst(l, {"J": MV})
        r = rsp_at(p, c7, MB, MV, Mm, lambda m, l=l: "( -. %s e. N -> %s )" % (Os(m), tinst(l, {"J": m})), L7(g(EXQ(l)), EXQ(l)), mM)
        f1[li] = c7.st("mpd", [nO, r], li)
    for e_ in ("%s = %s" % (SDIm(MV), SDIm(MV)), "( M ` %s ) = ( M ` %s )" % (MV, MV)):
        f1[e_] = c7.st("a1i", [p.st("eqid", [], e_)], e_)
    f1["( W ` %s ) e. _V" % Os(MV)] = c7.st("a1i", [p.st("fvex", [], "( W ` %s ) e. _V" % Os(MV))], "( W ` %s ) e. _V" % Os(MV))
    f1["%s e. %s" % (MV, Mm)] = mM
    f1["-. %s e. N" % Os(MV)] = nO
    # the valuation
    XQm = tinst("Q e. %s" % k69b_XTQ(), MAP)
    s0 = "%s e. %s" % (QV, XQ(CV))
    q1, Q1 = rw(p, c7, L57(qX, s0), s0, c7.st("eqcomd", [mc_], "%s = ( M ` %s )" % (CV, MV)), CV, "( M ` %s )" % MV)
    q2, Q2 = rw(p, c7, q1, Q1, c7.st("eqcomd", [oe], "%s = %s" % (XE, Os(MV))), XE, Os(MV))
    fOm = tinst(fO, SUBm(MV))
    fJm = tinst("( 1st ` ( 2nd ` ( 2nd ` ( ( 2nd ` ( 2nd ` D ) ) ` J ) ) ) )", {"J": MV})
    q3, Q3 = rw(p, c7, q2, Q2, f1["%s = %s" % (fOm, fJm)], fOm, fJm)
    assert Q3 == XQm, (Q3[:300], XQm[:300])
    f1[XQm] = q3
    # the induction hypothesis below ( QV KTu fJm )
    uv7 = L57(uv, "%s = %s" % (EU, UV))
    TUm = "( %s KTu %s )" % (QV, fJm)
    fCm = fC("( M ` %s )" % MV)
    ef1 = c7.st("syl", [c7.st("eqcomd", [mc_], "%s = ( M ` %s )" % (CV, MV)), p.st("!cong", [], "( %s = ( M ` %s ) -> %s = %s )" % (CV, MV, fC(CV), fCm))], "%s = %s" % (fC(CV), fCm))
    ef2 = c7.st("syl", [c7.st("eqcomd", [oe], "%s = %s" % (XE, Os(MV))), p.st("!cong", [], "( %s = %s -> %s = %s )" % (XE, Os(MV), fCm, fOm))], "%s = %s" % (fCm, fOm))
    assert trep(fCm, XE, Os(MV)) == fOm
    feq = c7.st("eqtrd", [c7.st("eqtrd", [ef1, ef2], "%s = %s" % (fC(CV), fOm)), f1["%s = %s" % (fOm, fJm)]], "%s = %s" % (fC(CV), fJm))
    TUc = "( %s KTu %s )" % (QV, fC(CV))
    tue = c7.st("oveq2d", [feq], "%s = %s" % (TUc, TUm))
    ro = p.st("rankopel2", [p.st("vex", [], "%s e. _V" % CV), p.st("ovex", [], "%s e. _V" % TUc)], "( rank ` %s ) e. ( rank ` %s )" % (TUc, UV))
    RKU = "( rank ` %s ) e. ( rank ` %s )" % (TUm, EU)
    r1 = c7.st("eqeltrd", [c7.st("fveq2d", [c7.st("eqcomd", [tue], "%s = %s" % (TUm, TUc))], "( rank ` %s ) = ( rank ` %s )" % (TUm, TUc)), c7.st("a1i", [ro], "( rank ` %s ) e. ( rank ` %s )" % (TUc, UV))],
                   "( rank ` %s ) e. ( rank ` %s )" % (TUm, UV))
    rku = c7.st("eleqtrrd", [r1, c7.st("fveq2d", [uv7], "( rank ` %s ) = ( rank ` %s )" % (EU, UV))], RKU)
    ordu = p.st("ax-mp", [p.st("rankon", [], "( rank ` %s ) e. On" % EU), p.st("eloni", [], "( ( rank ` %s ) e. On -> Ord ( rank ` %s ) )" % (EU, EU))], "Ord ( rank ` %s )" % EU)
    sub = c7.st("syl2anc", [c7.st("a1i", [ordu], "Ord ( rank ` %s )" % EU), rku, p.st("ordelss", [], "( ( Ord ( rank ` %s ) /\\ %s ) -> ( rank ` %s ) C_ ( rank ` %s ) )" % (EU, RKU, TUm, EU))],
                "( rank ` %s ) C_ ( rank ` %s )" % (TUm, EU))
    mI = {"A": "( rank ` %s )" % EU, "B": "( rank ` %s )" % TUm}
    IHm = tinst(IHQ, MAP)
    assert tinst(KONIH_C, mI) == IHm and tinst(KONIH_H[0], mI) == IHU(EU)
    f1[IHm] = kasm.apply(p, c7, "konih", tinst(KONIH_H, mI), IHm, {IHU(EU): L7(g(IHU(EU)), IHU(EU)), "( rank ` %s ) C_ ( rank ` %s )" % (TUm, EU): sub})
    miss = kasm.missing(c7, K1H, f1)
    assert not miss, [m_[:200] for m_ in miss]
    K1C = tinst(KONTO1_C, MAP)
    kt1 = kasm.apply(p, c7, "konto1", K1H, K1C, f1)
    # its conversion is the value
    V1 = "<. ( M ` %s ) , ( %s KTu %s ) >." % (MV, QV, fOm)
    BD = lambda t, a, b: "( %s = %s /\\ %s = %s )" % (RF(t), a, KTO(t), b)
    assert K1C == "E. t e. %s %s" % (COt, BD("t", Os(MV), V1))
    v1a, V1a = eq_sub(p, c7, mc_, "( M ` %s )" % MV, CV, V1)
    v1b, V1b = eq_sub(p, c7, oe, Os(MV), XE, V1a)
    assert V1b == UV
    veq = c7.st("eqtr4d", [c7.st("eqtrd", [v1a, v1b], "%s = %s" % (V1, UV)), uv7], "%s = %s" % (V1, EU))
    k2, K2 = rw(p, c7, kt1, K1C, veq, V1, EU)
    k3, K3 = rw(p, c7, k2, K2, oe, Os(MV), XE)
    assert K3 == "E. t e. %s %s" % (COt, BD("t", XE, EU))
    EXv = "E. v e. %s %s" % (COt, BD("v", XE, EU))
    k4 = c7.st("sylib", [k3, p.st("cbvrexvw", [p.st("!cong", [], "( t = v -> ( %s <-> %s ) )" % (BD("t", XE, EU), BD("v", XE, EU)))], "( %s <-> %s )" % (K3, EXv))], EXv)
    # discharge
    r6 = p.st("rexlimdva", [p.st("ex", [k4], "( %s -> ( %s -> %s ) )" % (c6.H, EM(CV, MV), EXv))], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c5.H, MV, Mm, EM(CV, MV), EXv))
    e5 = c5.st("mpd", [mc2, r6], EXv)
    r4 = p.st("rexlimdvva", [p.st("ex", [e5], "( %s -> ( %s = %s -> %s ) )" % (c4.H, EU, VAL(CV, QV), EXv))], "( %s -> ( %s -> %s ) )" % (c3.H, "E. %s e. %s %s" % (CV, DOMc, INN(CV)), EXv))
    e3 = c3.st("mpd", [ks2, r4], EXv)
    PB = lambda x: "( ( -. %s e. N /\\ %s e. %s ) -> E. v e. %s %s )" % (x, EU, KIC(x), COt, BD("v", x, EU))
    im = p.st("ex", [e3], "( %s -> %s )" % (c2.H, PB(XE)))
    ral = p.st("ralrimiva", [im], "( %s -> A. %s e. dom ( 1st ` D ) %s )" % (c.H, XE, PB(XE)))
    assert PRE(EU) == "A. x e. dom ( 1st ` D ) %s" % PB("x")
    c.st("sylib", [ral, p.st("cbvralvw", [p.st("!cong", [], "( %s = x -> ( %s <-> %s ) )" % (XE, PB(XE), PB("x")))], "( A. %s e. dom ( 1st ` D ) %s <-> %s )" % (XE, PB(XE), PRE(EU)))], PRE(EU))
    p.done()


def k69b_XTQ():
    from k69b import XTQ
    return XTQ


if __name__ == "__main__":
    gen_konih()
    gen_konto2()
    open("k69d.msrc", "w").write("\n".join(kh.L) + "\n")
