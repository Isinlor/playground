#!/usr/bin/env python3
"""v2 (k92, twelfth part): ktwin, ` KTw ` 's into direction over all coherent
trees of the auxiliary block.  Every coherent tree whose root former is
auxiliary converts into its former's template value at ` Z ` : ` kmcoind `
over the class ` HS ` of such trees, with ` ktwin1b ` at a label whose
former is in ` K ` (a Step 4b container) and ` ktwin1a ` at the others.  As
k66b's ` ktoin ` , with the children's conversion ` Q ` abstract (its values
on the trees are ` KTw ` 's and in ` LW ` ); the nested data of an auxiliary
former are quantified over its constructors under ` -. ( Os ` m ) e. N ` ,
those of the two cases also under ` ( Os ` m ) e. K ` or its negation, with
the witness ` ( B ` e ) ` of the Step 4b record of a former ` e e. K ` .
` tree_ktw ` (for the injectivity too) builds the two contexts at any label
whose children are coherent trees in ` HS ` .  Writes k92l.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k57a import leaves_of
from k13b import D1, D2, D3, up, trep
from k13c import ral_intro, rsp_at
from k24a import ROOT
from k41h import Os
import k42n
from k42d import HF, RPJ, PRs, Mm
from k40c import LBX as LBXc
from k42h import TGF
from k40a import MRXbody, TGK
import k66b
from k66b import HC, LBt, BRt, WTt, COt, RXt, KIC, SUBm, SDIm, BAa, LLa, CONDa, PJL0, PJALL0, nest, CEX, top_op, fst_pair, fresh, Glob, child_rf
from k66a import KBR0_H, KBR0_C
import k92b
from k92c import GDEF, BRH, TRH, TREES, QLW
from k92f import C4, SDI
from k92j import KTWIN1B_H, KTWIN1B, Wv, PFX
from k92k import KTWIN1A_H, KTWIN1A
del kh.L[:]

KTW = k92b.KTW
QTW = "A. w e. %s ( Q ` w ) = %s" % (TREES, KTW("w"))
HPROP = lambda w: "( -. %s e. N -> %s e. %s )" % (k66b.RF(w), KTW(w), KIC(k66b.RF(w)))
HS = "{ w | %s }" % HPROP("w")
OJ0 = Os("J")
CASES = set(["%s e. K" % OJ0, "-. %s e. K" % OJ0, "-. %s e. N" % OJ0])
FIXL = set(["J e. %s" % Mm, "L = %s" % SDI, "( M ` J ) = O", "E e. _V"])
LOC = set(["J", "E", "I", "A", "L", "O", Wv])
EXCL = set(["X", "F", "G", "Q"])
_PJ = set(k42n.PJL)


def nested(H):
    out = []
    for l in leaves_of(H):
        t = set(l.split())
        if t & LOC and not t & EXCL and l not in _PJ and l not in FIXL and l not in CASES and l not in out:
            out.append(l)
    return out


_NA, _NB = nested(KTWIN1A_H), nested(KTWIN1B_H)
NLC = [l for l in _NA if l in _NB]
NLA = [l for l in _NA if l not in _NB]
NLB = [l for l in _NB if l not in _NA]
assert all(Wv not in l.split() for l in NLC + NLA)
Bw = [v for v in ("B", "H", "P") if v not in set(tstr(k66b.KTOIN_H).split()) | set(tstr((KTWIN1A_H, KTWIN1B_H)).split())][0]
SUBmB = lambda m: dict(SUBm(m), **{Wv: "( %s ` %s )" % (Bw, Os(m))})
NALLC = lambda l: "A. m e. %s ( -. %s e. N -> %s )" % (Mm, Os("m"), tinst(l, SUBm("m")))
NALLA = lambda l: "A. m e. %s ( ( -. %s e. N /\\ -. %s e. K ) -> %s )" % (Mm, Os("m"), Os("m"), tinst(l, SUBm("m")))
NALLB = lambda l: "A. m e. %s ( ( -. %s e. N /\\ %s e. K ) -> %s )" % (Mm, Os("m"), Os("m"), tinst(l, SUBmB("m")))
KTWIN_H = ((k42n.HA0, k42n.HN0), ("Z e. %s" % D2, PJALL0),
           ((("N e. _V", "M e. _V", "K e. _V"), (CEX, "-. %s" % PRs), (QTW, QLW)), nest([NALLC(l) for l in NLC] + [NALLA(l) for l in NLA] + [NALLB(l) for l in NLB])))
KTWIN_C = "%s C_ %s" % (COt, HS)
assert "Q" not in set(tstr(k66b.KTOIN_H).split())


def tree_facts(G0, cx, chx, a, g, labs, memb):
    """In cx (chx: the chain of contexts from G0.c), at the label a with children g (labs, memb as k66b's tree_kto): the facts of
    ktwin1a's and ktwin1b's contexts that hold in cx, in the y-form ( fx ) and the z-form ( fz ), with the maps"""
    p, c = G0.p, G0.c
    g_ = c.get
    BA = BAa(a)
    LL, LZ = LLa(a, g, "y"), LLa(a, g, "z")
    T0 = "( %s LWm %s )" % (a, LL)
    J1 = "( 1st ` %s )" % a
    O1 = Os(J1)
    GL = lambda F_: "LamL x e. %s ( Q ` ( %s \" { x } ) )" % (BA, F_)
    MAP = dict(SUBm(J1), X=a, F=LL, G=GL(LL))
    MAPz = dict(SUBm(J1), X=a, F=LZ, G=GL(LZ))
    MAPBz = dict(MAPz, **{Wv: "( %s ` %s )" % (Bw, O1)})
    CONDg = CONDa(a, g)
    aV = labs["aV"]
    BAV = p.st("imaex", [p.st("fvex", [], "%s e. _V" % BRt)], "%s e. _V" % BA)
    LV = p.st("mp2an", [BAV, p.st("rgenw", [p.st("fvex", [], "( %s ` y ) e. _V" % g)], "A. y e. %s ( %s ` y ) e. _V" % (BA, g)),
                        p.st("lamlex", [], "( ( %s e. _V /\\ A. y e. %s ( %s ` y ) e. _V ) -> %s e. _V )" % (BA, BA, g, LL))], "%s e. _V" % LL)
    Ln = lambda lab, st: up(p, lab, st, chx)
    aL, cnd, nO, tC = labs["aL"], labs["cnd"], labs["nO"], labs["tC"]
    yz = p.st("cbvlamlv", [p.st("!cong", [], "( y = z -> ( %s ` y ) = ( %s ` z ) )" % (g, g))], "%s = %s" % (LL, LZ))
    fn = p.st("lwmfun", [aV, LV], "( %s \" { 1o } ) = %s" % (T0, LL))
    tW = cx.st("sseldd", [Ln(G0.cos, "%s C_ %s" % (COt, WTt)), tC], "%s e. %s" % (T0, WTt))
    t0L = cx.st("syl2anc", [Ln(G0.wtl, "%s e. LW" % WTt), tW, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (WTt, T0, WTt, T0))], "%s e. LW" % T0)
    imL = cx.st("syl", [t0L, p.st("kuima", [], "( %s e. LW -> ( %s \" { 1o } ) e. LW )" % (T0, T0))], "( %s \" { 1o } ) e. LW" % T0)
    llL = cx.st("eqeltrrd", [cx.st("a1i", [fn], "( %s \" { 1o } ) = %s" % (T0, LL)), imL], "%s e. LW" % LL)
    KLC = "( %s e. %s /\\ ( 2nd ` %s ) e. %s )" % (J1, Mm, a, trep(LBXc("c"), "c", J1))
    kl = cx.st("syl3anc", [cx.st("3jca", [Ln(g_(x), x) for x in HC], "( %s /\\ %s /\\ %s )" % HC), Ln(G0.sZ, "Z e. %s" % D2), aL,
                           p.st("kmlbel", [], "( ( ( S e. %s /\\ T e. %s /\\ D e. _V ) /\\ Z e. %s /\\ %s e. %s ) -> %s )" % (D1, D3, D2, a, LBt, KLC))], KLC)
    jm = cx.st("simpld", [kl], "%s e. %s" % (J1, Mm))
    fx = {"%s e. %s" % (J1, Mm): jm, "%s e. %s" % (a, LBt): aL}
    needA, needB = set(leaves_of(tinst(KTWIN1A_H, MAP))), set(leaves_of(tinst(KTWIN1B_H, dict(MAP, **{Wv: "( %s ` %s )" % (Bw, O1)}))))
    for l in [l_ for l_ in PJL0 if tinst(l_, {"J": J1}) in needA | needB]:
        fx[tinst(l, {"J": J1})] = rsp_at(p, cx, "m", J1, Mm, lambda m, l=l: tinst(l, {"J": m}), Ln(g_(k42n.PJm(l)), k42n.PJm(l)), jm)
    for l in NLC:
        im = rsp_at(p, cx, "m", J1, Mm, lambda m, l=l: "( -. %s e. N -> %s )" % (Os(m), tinst(l, SUBm(m))), Ln(g_(NALLC(l)), NALLC(l)), jm)
        fx[tinst(l, MAP)] = cx.st("mpd", [nO, im], tinst(l, MAP))
    for e in ("%s = %s" % (J1, J1), "%s = %s" % (SDIm(J1), SDIm(J1)), "( M ` %s ) = ( M ` %s )" % (J1, J1), "%s = %s" % (GL(LL), GL(LL))):
        fx[e] = cx.st("a1i", [p.st("eqid", [], e)], e)
    fx["( W ` %s ) e. _V" % O1] = cx.st("a1i", [p.st("fvex", [], "( W ` %s ) e. _V" % O1)], "( W ` %s ) e. _V" % O1)
    assert tinst(GDEF, MAP) == "%s = %s" % (GL(LL), GL(LL)) and tinst("L = %s" % SDI, MAP) == "%s = %s" % (SDIm(J1), SDIm(J1))
    fx["%s e. LW" % LL] = llL

    def beta(cv, v, vB):
        return cv.st("syl", [vB, p.st("lamlbeta", [p.st("!cong", [], "( y = %s -> ( %s ` y ) = ( %s ` %s ) )" % (v, g, g, v))], "( %s e. %s -> ( %s \" { %s } ) = ( %s ` %s ) )" % (v, BA, LL, v, g, v))],
                     "( %s \" { %s } ) = ( %s ` %s )" % (LL, v, g, v))

    g_co = labs["gco"]
    HFi, C4i = tinst(HF, MAP), tinst(C4, MAP)
    v1 = fresh(cx.H, HS, LL, GL(LL), HFi, C4i, tstr(tinst(KTWIN1A_H, MAP)), tstr(tinst(KTWIN1B_H, MAP)), tstr(tinst(KBR0_H, MAP)))[0]
    chv = lambda cv: chx + [cv.H]
    HFb = HFi[len("A. b e. %s " % BA):]
    assert HFi == "A. b e. %s %s" % (BA, HFb)
    RXCX = lambda b: "%s = %s" % (RXt(ROOT("( %s ` %s )" % (g, b))), k66b.CXt("<. %s , %s >." % (a, b)))
    assert CONDg == "A. b e. %s %s" % (BA, RXCX("b"))

    def in_hf(cv):
        vB = cv.get("%s e. %s" % (v1, BA))
        rx = rsp_at(p, cv, "b", v1, BA, RXCX, up(p, cnd, CONDg, [cx.H, cv.H]), vB)
        GC = "( ( %s ` %s ) e. %s /\\ %s )" % (g, v1, COt, RXCX(v1))
        cj = cv.st("jca", [g_co(cv, v1, vB), rx], GC)
        BV = tsub(HFb, {"b": v1})
        bi = cv.st("syl", [beta(cv, v1, vB), p.st("!cong", [], "( ( %s \" { %s } ) = ( %s ` %s ) -> ( %s <-> %s ) )" % (LL, v1, g, v1, BV, GC))], "( %s <-> %s )" % (BV, GC))
        return cv.st("mpbird", [cj, bi], BV)
    fx[HFi] = ral_intro(p, cx, "b", v1, BA, lambda b: tsub(HFb, {"b": b}), in_hf)
    TRi = tinst(TRH, MAP)
    assert TRi == "A. b e. %s ( %s \" { b } ) e. %s" % (BA, LL, TREES)

    def g_tr(cv, vB):
        return cv.st("sseldd", [up(p, G0.cos, "%s C_ %s" % (COt, WTt), chv(cv)), g_co(cv, v1, vB)], "( %s ` %s ) e. %s" % (g, v1, TREES))

    def in_tr(cv):
        vB = cv.get("%s e. %s" % (v1, BA))
        return cv.st("eqeltrd", [beta(cv, v1, vB), g_tr(cv, vB)], "( %s \" { %s } ) e. %s" % (LL, v1, TREES))
    fx[TRi] = ral_intro(p, cx, "b", v1, BA, lambda b: "( %s \" { %s } ) e. %s" % (LL, b, TREES), in_tr)
    ga = ral_intro(p, cx, "y", v1, BA, lambda y: "( %s ` %s ) e. %s" % (g, y, TREES), lambda cv: g_tr(cv, cv.get("%s e. %s" % (v1, BA))))
    PFi = tinst(PFX, MAP)
    assert PFi == "%s e. PiL y e. %s %s" % (LL, BA, TREES)
    baV = cx.st("a1i", [p.st("imaex", [p.st("fvex", [], "%s e. _V" % BRt)], "%s e. _V" % BA)], "%s e. _V" % BA)
    fx[PFi] = cx.st("syl2anc", [baV, ga, p.st("lamlpi", [], "( ( %s e. _V /\\ A. y e. %s ( %s ` y ) e. %s ) -> %s )" % (BA, BA, g, TREES, PFi))], PFi)
    BRi = tinst(BRH, MAP)
    RPJ1 = tinst(RPJ, MAP)
    assert BRi == "A. k e. %s <. k , (/) >. e. %s" % (RPJ1, BA)

    def kbr(cv, t, tR):
        Hk = tinst(KBR0_H, dict(MAP, K=t))
        nk = set(leaves_of(Hk))
        fk = dict((k, up(p, v, k, [cx.H, cv.H])) for k, v in fx.items() if k in nk)
        fk["%s e. %s" % (t, RPJ1)] = tR
        miss = kasm.missing(cv, Hk, fk)
        assert not miss, [x[:150] for x in miss]
        return kasm.apply(p, cv, "kbr0k", Hk, tinst(KBR0_C, dict(MAP, K=t)), fk)
    fx[BRi] = ral_intro(p, cx, "k", v1, RPJ1, lambda k: "<. %s , (/) >. e. %s" % (k, BA), lambda cv: kbr(cv, v1, cv.get("%s e. %s" % (v1, RPJ1))))
    C4b = C4i[len("A. k e. %s " % RPJ1):]
    assert C4i == "A. k e. %s %s" % (RPJ1, C4b)
    TGFi = tinst(TGF, {"J": J1})
    TGFb = TGFi[len("A. k e. %s " % RPJ1):]
    assert TGFi == "A. k e. %s %s" % (RPJ1, TGFb)

    def in_c4(cv):
        t = v1
        tR = cv.get("%s e. %s" % (t, RPJ1))
        BK_ = "<. %s , (/) >." % t
        bB = kbr(cv, t, tR)
        lb = beta(cv, BK_, bB)
        GB = "( %s ` %s )" % (g, BK_)
        gh = memb(cv, BK_, bB)
        el = cv.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % GB),
                                          p.st("elabg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (GB, HPROP("w"), HPROP(GB)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (GB, GB, HS, HPROP(GB)))],
                           "( %s e. %s <-> %s )" % (GB, HS, HPROP(GB)))], "( %s e. %s <-> %s )" % (GB, HS, HPROP(GB)))
        hp = cv.st("mpbid", [gh, el], HPROP(GB))
        TGt = TGK("D", J1, t)
        rf = child_rf(G0, cx, cv, chv(cv), a, g, cnd, t, bB, aV)
        HP2 = HPROP(GB).replace(k66b.RF(GB), TGt)
        hp2 = cv.st("mpbid", [hp, cv.st("syl", [rf, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (k66b.RF(GB), TGt, HPROP(GB), HP2))], "( %s <-> %s )" % (HPROP(GB), HP2))], HP2)
        FB_ = "( %s \" { %s } )" % (LL, BK_)
        HP3 = "( -. %s e. N -> %s e. %s )" % (TGt, KTW(FB_), KIC(TGt))
        hp3 = cv.st("mpbird", [hp2, cv.st("syl", [lb, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (FB_, GB, HP3, HP2))], "( %s <-> %s )" % (HP3, HP2))], HP3)
        # Q at the child is KTw's value there
        gbt = cv.st("sseldd", [up(p, G0.cos, "%s C_ %s" % (COt, WTt), chv(cv)), g_co(cv, BK_, bB)], "%s e. %s" % (GB, TREES))
        fbt = cv.st("eqeltrd", [lb, gbt], "%s e. %s" % (FB_, TREES))
        qt = rsp_at(p, cv, "w", FB_, TREES, lambda w: "( Q ` %s ) = %s" % (w, KTW(w)), up(p, g_(QTW), QTW, chv(cv)), fbt)
        HP4 = "( -. %s e. N -> ( Q ` %s ) e. %s )" % (TGt, FB_, KIC(TGt))
        hp4 = cv.st("mpbird", [hp3, cv.st("syl", [qt, p.st("!cong", [], "( ( Q ` %s ) = %s -> ( %s <-> %s ) )" % (FB_, KTW(FB_), HP4, HP3))], "( %s <-> %s )" % (HP4, HP3))], HP4)
        assert tsub(TGFb, {"k": t}) == "%s e. dom ( 1st ` D )" % TGt
        tgD = rsp_at(p, cv, "k", t, RPJ1, lambda k: tsub(TGFb, {"k": k}), up(p, fx[TGFi], TGFi, [cx.H, cv.H]), tR)
        kx = rsp_at(p, cv, "e", TGt, "dom ( 1st ` D )", lambda e: "( -. %s e. N -> ( C ` %s ) e. KEx )" % (e, e), up(p, g_(CEX), CEX, chv(cv)), tgD)
        return cv.st("jcad", [hp4, kx], tsub(C4b, {"k": t}))
    fx[C4i] = ral_intro(p, cx, "k", v1, RPJ1, lambda k: tsub(C4b, {"k": k}), in_c4)
    fz = {}
    for k, v in fx.items():
        if LL in k:
            kz = k.replace(LL, LZ)
            fz[kz] = cx.st("sylib", [v, p.st("ax-mp", [yz, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (LL, LZ, k, kz))], "( %s <-> %s )" % (k, kz))], kz)
        else:
            fz[k] = v
    TZ = "( %s LWm %s )" % (a, LZ)
    KINZ = "%s e. %s" % (KTW(TZ), KIC(O1))
    KINY = "%s e. %s" % (KTW(T0), KIC(O1))
    TZ = "( %s LWm %s )" % (a, LZ)
    KINZ = "%s e. %s" % (KTW(TZ), KIC(O1))
    KINY = "%s e. %s" % (KTW(T0), KIC(O1))
    return dict(cx=cx, chx=chx, a=a, g=g, fx=fx, fz=fz, MAP=MAP, MAPz=MAPz, MAPBz=MAPBz, LL=LL, LZ=LZ, T0=T0, TZ=TZ, J1=J1, O1=O1, jm=jm, nO=nO, yz=yz,
                KINZ=KINZ, KINY=KINY, BA=BA, GLy=GL(LL), GLz=GL(LZ))


def case_b(G0, T, cb, chain, oK, nO_l):
    """in cb (chain: from T's cx to cb), with oK : ( cb.H -> O1 e. K ) and nO_l : ( cb.H -> -. O1 e. N ): ktwin1b at the tree (z-form);
    returns the label, the statement and the tree's value"""
    p, g_ = G0.p, G0.c.get
    J1, O1, MAPBz, TZ, KINZ = T["J1"], T["O1"], T["MAPBz"], T["TZ"], T["KINZ"]
    chg = T["chx"] + chain[1:]
    jm = up(p, T["jm"], "%s e. %s" % (J1, Mm), chain)
    nb = cb.st("jca", [nO_l, oK], "( -. %s e. N /\\ %s e. K )" % (O1, O1))
    fb = dict((k, up(p, v, k, chain)) for k, v in T["fz"].items())
    for l in NLC + NLB:
        lb_ = tinst(l, MAPBz)
        if lb_ in fb:
            continue
        if l in NLC:
            im = rsp_at(p, cb, "m", J1, Mm, lambda m, l=l: "( -. %s e. N -> %s )" % (Os(m), tinst(l, SUBm(m))), up(p, g_(NALLC(l)), NALLC(l), chg), jm)
            fb[lb_] = cb.st("mpd", [nO_l, im], lb_)
        else:
            im = rsp_at(p, cb, "m", J1, Mm, lambda m, l=l: "( ( -. %s e. N /\\ %s e. K ) -> %s )" % (Os(m), Os(m), tinst(l, SUBmB(m))), up(p, g_(NALLB(l)), NALLB(l), chg), jm)
            fb[lb_] = cb.st("mpd", [nb, im], lb_)
    fb["-. %s e. N" % O1] = nO_l
    fb["%s e. K" % O1] = oK
    HB = tinst(KTWIN1B_H, MAPBz)
    miss = kasm.missing(cb, HB, fb)
    assert not miss, [x[:200] for x in miss]
    KBZ = tinst(KTWIN1B, MAPBz)
    rb = kasm.apply(p, cb, "ktwin1b", HB, KBZ, fb)
    VB = KBZ[len("( %s = " % KTW(TZ)):-len(" /\\ %s )" % KINZ)]
    assert KBZ == "( %s = %s /\\ %s )" % (KTW(TZ), VB, KINZ)
    return rb, KBZ, VB


def case_a(G0, T, ca, chain, noK, nO_l):
    """in ca (chain: from T's cx to ca), with noK : ( ca.H -> -. O1 e. K ) and nO_l : ( ca.H -> -. O1 e. N ): ktwin1a at the tree (z-form);
    returns the label, the statement and the tree's value"""
    p, g_ = G0.p, G0.c.get
    J1, O1, MAPz, TZ, KINZ = T["J1"], T["O1"], T["MAPz"], T["TZ"], T["KINZ"]
    chg = T["chx"] + chain[1:]
    jm = up(p, T["jm"], "%s e. %s" % (J1, Mm), chain)
    na = ca.st("jca", [nO_l, noK], "( -. %s e. N /\\ -. %s e. K )" % (O1, O1))
    fa = dict((k, up(p, v, k, chain)) for k, v in T["fz"].items())
    for l in NLA:
        la_ = tinst(l, MAPz)
        im = rsp_at(p, ca, "m", J1, Mm, lambda m, l=l: "( ( -. %s e. N /\\ -. %s e. K ) -> %s )" % (Os(m), Os(m), tinst(l, SUBm(m))), up(p, g_(NALLA(l)), NALLA(l), chg), jm)
        fa[la_] = ca.st("mpd", [na, im], la_)
    fa["-. %s e. K" % O1] = noK
    HA = tinst(KTWIN1A_H, MAPz)
    miss = kasm.missing(ca, HA, fa)
    assert not miss, [x[:200] for x in miss]
    KAZ = tinst(KTWIN1A, MAPz)
    ra = kasm.apply(p, ca, "ktwin1a", HA, KAZ, fa)
    VA = KAZ[len("( %s = " % KTW(TZ)):-len(" /\\ %s )" % KINZ)]
    assert KAZ == "( %s = %s /\\ %s )" % (KTW(TZ), VA, KINZ)
    return ra, KAZ, VA


def tree_ktw(G0, cx, chx, a, g, labs, memb):
    """In cx (chx: the chain of contexts from G0.c), at the label a with children g (labs, memb as k66b's tree_kto):
    ( cx.H -> KTW ( a LWm LL ) e. KIC ( O1 ) ) and the facts ( tree_facts )"""
    p = G0.p
    T = tree_facts(G0, cx, chx, a, g, labs, memb)
    O1, KINZ, KINY, LL, LZ = T["O1"], T["KINZ"], T["KINY"], T["LL"], T["LZ"]
    nO = T["nO"]
    cb = Ctx(p, (cx.t, "%s e. K" % O1))
    rb, _kb, _vb = case_b(G0, T, cb, [cx.H, cb.H], cb.get("%s e. K" % O1), up(p, nO, "-. %s e. N" % O1, [cx.H, cb.H]))
    rbm = cb.st("simprd", [rb], KINZ)
    ca = Ctx(p, (cx.t, "-. %s e. K" % O1))
    ra, _ka, _va = case_a(G0, T, ca, [cx.H, ca.H], ca.get("-. %s e. K" % O1), up(p, nO, "-. %s e. N" % O1, [cx.H, ca.H]))
    ram = ca.st("simprd", [ra], KINZ)
    rz = p.st("pm2.61dan", [rbm, ram], "( %s -> %s )" % (cx.H, KINZ))
    ry = cx.st("sylibr", [rz, p.st("ax-mp", [T["yz"], p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (LL, LZ, KINY, KINZ))], "( %s <-> %s )" % (KINY, KINZ))], KINY)
    return ry, T


def gen_ktwin():
    p = P("ktwin", "v2: every coherent tree of the auxiliary block whose root former is auxiliary converts under ` KTw ` into its former's template value.")
    c = Ctx(p, KTWIN_H)
    g = c.get
    assert not set(c.H.split()) & set(["a", "g"])
    assert TREES == WTt
    G0 = Glob(p, c)
    BA = BAa("a")
    CI = "( %s i^i %s )" % (COt, HS)
    LL = LLa("a", "g", "y")
    T0 = "( a LWm %s )" % LL
    O1 = Os("( 1st ` a )")
    CONDg = CONDa("a", "g")
    BODY = "( %s -> %s e. %s )" % (CONDg, T0, CI)
    CL = "A. a e. %s A. g e. ( %s ^m %s ) %s" % (LBt, CI, BA, BODY)
    coV = p.st("fvex", [], "%s e. _V" % COt)
    LV = p.st("lwtftex", [p.st("fvex", [], "%s e. _V" % BRt)], "%s e. _V" % LL)
    aV = p.st("vex", [], "a e. _V")
    MSS = "( %s ^m %s ) C_ ( %s ^m %s )" % (CI, BA, COt, BA)
    mss = p.st("mp2an", [coV, p.st("inss1", [], "%s C_ %s" % (CI, COt)), p.st("mapss", [], "( ( %s e. _V /\\ %s C_ %s ) -> %s )" % (COt, CI, COt, MSS))], MSS)
    rt = p.st("lwmroot2", [aV, LV], "%s = a" % ROOT(T0))
    HPA = HPROP(T0).replace(ROOT(T0), "a")
    ab = p.st("ax-mp", [rt, p.st("!cong", [], "( %s = a -> ( %s <-> %s ) )" % (ROOT(T0), HPROP(T0), HPA))], "( %s <-> %s )" % (HPROP(T0), HPA))
    elT = p.st("elabg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (T0, HPROP("w"), HPROP(T0)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (T0, T0, HS, HPROP(T0)))
    elT3 = p.st("bitri", [p.st("ax-mp", [p.st("ovex", [], "%s e. _V" % T0), elT], "( %s e. %s <-> %s )" % (T0, HS, HPROP(T0))), ab], "( %s e. %s <-> %s )" % (T0, HS, HPA))
    RXa = RXt("a")
    RA1 = "( 1st ` %s )" % RXa
    HPO = HPA.replace(RA1, O1)

    def in_a(ca):
        def in_g(cg):
            cc = Ctx(p, (cg.t, CONDg))
            chc = [c.H, ca.H, cg.H, cc.H]
            Lc = lambda lab, st: up(p, lab, st, chc)
            aL = up(p, ca.get("a e. %s" % LBt), "a e. %s" % LBt, [ca.H, cg.H, cc.H])
            gM = up(p, cg.get("g e. ( %s ^m %s )" % (CI, BA)), "g e. ( %s ^m %s )" % (CI, BA), [cg.H, cc.H])
            cnd = cc.get(CONDg)
            gC = cc.st("sseldd", [cc.st("a1i", [mss], MSS), gM], "g e. ( %s ^m %s )" % (COt, BA))
            KH = "( ( %s /\\ %s /\\ %s ) /\\ ( Z e. %s /\\ a e. %s ) /\\ ( g e. ( %s ^m %s ) /\\ %s ) )" % (HC + (D2, LBt, COt, BA, CONDg))
            kh_ = cc.st("3jca", [cc.st("3jca", [Lc(g(x), x) for x in HC], "( %s /\\ %s /\\ %s )" % HC),
                                 cc.st("jca", [Lc(G0.sZ, "Z e. %s" % D2), aL], "( Z e. %s /\\ a e. %s )" % (D2, LBt)),
                                 cc.st("jca", [gC, cnd], "( g e. ( %s ^m %s ) /\\ %s )" % (COt, BA, CONDg))], KH)
            tC = cc.st("syl", [kh_, p.st("kmcocl", [], "( %s -> %s e. %s )" % (KH, T0, COt))], "%s e. %s" % (T0, COt))
            gf = cc.st("elmaprd", [gM], "g : %s --> %s" % (BA, CI))
            RXB = MRXbody("D", "S", "T", "Z", "a")
            rxv = cc.st("syl2anc", [cc.st("jca", [Lc(G0.vD, "D e. _V"), Lc(G0.vS, "S e. _V")], "( D e. _V /\\ S e. _V )"),
                                    cc.st("3jca", [Lc(G0.vT, "T e. _V"), Lc(G0.vZ, "Z e. _V"), cc.st("a1i", [aV], "a e. _V")], "( T e. _V /\\ Z e. _V /\\ a e. _V )"),
                                    p.st("kmrxval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ a e. _V ) ) -> %s = %s )" % (RXa, RXB))],
                         "%s = %s" % (RXa, RXB))
            rx1 = fst_pair(p, cc, rxv, RXa, RXB)
            assert top_op(RXB)[0] == O1
            cn = Ctx(p, (cc.t, "-. %s e. N" % O1))
            chn = chc + [cn.H]
            Lcn = lambda lab, st: up(p, lab, st, [cc.H, cn.H])
            gfn = Lcn(gf, "g : %s --> %s" % (BA, CI))

            def gI(cv, v, vB):
                return cv.st("ffvelcdmd", [up(p, gfn, "g : %s --> %s" % (BA, CI), [cn.H, cv.H]), vB], "( g ` %s ) e. %s" % (v, CI))
            labs = {"aV": aV, "aL": Lcn(aL, "a e. %s" % LBt), "cnd": Lcn(cnd, CONDg), "nO": cn.get("-. %s e. N" % O1), "tC": Lcn(tC, "%s e. %s" % (T0, COt)),
                    "gco": lambda cv, v, vB: cv.st("elin1d", [gI(cv, v, vB)], "( g ` %s ) e. %s" % (v, COt))}
            kt, _info = tree_ktw(G0, cn, chn, "a", "g", labs, lambda cv, v, vB: cv.st("elin2d", [gI(cv, v, vB)], "( g ` %s ) e. %s" % (v, HS)))
            imp = p.st("ex", [kt], "( %s -> %s )" % (cc.H, HPO))
            bi = cc.st("syl", [rx1, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (RA1, O1, HPA, HPO))], "( %s <-> %s )" % (HPA, HPO))
            hpa = cc.st("mpbird", [imp, bi], HPA)
            tH = cc.st("mpbird", [hpa, cc.st("a1i", [elT3], "( %s e. %s <-> %s )" % (T0, HS, HPA))], "%s e. %s" % (T0, HS))
            tI = cc.st("elind", [tC, tH], "%s e. %s" % (T0, CI))
            return p.st("ex", [tI], "( %s -> %s )" % (cg.H, BODY))
        return ral_intro(p, ca, "g", "g", "( %s ^m %s )" % (CI, BA), lambda gg: BODY, in_g)
    cl = ral_intro(p, c, "a", "a", LBt, lambda a: "A. g e. ( %s ^m %s ) %s" % (CI, BA, BODY), in_a)
    c.st("syl2anc", [G0.sH1, cl, p.st("kmcoind", [], "( ( %s /\\ %s ) -> %s C_ %s )" % (G0.H1, CL, COt, HS))], KTWIN_C)
    p.done()


if __name__ == "__main__":
    gen_ktwin()
    open("k92l.msrc", "w").write("\n".join(kh.L) + "\n")
