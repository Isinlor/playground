#!/usr/bin/env python3
"""Step 4b (k34, discharging the semantic hypotheses of the environment
step, third part): rebasing and blanking.  Past the offset, the position
is the offset plus its difference ( ksbge ); a rebased valuation is a
valuation ( krbd2 ); changing the base at one position changes the
rebased valuation at the offset position ( krbupd ); rebasing onto its
own base gives the valuation back ( krbid ); the value of an expression
that is a lift over each offset recursive position does not change when
the base's recursive positions are blanked ( krbbl ).  Writes k34c.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import up, KI, W
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
import k20d as K20D
from k30y import pick
from k34a import UPDw, BLg, KBLIND_H, KBLIND, KBLH, d2_of, hval, upd_d2, LIFTA
from k34b import RB, RBt, rb_fv
del kh.L[:]

KSBGE_H = ("O e. _om", "t e. _om", "-. t e. O")
KSBGE = "( ( KSb ` <. t , O >. ) e. _om /\\ ( O +o ( KSb ` <. t , O >. ) ) = t )"


def gen_ksbge():
    p = P("ksbge", "A natural number not below ` O ` is ` O ` plus its difference from ` O ` .")
    c = Ctx(p, KSBGE_H)
    g = c.get
    oO = c.st("syl", [g("O e. _om"), p.st("nnord", [], "( O e. _om -> Ord O )")], "Ord O")
    tO = c.st("syl", [g("t e. _om"), p.st("nnord", [], "( t e. _om -> Ord t )")], "Ord t")
    ss = c.st("mpbird", [g("-. t e. O"), c.st("syl2anc", [oO, tO, p.st("ordtri1", [], "( ( Ord O /\\ Ord t ) -> ( O C_ t <-> -. t e. O ) )")], "( O C_ t <-> -. t e. O )")], "O C_ t")
    ex = c.st("mpbid", [ss, c.st("syl2anc", [g("O e. _om"), g("t e. _om"), p.st("nnawordex", [], "( ( O e. _om /\\ t e. _om ) -> ( O C_ t <-> E. z e. _om ( O +o z ) = t ) )")],
                                 "( O C_ t <-> E. z e. _om ( O +o z ) = t )")], "E. z e. _om ( O +o z ) = t")
    cz = Ctx(p, (c.t, ("z e. _om", "( O +o z ) = t")))
    zl, ze = cz.get("z e. _om"), cz.get("( O +o z ) = t")
    ol = up(p, g("O e. _om"), "O e. _om", [c.H, cz.H])
    k1 = cz.st("syl2anc", [ol, zl, p.st("ksbadd", [], "( ( O e. _om /\\ z e. _om ) -> ( KSb ` <. ( O +o z ) , O >. ) = z )")], "( KSb ` <. ( O +o z ) , O >. ) = z")
    k2 = cz.st("eqtr3d", [cz.st("fveq2d", [cz.st("opeq1d", [ze], "<. ( O +o z ) , O >. = <. t , O >.")], "( KSb ` <. ( O +o z ) , O >. ) = ( KSb ` <. t , O >. )"), k1], "( KSb ` <. t , O >. ) = z")
    m = cz.st("eqeltrd", [k2, zl], "( KSb ` <. t , O >. ) e. _om")
    a = cz.st("eqtrd", [cz.st("oveq2d", [k2], "( O +o ( KSb ` <. t , O >. ) ) = ( O +o z )"), ze], "( O +o ( KSb ` <. t , O >. ) ) = t")
    gz = cz.st("jca", [m, a], KSBGE)
    c.st("mpd", [ex, p.st("rexlimdva", [p.st("expr", [gz], "( %s -> ( ( O +o z ) = t -> %s ) )" % (tstr((c.t, "z e. _om")), KSBGE))], "( %s -> ( E. z e. _om ( O +o z ) = t -> %s ) )" % (c.H, KSBGE))], KSBGE)
    p.done()


def ksbge_at(p, cx, t, tl, O, Ol, nl):
    """( cx.H -> ( KSb<t,O> e. _om /\\ ( O +o KSb<t,O> ) = t ) )"""
    m = {"t": t, "O": O}
    return kasm.apply(p, cx, "ksbge", tinst(KSBGE_H, m), tsub(KSBGE, m), {"%s e. _om" % O: Ol, "%s e. _om" % t: tl, "-. %s e. %s" % (t, O): nl})


KRBD2_H = (("G e. %s" % D2, "H e. %s" % D2), "O e. _om")
KRBD2 = "%s e. %s" % (RB("G", "O", "H"), D2)


def gen_krbd2():
    p = P("krbd2", "A rebased valuation is a valuation.")
    c = Ctx(p, KRBD2_H)
    g = c.get
    B = lambda t: RBt("G", "O", "H", t)

    def pv(c2):
        ch = [c.H, c2.H]
        tl = c2.get("t e. _om")
        ci = Ctx(p, (c2.t, "t e. O"))
        a = ci.st("syl", [ci.get("t e. O"), p.st("iftrue", [], "( t e. O -> %s = ( G ` t ) )" % B("t"))], "%s = ( G ` t )" % B("t"))
        ga = hval(p, ci, up(p, g("G e. %s" % D2), "G e. %s" % D2, ch + [ci.H]), "t", up(p, tl, "t e. _om", [c2.H, ci.H]), H="G")
        ai = ci.st("eqeltrd", [a, ga], "%s e. LW" % B("t"))
        co = Ctx(p, (c2.t, "-. t e. O"))
        cho = ch + [co.H]
        sb = ksbge_at(p, co, "t", up(p, tl, "t e. _om", [c2.H, co.H]), "O", up(p, g("O e. _om"), "O e. _om", cho), co.get("-. t e. O"))
        so = co.st("simpld", [sb], "( KSb ` <. t , O >. ) e. _om")
        b = co.st("syl", [co.get("-. t e. O"), p.st("iffalse", [], "( -. t e. O -> %s = ( H ` ( KSb ` <. t , O >. ) ) )" % B("t"))], "%s = ( H ` ( KSb ` <. t , O >. ) )" % B("t"))
        hb = hval(p, co, up(p, g("H e. %s" % D2), "H e. %s" % D2, cho), "( KSb ` <. t , O >. )", so, H="H")
        ao = co.st("eqeltrd", [b, hb], "%s e. LW" % B("t"))
        return p.st("pm2.61dan", [ai, ao], "( %s -> %s e. LW )" % (c2.H, B("t")))
    d2_of(p, c, RB("G", "O", "H"), "u", B, pv)
    p.done()


KRBUPD_H = ("O e. _om", "K e. _om")
KRBUPD = "%s = %s" % (RB("G", "O", UPDw("X", "K")), UPDw(RB("G", "O", "X"), "( O +o K )"))


def gen_krbupd():
    p = P("krbupd", "Changing the base at position ` K ` changes the rebased valuation at position ` O + K ` .")
    c = Ctx(p, KRBUPD_H)
    g = c.get
    UX = UPDw("X", "K")
    RX = RB("G", "O", "X")
    LT = lambda t: RBt("G", "O", UX, t)
    RT = lambda t: "if ( %s = ( O +o K ) , (/) , ( %s ` %s ) )" % (t, RX, t)
    ct = Ctx(p, (c.t, "t e. _om"))
    ch = [c.H, ct.H]
    tl = ct.get("t e. _om")
    ol, kl = up(p, g("O e. _om"), "O e. _om", ch), up(p, g("K e. _om"), "K e. _om", ch)
    rfv = rb_fv(p, ct, "G", "O", "X", "t", tl)
    # t below O
    ci = Ctx(p, (ct.t, "t e. O"))
    chi = ch + [ci.H]
    ti = ci.get("t e. O")
    li = ci.st("syl", [ti, p.st("iftrue", [], "( t e. O -> %s = ( G ` t ) )" % LT("t"))], "%s = ( G ` t )" % LT("t"))
    ok = ci.st("syl2anc", [up(p, ol, "O e. _om", [ct.H, ci.H]), up(p, kl, "K e. _om", [ct.H, ci.H]), p.st("nnaword1", [], "( ( O e. _om /\\ K e. _om ) -> O C_ ( O +o K ) )")], "O C_ ( O +o K )")
    tk = ci.st("sseldd", [ok, ti], "t e. ( O +o K )")
    nk = ci.st("syl", [tk, p.st("elneq", [], "( t e. ( O +o K ) -> t =/= ( O +o K ) )")], "t =/= ( O +o K )")
    ri0 = ci.st("syl", [ci.st("neneqd", [nk], "-. t = ( O +o K )"), p.st("iffalse", [], "( -. t = ( O +o K ) -> %s = ( %s ` t ) )" % (RT("t"), RX))], "%s = ( %s ` t )" % (RT("t"), RX))
    ri1 = ci.st("eqtrd", [ri0, up(p, rfv, "( %s ` t ) = %s" % (RX, RBt("G", "O", "X", "t")), [ct.H, ci.H])], "%s = %s" % (RT("t"), RBt("G", "O", "X", "t")))
    ri2 = ci.st("eqtrd", [ri1, ci.st("syl", [ti, p.st("iftrue", [], "( t e. O -> %s = ( G ` t ) )" % RBt("G", "O", "X", "t"))], "%s = ( G ` t )" % RBt("G", "O", "X", "t"))], "%s = ( G ` t )" % RT("t"))
    ai = ci.st("eqtr4d", [li, ri2], "%s = %s" % (LT("t"), RT("t")))
    # t not below O
    co = Ctx(p, (ct.t, "-. t e. O"))
    cho = ch + [co.H]
    tn = co.get("-. t e. O")
    olo, klo, tlo = up(p, ol, "O e. _om", [ct.H, co.H]), up(p, kl, "K e. _om", [ct.H, co.H]), up(p, tl, "t e. _om", [ct.H, co.H])
    sb = ksbge_at(p, co, "t", tlo, "O", olo, tn)
    ZS = "( KSb ` <. t , O >. )"
    zo, ze = co.st("simpld", [sb], "%s e. _om" % ZS), co.st("simprd", [sb], "( O +o %s ) = t" % ZS)
    lo0 = co.st("syl", [tn, p.st("iffalse", [], "( -. t e. O -> %s = ( %s ` %s ) )" % (LT("t"), UX, ZS))], "%s = ( %s ` %s )" % (LT("t"), UX, ZS))
    UB = lambda w: "if ( %s = K , (/) , ( X ` %s ) )" % (w, w)
    ufv = co.st("syl", [zo, K20D.fv_mpt(p, "w", UX, UB, ZS, p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("fvex", [], "( X ` %s ) e. _V" % ZS)], "%s e. _V" % UB(ZS)))],
                "( %s ` %s ) = %s" % (UX, ZS, UB(ZS)))
    lo = co.st("eqtrd", [lo0, ufv], "%s = %s" % (LT("t"), UB(ZS)))
    ro0 = up(p, rfv, "( %s ` t ) = %s" % (RX, RBt("G", "O", "X", "t")), [ct.H, co.H])
    ro1 = co.st("eqtrd", [ro0, co.st("syl", [tn, p.st("iffalse", [], "( -. t e. O -> %s = ( X ` %s ) )" % (RBt("G", "O", "X", "t"), ZS))], "%s = ( X ` %s )" % (RBt("G", "O", "X", "t"), ZS))],
                 "( %s ` t ) = ( X ` %s )" % (RX, ZS))
    can = co.st("syl3anc", [olo, zo, klo, p.st("nnacan", [], "( ( O e. _om /\\ %s e. _om /\\ K e. _om ) -> ( ( O +o %s ) = ( O +o K ) <-> %s = K ) )" % (ZS, ZS, ZS))], "( ( O +o %s ) = ( O +o K ) <-> %s = K )" % (ZS, ZS))
    eqt = co.st("eqeq1d", [ze], "( ( O +o %s ) = ( O +o K ) <-> t = ( O +o K ) )" % ZS)
    bb = co.st("bitr3d", [eqt, can], "( t = ( O +o K ) <-> %s = K )" % ZS)
    ro2 = co.st("ifbieq12d", [bb, co.st("a1i", [p.st("eqid", [], "(/) = (/)")], "(/) = (/)"), ro1], "%s = %s" % (RT("t"), UB(ZS)))
    ao = co.st("eqtr4d", [lo, ro2], "%s = %s" % (LT("t"), RT("t")))
    at = p.st("pm2.61dan", [ai, ao], "( %s -> %s = %s )" % (ct.H, LT("t"), RT("t")))
    mm = p.st("mpteq2dva", [at], "( %s -> ( t e. _om |-> %s ) = ( t e. _om |-> %s ) )" % (c.H, LT("t"), RT("t")))
    cl = p.st("cbvmptv", [p.st("!cong", [], "( u = t -> %s = %s )" % (LT("u"), LT("t")))], "%s = ( t e. _om |-> %s )" % (RB("G", "O", UX), LT("t")))
    cr = p.st("cbvmptv", [p.st("!cong", [], "( t = w -> %s = %s )" % (RT("t"), RT("w")))], "( t e. _om |-> %s ) = %s" % (RT("t"), UPDw(RX, "( O +o K )")))
    c.st("eqtrd", [c.st("eqtrd", [c.st("a1i", [cl], "%s = ( t e. _om |-> %s )" % (RB("G", "O", UX), LT("t"))), mm], "%s = ( t e. _om |-> %s )" % (RB("G", "O", UX), RT("t"))),
                   c.st("a1i", [cr], "( t e. _om |-> %s ) = %s" % (RT("t"), UPDw(RX, "( O +o K )")))], KRBUPD)
    p.done()


SHB = "A. t e. _om ( G ` ( O +o t ) ) = ( H ` t )"
KRBID_H = (("G e. %s" % D2, "O e. _om"), SHB)
KRBID = "%s = G" % RB("G", "O", "H")


def gen_krbid():
    p = P("krbid", "Rebasing a valuation onto its own base gives it back.")
    c = Ctx(p, KRBID_H)
    g = c.get
    B = lambda x: RBt("G", "O", "H", x)
    ct = Ctx(p, (c.t, "x e. _om"))
    ch = [c.H, ct.H]
    xl = ct.get("x e. _om")
    ci = Ctx(p, (ct.t, "x e. O"))
    ai = ci.st("syl", [ci.get("x e. O"), p.st("iftrue", [], "( x e. O -> %s = ( G ` x ) )" % B("x"))], "%s = ( G ` x )" % B("x"))
    co = Ctx(p, (ct.t, "-. x e. O"))
    cho = ch + [co.H]
    xn = co.get("-. x e. O")
    sb = ksbge_at(p, co, "x", up(p, xl, "x e. _om", [ct.H, co.H]), "O", up(p, g("O e. _om"), "O e. _om", cho), xn)
    ZS = "( KSb ` <. x , O >. )"
    zo, ze = co.st("simpld", [sb], "%s e. _om" % ZS), co.st("simprd", [sb], "( O +o %s ) = x" % ZS)
    b0 = co.st("syl", [xn, p.st("iffalse", [], "( -. x e. O -> %s = ( H ` %s ) )" % (B("x"), ZS))], "%s = ( H ` %s )" % (B("x"), ZS))
    sh = rsp_at(p, co, "t", ZS, "_om", lambda t: "( G ` ( O +o %s ) ) = ( H ` %s )" % (t, t), up(p, g(SHB), SHB, cho), zo)
    b1 = co.st("eqtr4d", [b0, sh], "%s = ( G ` ( O +o %s ) )" % (B("x"), ZS))
    ao = co.st("eqtrd", [b1, co.st("fveq2d", [ze], "( G ` ( O +o %s ) ) = ( G ` x )" % ZS)], "%s = ( G ` x )" % B("x"))
    at = p.st("pm2.61dan", [ai, ao], "( %s -> %s = ( G ` x ) )" % (ct.H, B("x")))
    mm = p.st("mpteq2dva", [at], "( %s -> ( x e. _om |-> %s ) = ( x e. _om |-> ( G ` x ) ) )" % (c.H, B("x")))
    cl = p.st("cbvmptv", [p.st("!cong", [], "( u = x -> %s = %s )" % (B("u"), B("x")))], "%s = ( x e. _om |-> %s )" % (RB("G", "O", "H"), B("x")))
    fn = c.st("syl", [c.st("syl", [g("G e. %s" % D2), p.st("elmapi", [], "( G e. %s -> G : _om --> LW )" % D2)], "G : _om --> LW"), p.st("ffn", [], "( G : _om --> LW -> G Fn _om )")], "G Fn _om")
    ge = c.st("sylib", [fn, p.st("dffn5", [], "( G Fn _om <-> G = ( x e. _om |-> ( G ` x ) ) )")], "G = ( x e. _om |-> ( G ` x ) )")
    c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cl], "%s = ( x e. _om |-> %s )" % (RB("G", "O", "H"), B("x"))), mm], "%s = ( x e. _om |-> ( G ` x ) )" % RB("G", "O", "H")), ge], KRBID)
    p.done()


R1O = "A. k e. N ( ( KSb ` <. N , suc k >. ) e. P -> E. a e. KEx E = %s )" % LIFTA("a", "( O +o k )")
KRBBL_H = (("E e. KEx", "O e. _om", "N e. _om"), (("S e. %s" % D1, "T e. %s" % D3), ("G e. %s" % D2, "H e. %s" % D2)), R1O)
KRBBL = "%s = %s" % (KI("E", W("S", RB("G", "O", BLg("H", "N", "P")), "T")), KI("E", W("S", RB("G", "O", "H"), "T")))


def gen_krbbl():
    p = P("krbbl", "The value of an expression that is a lift over each recursive position below ` N ` , offset by ` O ` , does not change when those positions of the base of a rebased valuation are blanked.")
    c = Ctx(p, KRBBL_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(KRBBL.split()) | {"b", "r", "k", "w", "t", "u", "v", "x", "z"}
    RV, KV, AV = pick(toks, 3)
    sS, sG, sH, sT, sE, sN, sO = g("S e. %s" % D1), g("G e. %s" % D2), g("H e. %s" % D2), g("T e. %s" % D3), g("E e. KEx"), g("N e. _om"), g("O e. _om")
    VAL = lambda b: KI("E", W("S", RB("G", "O", b), "T"))
    FF = "( b e. %s |-> %s )" % (D2, VAL("b"))
    fvF = lambda cx, x, xl: cx.st("syl", [xl, p.st("fvmpt", [p.st("!cong", [], "( b = %s -> %s = %s )" % (x, VAL("b"), VAL(x))), p.st("eqid", [], "%s = %s" % (FF, FF)), p.st("fvex", [], "%s e. _V" % VAL(x))],
                                                    "( %s e. %s -> ( %s ` %s ) = %s )" % (x, D2, FF, x, VAL(x)))], "( %s ` %s ) = %s" % (FF, x, VAL(x)))
    QK = lambda k: "( KSb ` <. N , suc %s >. ) e. P" % k
    BODYK = lambda r, k: "( %s -> ( %s ` %s ) = ( %s ` %s ) )" % (QK(k), FF, UPDw(r, k), FF, r)

    def pr(c2):
        def pk(c3):
            ch3 = [c.H, c2.H, c3.H]
            L = lambda lab, st: up(p, lab, st, ch3)
            rl, kl = up(p, c2.get("%s e. %s" % (RV, D2)), "%s e. %s" % (RV, D2), [c2.H, c3.H]), c3.get("%s e. N" % KV)
            ko = c3.st("syl2anc", [kl, L(sN, "N e. _om"), p.st("elnn", [], "( ( %s e. N /\\ N e. _om ) -> %s e. _om )" % (KV, KV))], "%s e. _om" % KV)
            ud = upd_d2(p, c3, RV, rl, KV, ko)
            OK = "( O +o %s )" % KV
            okl = c3.st("syl2anc", [L(sO, "O e. _om"), ko, p.st("nnacl", [], "( ( O e. _om /\\ %s e. _om ) -> %s e. _om )" % (KV, OK))], "%s e. _om" % OK)
            RG = RB("G", "O", RV)
            rgd = kasm.apply(p, c3, "krbd2", tinst(KRBD2_H, {"H": RV}), tsub(KRBD2, {"H": RV}), {"G e. %s" % D2: L(sG, "G e. %s" % D2), "%s e. %s" % (RV, D2): rl, "O e. _om": L(sO, "O e. _om")})
            ru = kasm.apply(p, c3, "krbupd", tinst(KRBUPD_H, {"K": KV}), tsub(KRBUPD, {"X": RV, "K": KV}), {"O e. _om": L(sO, "O e. _om"), "%s e. _om" % KV: ko})
            c4 = Ctx(p, (c3.t, QK(KV)))
            ch4 = ch3 + [c4.H]
            ex0 = rsp_at(p, c4, "k", KV, "N", lambda k: "( %s -> E. a e. KEx E = %s )" % (QK(k), LIFTA("a", "( O +o %s )" % k)), up(p, g(R1O), R1O, ch4), up(p, kl, "%s e. N" % KV, [c3.H, c4.H]))
            ex1 = c4.st("mpd", [c4.get(QK(KV)), ex0], "E. a e. KEx E = %s" % LIFTA("a", OK))
            ex2 = c4.st("sylib", [ex1, p.st("cbvrexvw", [p.st("!cong", [], "( a = %s -> ( E = %s <-> E = %s ) )" % (AV, LIFTA("a", OK), LIFTA(AV, OK)))],
                                                       "( E. a e. KEx E = %s <-> E. %s e. KEx E = %s )" % (LIFTA("a", OK), AV, LIFTA(AV, OK)))], "E. %s e. KEx E = %s" % (AV, LIFTA(AV, OK)))
            c5 = Ctx(p, (c4.t, ("%s e. KEx" % AV, "E = %s" % LIFTA(AV, OK))))
            ch5 = ch4 + [c5.H]
            L5 = lambda lab, st: up(p, lab, st, ch5)
            L35 = lambda lab, st: up(p, lab, st, [c3.H, c4.H, c5.H])
            UR = UPDw(RG, OK)
            HK = "( %s e. KEx /\\ ( %s e. _om /\\ (/) e. LW ) /\\ ( S e. %s /\\ %s e. %s /\\ T e. %s ) )" % (AV, OK, D1, RG, D2, D3)
            hk = c5.st("3jca", [c5.get("%s e. KEx" % AV), c5.st("jca", [L35(okl, "%s e. _om" % OK), c5.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( %s e. _om /\\ (/) e. LW )" % OK),
                                c5.st("3jca", [L5(sS, "S e. %s" % D1), L35(rgd, "%s e. %s" % (RG, D2)), L5(sT, "T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, RG, D2, D3))], HK)
            ki = c5.st("syl", [hk, p.st("kiind", [], "( %s -> %s = %s )" % (HK, KI(LIFTA(AV, OK), W("S", UR, "T")), KI(LIFTA(AV, OK), W("S", RG, "T"))))],
                       "%s = %s" % (KI(LIFTA(AV, OK), W("S", UR, "T")), KI(LIFTA(AV, OK), W("S", RG, "T"))))
            ke = c5.st("fveq2d", [c5.get("E = %s" % LIFTA(AV, OK))], "( KI ` E ) = ( KI ` %s )" % LIFTA(AV, OK))
            a1 = c5.st("fveq1d", [ke], "%s = %s" % (KI("E", W("S", UR, "T")), KI(LIFTA(AV, OK), W("S", UR, "T"))))
            a2 = c5.st("fveq1d", [ke], "%s = %s" % (KI("E", W("S", RG, "T")), KI(LIFTA(AV, OK), W("S", RG, "T"))))
            kk = c5.st("eqtr4d", [c5.st("eqtrd", [a1, ki], "%s = %s" % (KI("E", W("S", UR, "T")), KI(LIFTA(AV, OK), W("S", RG, "T")))), a2], "%s = %s" % (KI("E", W("S", UR, "T")), KI("E", W("S", RG, "T"))))
            RGU = RB("G", "O", UPDw(RV, KV))
            o1 = c5.st("opeq1d", [L35(ru, tsub(KRBUPD, {"X": RV, "K": KV}))], "<. %s , T >. = <. %s , T >." % (RGU, UR))
            o2 = c5.st("opeq2d", [o1], "<. S , <. %s , T >. >. = <. S , <. %s , T >. >." % (RGU, UR))
            vu0 = c5.st("fveq2d", [o2], "%s = %s" % (VAL(UPDw(RV, KV)), KI("E", W("S", UR, "T"))))
            vu = c5.st("eqtrd", [vu0, kk], "%s = %s" % (VAL(UPDw(RV, KV)), VAL(RV)))
            f1 = fvF(c5, UPDw(RV, KV), L35(ud, "%s e. %s" % (UPDw(RV, KV), D2)))
            f2 = fvF(c5, RV, L35(rl, "%s e. %s" % (RV, D2)))
            goal = "( %s ` %s ) = ( %s ` %s )" % (FF, UPDw(RV, KV), FF, RV)
            gg = c5.st("eqtr4d", [c5.st("eqtrd", [f1, vu], "( %s ` %s ) = %s" % (FF, UPDw(RV, KV), VAL(RV))), f2], goal)
            r5 = p.st("rexlimdvaa", [gg], "( %s -> ( E. %s e. KEx E = %s -> %s ) )" % (c4.H, AV, LIFTA(AV, OK), goal))
            g4 = c4.st("mpd", [ex2, r5], goal)
            return p.st("ex", [g4], "( %s -> %s )" % (c3.H, BODYK(RV, KV)))
        return ral_intro(p, c2, "k", KV, "N", lambda k: BODYK(RV, k), pk)
    KBLHF = tsub(KBLH, {"F": FF})
    hyp = ral_intro(p, c, "r", RV, D2, lambda r: "A. k e. N %s" % BODYK(r, "k"), pr)
    assert KBLHF == "A. r e. %s A. k e. N %s" % (D2, BODYK("r", "k"))
    bi = kasm.apply(p, c, "kblind", tinst(KBLIND_H, {"F": FF}), tsub(KBLIND, {"F": FF}), {KBLHF: hyp})
    BLV = BLg("H", "N", "P")
    from k34a import bl_d2
    bd = bl_d2(p, c, "H", sH, "N", "P")
    e1 = fvF(c, BLV, bd)
    e2 = fvF(c, "H", sH)
    c.st("eqtr3d", [e1, c.st("eqtrd", [bi, e2], "( %s ` %s ) = %s" % (FF, BLV, VAL("H")))], KRBBL)
    p.done()


if __name__ == "__main__":
    gen_ksbge()
    gen_krbd2()
    gen_krbupd()
    gen_krbid()
    gen_krbbl()
    open("k34c.msrc", "w").write("\n".join(kh.L) + "\n")
