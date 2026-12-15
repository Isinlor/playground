#!/usr/bin/env python3
"""Step 4b (k34, discharging the semantic hypotheses of the environment
step, first part): blanking the recursive positions of a valuation one at
a time.  A class function ` F ` on valuations that keeps its value when a
recursive position below ` N ` is set to ` (/) ` keeps it at the valuation
with all the recursive positions below ` N ` blanked ( kblind ).  Writes
k34a.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import up
from k13c import ral_intro, rsp_at
import k20d as K20D
import kasm
from kasm import tinst, tsub
del kh.L[:]

UPDw = lambda r, k: "( w e. _om |-> if ( w = %s , (/) , ( %s ` w ) ) )" % (k, r)
KBLH = "A. r e. %s A. k e. N ( ( KSb ` <. N , suc k >. ) e. P -> ( F ` %s ) = ( F ` r ) )" % (D2, UPDw("r", "k"))
BLg = lambda h, n, rp, v="v": "( %s e. _om |-> if ( ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) e. %s ) , (/) , ( %s ` %s ) ) )" % (v, v, n, n, v, rp, h, v)
KBLIND_H = (("H e. %s" % D2, "N e. _om"), KBLH)
KBLIND = "( F ` %s ) = ( F ` H )" % BLg("H", "N", "P")
Qt = lambda t: "( KSb ` <. N , suc %s >. ) e. P" % t
BT = lambda m, t: "if ( ( %s e. %s /\\ %s ) , (/) , ( H ` %s ) )" % (t, m, Qt(t), t)
BLn = lambda m: "( u e. _om |-> %s )" % BT(m, "u")


def d2_of(p, c, F, var, body, prove_val, fresh="t"):
    """( H -> F e. D2 ) for F = ( var e. _om |-> body(var) ), prove_val(c2) gives ( c2.H -> body(fresh) e. LW ) in c2 = c + fresh e. _om"""
    al = ral_intro(p, c, var, fresh, "_om", lambda v: "%s e. LW" % body(v), prove_val)
    fm = c.st("sylib", [al, p.st("fmpt", [p.st("eqid", [], "%s = %s" % (F, F))], "( A. %s e. _om %s e. LW <-> %s : _om --> LW )" % (var, body(var), F))], "%s : _om --> LW" % F)
    eg = p.st("elmap", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V")], "( %s e. %s <-> %s : _om --> LW )" % (F, D2, F))
    return c.st("mpbird", [fm, c.st("a1i", [eg], "( %s e. %s <-> %s : _om --> LW )" % (F, D2, F))], "%s e. %s" % (F, D2))


def hval(p, c, Hl, x, xl, H="H"):
    """( c.H -> ( H ` x ) e. LW ) from H e. D2 and x e. _om"""
    return c.st("syl2anc", [c.st("syl", [Hl, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (H, D2, H))], "%s : _om --> LW" % H), xl,
                            p.st("ffvelcdm", [], "( ( %s : _om --> LW /\\ %s e. _om ) -> ( %s ` %s ) e. LW )" % (H, x, H, x))], "( %s ` %s ) e. LW" % (H, x))


def bln_d2(p, c, m, Hl):
    def pv(c2):
        hv = hval(p, c2, up(p, Hl, "H e. %s" % D2, [c.H, c2.H]), "t", c2.get("t e. _om"))
        return c2.st("syl2anc", [c2.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), hv,
                                 p.st("ifcl", [], "( ( (/) e. LW /\\ ( H ` t ) e. LW ) -> %s e. LW )" % BT(m, "t"))], "%s e. LW" % BT(m, "t"))
    return d2_of(p, c, BLn(m), "u", lambda u: BT(m, u), pv)


def gen_kblind():
    p = P("kblind", "A function of valuations that keeps its value when a recursive position below ` N ` is set to ` (/) ` keeps it when all the recursive positions below ` N ` are.")
    TA_t = ("H e. %s" % D2, KBLH)
    TA = tstr(TA_t)
    BOD = lambda m: "( %s C_ N -> ( F ` %s ) = ( F ` H ) )" % (m, BLn(m))
    PH = lambda m: "( %s -> %s )" % (TA, BOD(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    # the base: nothing blanked
    c0 = Ctx(p, TA_t)
    Hl0 = c0.get("H e. %s" % D2)
    nb = p.st("intnanr", [p.st("noel", [], "-. u e. (/)")], "-. ( u e. (/) /\\ %s )" % Qt("u"))
    b0 = p.st("ax-mp", [nb, p.st("iffalse", [], "( -. ( u e. (/) /\\ %s ) -> %s = ( H ` u ) )" % (Qt("u"), BT("(/)", "u")))], "%s = ( H ` u )" % BT("(/)", "u"))
    HU = "( u e. _om |-> ( H ` u ) )"
    e0 = p.st("mpteq2i", [b0], "%s = %s" % (BLn("(/)"), HU))
    fn = c0.st("syl", [c0.st("syl", [Hl0, p.st("elmapi", [], "( H e. %s -> H : _om --> LW )" % D2)], "H : _om --> LW"), p.st("ffn", [], "( H : _om --> LW -> H Fn _om )")], "H Fn _om")
    e1 = c0.st("sylib", [fn, p.st("dffn5", [], "( H Fn _om <-> H = %s )" % HU)], "H = %s" % HU)
    e2 = c0.st("eqtr4d", [c0.st("a1i", [e0], "%s = %s" % (BLn("(/)"), HU)), e1], "%s = H" % BLn("(/)"))
    e3 = c0.st("fveq2d", [e2], "( F ` %s ) = ( F ` H )" % BLn("(/)"))
    base = c0.st("a1d", [e3], BOD("(/)"))
    # the step
    c = Ctx(p, ((("n e. _om", PH("n")), TA_t), "suc n C_ N"))
    g = c.get
    Hl = g("H e. %s" % D2)
    ssn = c.st("sstrd", [c.st("a1i", [p.st("sssucid", [], "n C_ suc n")], "n C_ suc n"), g("suc n C_ N")], "n C_ N")
    ih0 = c.st("mpd", [c.get(TA), g(PH("n"))], BOD("n"))
    ih = c.st("mpd", [ssn, ih0], "( F ` %s ) = ( F ` H )" % BLn("n"))
    nN = c.st("syl", [g("suc n C_ N"), p.st("ax-mp", [p.st("vex", [], "n e. _V"), p.st("sucssel", [], "( n e. _V -> ( suc n C_ N -> n e. N ) )")], "( suc n C_ N -> n e. N )")], "n e. N")
    bD = bln_d2(p, c, "n", Hl)
    BLN, BLS = BLn("n"), BLn("suc n")
    TS = lambda t: BT("suc n", t)
    T0 = lambda t: BT("n", t)
    fv0 = lambda t: K20D.fv_mpt(p, "u", BLN, lambda u: BT("n", u), t,
                                 p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("fvex", [], "( H ` %s ) e. _V" % t)], "%s e. _V" % BT("n", t)))
    cbt = lambda m: p.st("cbvmptv", [p.st("!cong", [], "( u = t -> %s = %s )" % (BT(m, "u"), BT(m, "t")))], "%s = ( t e. _om |-> %s )" % (BLn(m), BT(m, "t")))

    def sucn_ne(cx, tl, nel):
        """( cx.H -> ( t e. suc n <-> t e. n ) ) from ( cx.H -> -. t = n )"""
        es = p.st("elsucg", [], "( t e. _V -> ( t e. suc n <-> ( t e. n \\/ t = n ) ) )")
        es1 = cx.st("a1i", [p.st("ax-mp", [p.st("vex", [], "t e. _V"), es], "( t e. suc n <-> ( t e. n \\/ t = n ) )")], "( t e. suc n <-> ( t e. n \\/ t = n ) )")
        bo = cx.st("syl", [nel, p.st("biorf", [], "( -. t = n -> ( t e. n <-> ( t = n \\/ t e. n ) ) )")], "( t e. n <-> ( t = n \\/ t e. n ) )")
        bo2 = cx.st("bitr4d", [bo, cx.st("a1i", [p.st("orcom", [], "( ( t e. n \\/ t = n ) <-> ( t = n \\/ t e. n ) )")], "( ( t e. n \\/ t = n ) <-> ( t = n \\/ t e. n ) )")], "( t e. n <-> ( t e. n \\/ t = n ) )")
        return cx.st("bitr4d", [es1, bo2], "( t e. suc n <-> t e. n )")

    def off_n(cx, ch):
        """in cx (with t e. _om and -. t = n): ( cx.H -> TS(t) = ( BLn(n) ` t ) )"""
        tl, nel = cx.get("t e. _om"), cx.get("-. t = n")
        sb = sucn_ne(cx, tl, nel)
        cb = cx.st("anbi1d", [sb], "( ( t e. suc n /\\ %s ) <-> ( t e. n /\\ %s ) )" % (Qt("t"), Qt("t")))
        ib = cx.st("ifbid", [cb], "%s = %s" % (TS("t"), T0("t")))
        fv = cx.st("syl", [tl, fv0("t")], "( %s ` t ) = %s" % (BLN, T0("t")))
        return cx.st("eqtr4d", [ib, fv], "%s = ( %s ` t )" % (TS("t"), BLN))

    UPT = "if ( t = n , (/) , ( %s ` t ) )" % BLN
    # the recursive case: BLn ( suc n ) is BLn ( n ) set to (/) at n
    cq = Ctx(p, (c.t, Qt("n")))

    def pq(ct):
        ce = Ctx(p, (ct.t, "t = n"))
        qn = up(p, cq.get(Qt("n")), Qt("n"), [cq.H, ct.H, ce.H])
        qt = ce.st("mpbird", [qn, ce.st("syl", [ce.get("t = n"), p.st("!cong", [], "( t = n -> ( %s <-> %s ) )" % (Qt("t"), Qt("n")))], "( %s <-> %s )" % (Qt("t"), Qt("n")))], Qt("t"))
        es = p.st("ax-mp", [p.st("vex", [], "t e. _V"), p.st("elsucg", [], "( t e. _V -> ( t e. suc n <-> ( t e. n \\/ t = n ) ) )")], "( t e. suc n <-> ( t e. n \\/ t = n ) )")
        ts = ce.st("mpbird", [ce.st("olcd", [ce.get("t = n")], "( t e. n \\/ t = n )"), ce.st("a1i", [es], "( t e. suc n <-> ( t e. n \\/ t = n ) )")], "t e. suc n")
        l = ce.st("syl", [ce.st("jca", [ts, qt], "( t e. suc n /\\ %s )" % Qt("t")), p.st("iftrue", [], "( ( t e. suc n /\\ %s ) -> %s = (/) )" % (Qt("t"), TS("t")))], "%s = (/)" % TS("t"))
        r = ce.st("syl", [ce.get("t = n"), p.st("iftrue", [], "( t = n -> %s = (/) )" % UPT)], "%s = (/)" % UPT)
        a = ce.st("eqtr4d", [l, r], "%s = %s" % (TS("t"), UPT))
        cn = Ctx(p, (ct.t, "-. t = n"))
        o = off_n(cn, None)
        r2 = cn.st("syl", [cn.get("-. t = n"), p.st("iffalse", [], "( -. t = n -> %s = ( %s ` t ) )" % (UPT, BLN))], "%s = ( %s ` t )" % (UPT, BLN))
        b = cn.st("eqtr4d", [o, r2], "%s = %s" % (TS("t"), UPT))
        return p.st("pm2.61dan", [a, b], "( %s -> %s = %s )" % (ct.H, TS("t"), UPT))

    def body_eq(cx, prove, rhs):
        ct = Ctx(p, (cx.t, "t e. _om"))
        lab = prove(ct)
        return p.st("mpteq2dva", [lab], "( %s -> ( t e. _om |-> %s ) = ( t e. _om |-> %s ) )" % (cx.H, TS("t"), rhs))
    mq = body_eq(cq, pq, UPT)
    UPW = UPDw(BLN, "n")
    cw = p.st("cbvmptv", [p.st("!cong", [], "( t = w -> %s = if ( w = n , (/) , ( %s ` w ) ) )" % (UPT, BLN))], "( t e. _om |-> %s ) = %s" % (UPT, UPW))
    eqA = cq.st("eqtrd", [cq.st("eqtrd", [cq.st("a1i", [cbt("suc n")], "%s = ( t e. _om |-> %s )" % (BLS, TS("t"))), mq], "%s = ( t e. _om |-> %s )" % (BLS, UPT)),
                          cq.st("a1i", [cw], "( t e. _om |-> %s ) = %s" % (UPT, UPW))], "%s = %s" % (BLS, UPW))
    chq = [c.H, cq.H]
    hy1 = rsp_at(p, cq, "r", BLN, D2, lambda r: "A. k e. N ( %s -> ( F ` %s ) = ( F ` %s ) )" % (Qt("k"), UPDw(r, "k"), r), up(p, g(KBLH), KBLH, chq), up(p, bD, "%s e. %s" % (BLN, D2), chq))
    hy2 = rsp_at(p, cq, "k", "n", "N", lambda k: "( %s -> ( F ` %s ) = ( F ` %s ) )" % (Qt(k), UPDw(BLN, k), BLN), hy1, up(p, nN, "n e. N", chq))
    hy = cq.st("mpd", [cq.get(Qt("n")), hy2], "( F ` %s ) = ( F ` %s )" % (UPW, BLN))
    gq = cq.st("eqtrd", [cq.st("eqtrd", [cq.st("fveq2d", [eqA], "( F ` %s ) = ( F ` %s )" % (BLS, UPW)), hy], "( F ` %s ) = ( F ` %s )" % (BLS, BLN)), up(p, ih, "( F ` %s ) = ( F ` H )" % BLN, chq)],
                   "( F ` %s ) = ( F ` H )" % BLS)
    # the other case: nothing changes
    cnq = Ctx(p, (c.t, "-. %s" % Qt("n")))

    def pnq(ct):
        ce = Ctx(p, (ct.t, "t = n"))
        nq = up(p, cnq.get("-. %s" % Qt("n")), "-. %s" % Qt("n"), [cnq.H, ct.H, ce.H])
        nqt = ce.st("mtbird", [nq, ce.st("syl", [ce.get("t = n"), p.st("!cong", [], "( t = n -> ( %s <-> %s ) )" % (Qt("t"), Qt("n")))], "( %s <-> %s )" % (Qt("t"), Qt("n")))], "-. %s" % Qt("t"))
        l = ce.st("syl", [ce.st("intnand", [nqt], "-. ( t e. suc n /\\ %s )" % Qt("t")), p.st("iffalse", [], "( -. ( t e. suc n /\\ %s ) -> %s = ( H ` t ) )" % (Qt("t"), TS("t")))], "%s = ( H ` t )" % TS("t"))
        r = ce.st("syl", [ce.st("intnand", [nqt], "-. ( t e. n /\\ %s )" % Qt("t")), p.st("iffalse", [], "( -. ( t e. n /\\ %s ) -> %s = ( H ` t ) )" % (Qt("t"), T0("t")))], "%s = ( H ` t )" % T0("t"))
        a = ce.st("eqtr4d", [l, r], "%s = %s" % (TS("t"), T0("t")))
        cn = Ctx(p, (ct.t, "-. t = n"))
        o = off_n(cn, None)
        fv = cn.st("syl", [cn.get("t e. _om"), fv0("t")], "( %s ` t ) = %s" % (BLN, T0("t")))
        b = cn.st("eqtrd", [o, fv], "%s = %s" % (TS("t"), T0("t")))
        return p.st("pm2.61dan", [a, b], "( %s -> %s = %s )" % (ct.H, TS("t"), T0("t")))
    mn = body_eq(cnq, pnq, T0("t"))
    eqB = cnq.st("eqtr4d", [cnq.st("eqtrd", [cnq.st("a1i", [cbt("suc n")], "%s = ( t e. _om |-> %s )" % (BLS, TS("t"))), mn], "%s = ( t e. _om |-> %s )" % (BLS, T0("t"))),
                            cnq.st("a1i", [cbt("n")], "%s = ( t e. _om |-> %s )" % (BLN, T0("t")))], "%s = %s" % (BLS, BLN))
    gn = cnq.st("eqtrd", [cnq.st("fveq2d", [eqB], "( F ` %s ) = ( F ` %s )" % (BLS, BLN)), up(p, ih, "( F ` %s ) = ( F ` H )" % BLN, [c.H, cnq.H])], "( F ` %s ) = ( F ` H )" % BLS)
    fin0 = p.st("pm2.61dan", [gq, gn], "( %s -> ( F ` %s ) = ( F ` H ) )" % (c.H, BLS))
    H0 = "( ( n e. _om /\\ %s ) /\\ %s )" % (PH("n"), TA)
    s1 = p.st("ex", [fin0], "( %s -> %s )" % (H0, BOD("suc n")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s3 = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PH("N"))
    cF = Ctx(p, KBLIND_H)
    a = cF.st("syl", [cF.get("N e. _om"), fin], PH("N"))
    hT = cF.st("jca", [cF.get("H e. %s" % D2), cF.get(KBLH)], TA)
    b = cF.st("mpd", [hT, a], BOD("N"))
    e = cF.st("mpi", [b, p.st("ssid", [], "N C_ N")], "( F ` %s ) = ( F ` H )" % BLn("N"))
    BLV = BLg("H", "N", "P")
    cv = p.st("cbvmptv", [p.st("!cong", [], "( u = v -> %s = %s )" % (BT("N", "u"), BT("N", "v")))], "%s = %s" % (BLn("N"), BLV))
    fe = cF.st("a1i", [p.st("fveq2i", [cv], "( F ` %s ) = ( F ` %s )" % (BLn("N"), BLV))], "( F ` %s ) = ( F ` %s )" % (BLn("N"), BLV))
    cF.st("eqtr3d", [fe, e], KBLIND)
    p.done()



# ------------------------------------------------------------------ kbliv
from k13b import KI, W
from k30y import pick
LIFTA = lambda a, k: "( ( KLift ` %s ) ` <. 1o , %s >. )" % (a, k)
R1H = lambda E, n, rp: "A. k e. %s ( ( KSb ` <. %s , suc k >. ) e. %s -> E. a e. KEx %s = %s )" % (n, n, rp, E, LIFTA("a", "k"))
KBLIV_H = (("E e. KEx", "N e. _om"), ("S e. %s" % D1, "G e. %s" % D2, "T e. %s" % D3), R1H("E", "N", "P"))
KBLIV = "%s = %s" % (KI("E", W("S", BLg("G", "N", "P"), "T")), KI("E", W("S", "G", "T")))


def upd_d2(p, c, r, rl, k, kl):
    """( c.H -> UPDw ( r , k ) e. D2 ) from r e. D2 and k e. _om"""
    U_ = UPDw(r, k)
    BU = lambda w: "if ( %s = %s , (/) , ( %s ` %s ) )" % (w, k, r, w)

    def pv(c2):
        hv = hval(p, c2, up(p, rl, "%s e. %s" % (r, D2), [c.H, c2.H]), "t", c2.get("t e. _om"), H=r)
        return c2.st("syl2anc", [c2.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), hv,
                                 p.st("ifcl", [], "( ( (/) e. LW /\\ ( %s ` t ) e. LW ) -> %s e. LW )" % (r, BU("t")))], "%s e. LW" % BU("t"))
    return d2_of(p, c, U_, "w", BU, pv)


def bl_d2(p, c, G, Gl, n, rp, v="v"):
    BV = lambda x: "if ( ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) e. %s ) , (/) , ( %s ` %s ) )" % (x, n, n, x, rp, G, x)

    def pv(c2):
        hv = hval(p, c2, up(p, Gl, "%s e. %s" % (G, D2), [c.H, c2.H]), "t", c2.get("t e. _om"), H=G)
        return c2.st("syl2anc", [c2.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), hv,
                                 p.st("ifcl", [], "( ( (/) e. LW /\\ ( %s ` t ) e. LW ) -> %s e. LW )" % (G, BV("t")))], "%s e. LW" % BV("t"))
    return d2_of(p, c, BLg(G, n, rp, v), v, BV, pv)


def gen_kbliv():
    p = P("kbliv", "The value of an expression that is a lift over each recursive position below ` N ` does not change when those positions are blanked.")
    c = Ctx(p, KBLIV_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(KBLIV.split()) | {"b", "r", "k", "w", "t", "u"}
    RV, KV, AV = pick(toks, 3)
    sS, sG, sT, sE, sN = g("S e. %s" % D1), g("G e. %s" % D2), g("T e. %s" % D3), g("E e. KEx"), g("N e. _om")
    FF = "( b e. %s |-> %s )" % (D2, KI("E", W("S", "b", "T")))
    fvF = lambda cx, x, xl: cx.st("syl", [xl, p.st("fvmpt", [p.st("!cong", [], "( b = %s -> %s = %s )" % (x, KI("E", W("S", "b", "T")), KI("E", W("S", x, "T")))),
                                                             p.st("eqid", [], "%s = %s" % (FF, FF)), p.st("fvex", [], "%s e. _V" % KI("E", W("S", x, "T")))],
                                                    "( %s e. %s -> ( %s ` %s ) = %s )" % (x, D2, FF, x, KI("E", W("S", x, "T"))))], "( %s ` %s ) = %s" % (FF, x, KI("E", W("S", x, "T"))))
    QK = lambda k: "( KSb ` <. N , suc %s >. ) e. P" % k
    BODYK = lambda r, k: "( %s -> ( %s ` %s ) = ( %s ` %s ) )" % (QK(k), FF, UPDw(r, k), FF, r)

    def pr(c2):
        def pk(c3):
            ch3 = [c.H, c2.H, c3.H]
            L = lambda lab, st: up(p, lab, st, ch3)
            rl, kl = up(p, c2.get("%s e. %s" % (RV, D2)), "%s e. %s" % (RV, D2), [c2.H, c3.H]), c3.get("%s e. N" % KV)
            ko = c3.st("syl2anc", [kl, L(sN, "N e. _om"), p.st("elnn", [], "( ( %s e. N /\\ N e. _om ) -> %s e. _om )" % (KV, KV))], "%s e. _om" % KV)
            ud = upd_d2(p, c3, RV, rl, KV, ko)
            c4 = Ctx(p, (c3.t, QK(KV)))
            ch4 = ch3 + [c4.H]
            ex0 = rsp_at(p, c4, "k", KV, "N", lambda k: "( %s -> E. a e. KEx E = %s )" % (QK(k), LIFTA("a", k)), up(p, g(R1H("E", "N", "P")), R1H("E", "N", "P"), ch4), up(p, kl, "%s e. N" % KV, [c3.H, c4.H]))
            ex1 = c4.st("mpd", [c4.get(QK(KV)), ex0], "E. a e. KEx E = %s" % LIFTA("a", KV))
            ex2 = c4.st("sylib", [ex1, p.st("cbvrexvw", [p.st("!cong", [], "( a = %s -> ( E = %s <-> E = %s ) )" % (AV, LIFTA("a", KV), LIFTA(AV, KV)))],
                                                       "( E. a e. KEx E = %s <-> E. %s e. KEx E = %s )" % (LIFTA("a", KV), AV, LIFTA(AV, KV)))], "E. %s e. KEx E = %s" % (AV, LIFTA(AV, KV)))
            c5 = Ctx(p, (c4.t, "%s e. KEx" % AV))
            c6 = Ctx(p, (c5.t, "E = %s" % LIFTA(AV, KV)))
            ch6 = ch4 + [c5.H, c6.H]
            L6 = lambda lab, st, fr: up(p, lab, st, ch6[ch6.index(fr):])
            ki = c6.st("syl", [c6.st("jca", [c6.st("jca", [up(p, c5.get("%s e. KEx" % AV), "%s e. KEx" % AV, [c5.H, c6.H]), c6.st("jca", [L6(ko, "%s e. _om" % KV, c3.H), c6.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( %s e. _om /\\ (/) e. LW )" % KV)],
                                                         "( %s e. KEx /\\ ( %s e. _om /\\ (/) e. LW ) )" % (AV, KV)),
                                                c6.st("3jca", [L6(sS, "S e. %s" % D1, c.H), L6(rl, "%s e. %s" % (RV, D2), c3.H), L6(sT, "T e. %s" % D3, c.H)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, RV, D2, D3))],
                                         "( ( %s e. KEx /\\ ( %s e. _om /\\ (/) e. LW ) ) /\\ ( S e. %s /\\ %s e. %s /\\ T e. %s ) )" % (AV, KV, D1, RV, D2, D3)),
                               p.st("3expa", [p.st("kiind", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ (/) e. LW ) /\\ ( S e. %s /\\ %s e. %s /\\ T e. %s ) ) -> %s = %s )" % (
                                   AV, KV, D1, RV, D2, D3, KI(LIFTA(AV, KV), W("S", UPDw(RV, KV), "T")), KI(LIFTA(AV, KV), W("S", RV, "T"))))],
                                    "( ( ( %s e. KEx /\\ ( %s e. _om /\\ (/) e. LW ) ) /\\ ( S e. %s /\\ %s e. %s /\\ T e. %s ) ) -> %s = %s )" % (
                                   AV, KV, D1, RV, D2, D3, KI(LIFTA(AV, KV), W("S", UPDw(RV, KV), "T")), KI(LIFTA(AV, KV), W("S", RV, "T"))))],
                       "%s = %s" % (KI(LIFTA(AV, KV), W("S", UPDw(RV, KV), "T")), KI(LIFTA(AV, KV), W("S", RV, "T"))))
            ke = c6.st("fveq2d", [c6.get("E = %s" % LIFTA(AV, KV))], "( KI ` E ) = ( KI ` %s )" % LIFTA(AV, KV))
            a1 = c6.st("fveq1d", [ke], "%s = %s" % (KI("E", W("S", UPDw(RV, KV), "T")), KI(LIFTA(AV, KV), W("S", UPDw(RV, KV), "T"))))
            a2 = c6.st("fveq1d", [ke], "%s = %s" % (KI("E", W("S", RV, "T")), KI(LIFTA(AV, KV), W("S", RV, "T"))))
            kk = c6.st("eqtr4d", [c6.st("eqtrd", [a1, ki], "%s = %s" % (KI("E", W("S", UPDw(RV, KV), "T")), KI(LIFTA(AV, KV), W("S", RV, "T")))), a2],
                       "%s = %s" % (KI("E", W("S", UPDw(RV, KV), "T")), KI("E", W("S", RV, "T"))))
            f1 = fvF(c6, UPDw(RV, KV), L6(ud, "%s e. %s" % (UPDw(RV, KV), D2), c3.H))
            f2 = fvF(c6, RV, L6(rl, "%s e. %s" % (RV, D2), c3.H))
            goal = "( %s ` %s ) = ( %s ` %s )" % (FF, UPDw(RV, KV), FF, RV)
            gg = c6.st("eqtr4d", [c6.st("eqtrd", [f1, kk], "( %s ` %s ) = %s" % (FF, UPDw(RV, KV), KI("E", W("S", RV, "T")))), f2], goal)
            r5 = p.st("rexlimdva", [p.st("ex", [gg], "( %s -> ( E = %s -> %s ) )" % (c5.H, LIFTA(AV, KV), goal))], "( %s -> ( E. %s e. KEx E = %s -> %s ) )" % (c4.H, AV, LIFTA(AV, KV), goal))
            g4 = c4.st("mpd", [ex2, r5], goal)
            return p.st("ex", [g4], "( %s -> %s )" % (c3.H, BODYK(RV, KV)))
        return ral_intro(p, c2, "k", KV, "N", lambda k: BODYK(RV, k), pk)
    KBLHF = tsub(KBLH, {"F": FF})
    hyp = ral_intro(p, c, "r", RV, D2, lambda r: "A. k e. N %s" % BODYK(r, "k"), pr)
    assert KBLHF == "A. r e. %s A. k e. N %s" % (D2, BODYK("r", "k"))
    m = {"F": FF, "H": "G"}
    bi = kasm.apply(p, c, "kblind", tinst(KBLIND_H, m), tsub(KBLIND, m), {KBLHF: hyp})
    BLV = BLg("G", "N", "P")
    bd = bl_d2(p, c, "G", sG, "N", "P")
    e1 = fvF(c, BLV, bd)
    e2 = fvF(c, "G", sG)
    c.st("eqtr3d", [e1, c.st("eqtrd", [bi, e2], "( %s ` %s ) = %s" % (FF, BLV, KI("E", W("S", "G", "T"))))], KBLIV)
    p.done()


if __name__ == "__main__":
    gen_kblind()
    gen_kbliv()
    open("k34a.msrc", "w").write("\n".join(kh.L) + "\n")
