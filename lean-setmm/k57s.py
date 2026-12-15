#!/usr/bin/env python3
"""Step 4e (k57, nineteenth part): the assignment of a structure's step.
kpyex: the projections' types are telescopes with ` P + 1 ` leading binder
types.  kvplw: the value ` KVp ` of a projection is a family over the
level valuations with values in ` LW ` .  kvpnm: it depends only on the
constants of the parameters' domains and the structure.  kupdpj: the
assignment that gives the projection names their values (made total) and
keeps the old values elsewhere.  Writes k57s.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import FD, W, KI, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, RC
from k16b import Pp, Is, As, US1, KLO
from k17c import us1_klo
from k19a import NM, PM, knmba_at
from k20d import W_, CV1, d3_of, fv_mpt, tval
import k16d as V
import k56a
from k56a import FPf, VPbody
import k57b
import k57g as KG
from k57g import GQ
from k57c import C0, NF, SPS
from k57h import NPk, NPF, PYJ, KVPJ, XK, sps_ex
import k57j
import k57p
import k57q
import k57r
from kasm import apply, build, tinst, tsub
del kh.L[:]

NS = "suc %s" % Pp
KVPu = lambda J, U: "( KVp ` <. D , <. N , <. %s , %s >. >. >. )" % (J, U)
KPYEX_H = ((("D e. _V", "N e. _V"), ("%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Is)),
           (("%s e. KEx" % As, KPS(As, Pp)), ("%s e. KEx" % C0, KPS(C0, NPF), CL(C0, "(/)"))), "A. j e. %s ( N ` j ) e. _om" % NF)
KPYEX = "A. c' e. %s ( %s e. KEx /\\ %s )" % (NF, PYJ("c'"), KPS(PYJ("c'"), NS))


def gen_kpyex():
    p = P("kpyex", "The types of a structure's projection constants are expressions with ` P + 1 ` leading binder types.")
    c = Ctx(p, KPYEX_H)
    g = c.get
    sP, sF = g("%s e. _om" % Pp), g("%s e. _om" % NF)
    pn = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPF))], "%s e. _om" % NPF)
    sp = c.st("syl", [sP, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (Pp, NS))], "%s e. _om" % NS)
    gqx = apply(p, c, "kgqex", KG.KGQEX_H, KG.KGQEX, {})
    gqc = apply(p, c, "kclgq", k57q.KCLGQ_H, k57q.KCLGQ, {})
    GK = "A. k e. %s ( %s ` k ) e. KEx" % (NPF, GQ)
    GC_ = "A. k e. %s %s" % (NPF, CL("( %s ` k )" % GQ, NS))
    cbv = lambda lab, F, T, body: c.st("sylib", [lab, p.st("cbvralvw", [p.st("!cong", [], "( a = k -> ( %s <-> %s ) )" % (body("a"), body("k")))], "( %s <-> %s )" % (F, T))], T)
    gqk = cbv(gqx, KG.KGQEX, GK, lambda v: "( %s ` %s ) e. KEx" % (GQ, v))
    gqck = cbv(gqc, k57q.KCLGQ, GC_, lambda v: CL("( %s ` %s )" % (GQ, v), NS))
    spk = sps_ex(p, c)

    def pb(cc):
        ch = [c.H, cc.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bN = cc.get("b e. %s" % NF)
        sPc, sFc = cc.get("%s e. _om" % Pp), cc.get("%s e. _om" % NF)
        bo = cc.st("syl2anc", [bN, sFc, p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NF, NF))], "b e. _om")
        PB = NPk("b")
        pb_ = cc.st("syl2anc", [sPc, bo, p.st("nnacl", [], "( ( %s e. _om /\\ b e. _om ) -> %s e. _om )" % (Pp, PB))], "%s e. _om" % PB)
        pbN = cc.st("mpbid", [bN, cc.st("syl3anc", [bo, sFc, sPc, p.st("nnaord", [], "( ( b e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( b e. %s <-> %s e. %s ) )" % (NF, Pp, NF, PB, NPF))],
                                        "( b e. %s <-> %s e. %s )" % (NF, PB, NPF))], "%s e. %s" % (PB, NPF))
        MT = {"A": C0, "G": GQ, "N": NPF, "I": NS, "J": PB}
        xd = apply(p, cc, "kcltyd", tinst(k57p.KCLTYD_H, MT), tsub(k57p.KCLTYD, MT), {"%s e. _om" % NPF: L(pn, "%s e. _om" % NPF),
                                                                                       "%s e. _V" % GQ: cc.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % GQ)], "%s e. _V" % GQ),
                                                                                       GK: L(gqk, GK), "%s e. _om" % NS: L(sp, "%s e. _om" % NS), GC_: L(gqck, GC_), "%s e. _om" % PB: pb_, "%s e. %s" % (PB, NPF): pbN})
        XKb = XK(PB)
        xK = cc.st("simpld", [xd], "%s e. KEx" % XKb)
        rK, kpR = k57q.rc_shape(p, cc, XKb, xK, L(spk, "%s e. KEx" % SPS), cc.get(KPS(As, Pp)))
        RCJ = RC(As, Pp, "<. 5o , <. %s , %s >. >." % (SPS, XKb))
        assert k56a.PY("D", "N", "b") == RCJ
        pv = cc.st("syl3anc", [cc.get("D e. _V"), cc.get("N e. _V"), bo, p.st("kpyval", [], "( ( D e. _V /\\ N e. _V /\\ b e. _om ) -> %s = %s )" % (PYJ("b"), RCJ))], "%s = %s" % (PYJ("b"), RCJ))
        k1, _ = rw(p, cc, rK, "%s e. KEx" % RCJ, cc.st("eqcomd", [pv], "%s = %s" % (RCJ, PYJ("b"))), RCJ, PYJ("b"))
        k2, _ = rw(p, cc, kpR, KPS(RCJ, NS), cc.st("eqcomd", [pv], "%s = %s" % (RCJ, PYJ("b"))), RCJ, PYJ("b"))
        return cc.st("jca", [k1, k2], "( %s e. KEx /\\ %s )" % (PYJ("b"), KPS(PYJ("b"), NS)))
    ral_intro(p, c, "c'", "b", NF, lambda k: "( %s e. KEx /\\ %s )" % (PYJ(k), KPS(PYJ(k), NS)), pb)
    p.done()


VB = lambda K, U: VPbody("D", "N", K, U)
CUS = lambda K, s, U: V.CUl(PYJ(K), NS, FPf(K), R0, s, U)
KVPLW_H = (("D e. _V", "N e. _V"), ("K e. _om", "U e. %s" % D3), ("%s e. KEx" % PYJ("K"), KPS(PYJ("K"), NS), "%s e. _om" % Pp))
KVPLW = "%s e. %s" % (KVPu("K", "U"), CV1)


def kvp_val(p, c, K, Kl, U, Ul):
    """( H -> KVp(D, N, K, U) = VPbody ) from D , N e. _V in the context"""
    return c.st("syl2anc", [c.st("jca", [c.get("D e. _V"), c.get("N e. _V")], "( D e. _V /\\ N e. _V )"), c.st("jca", [c.st("elexd", [Kl], "%s e. _V" % K), c.st("elexd", [Ul], "%s e. _V" % U)], "( %s e. _V /\\ %s e. _V )" % (K, U)),
                            p.st("kvpval", [], "( ( ( D e. _V /\\ N e. _V ) /\\ ( %s e. _V /\\ %s e. _V ) ) -> %s = %s )" % (K, U, KVPu(K, U), VB(K, U)))], "%s = %s" % (KVPu(K, U), VB(K, U)))


def gen_kvplw():
    p = P("kvplw", "The value of a projection constant is a family over the level valuations with values in ` LW ` .")
    c = Ctx(p, KVPLW_H)
    g = c.get
    kv = kvp_val(p, c, "K", g("K e. _om"), "U", g("U e. %s" % D3))
    assert VB("K", "U") == "( s e. %s |-> %s )" % (D1, CUS("K", "s", "U"))
    sp = c.st("syl", [g("%s e. _om" % Pp), p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (Pp, NS))], "%s e. _om" % NS)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    FPD = "%s e. %s" % (FPf("K"), FD)
    fpd = c.st("a1i", [p.st("kfpfd", [], FPD)], FPD)
    LWB = lambda v: "( %s ` %s ) e. LW" % (KVPu("K", "U"), v)

    def ps(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        sl = c2.get("l' e. %s" % D1)
        f0 = c2.st("fveq1d", [L(kv, "%s = %s" % (KVPu("K", "U"), VB("K", "U")))], "( %s ` l' ) = ( %s ` l' )" % (KVPu("K", "U"), VB("K", "U")))
        f1 = c2.st("syl", [sl, p.st("fvmpt", [p.st("!cong", [], "( s = l' -> %s = %s )" % (CUS("K", "s", "U"), CUS("K", "l'", "U"))), p.st("eqid", [], "%s = %s" % (VB("K", "U"), VB("K", "U"))),
                                              p.st("fvex", [], "%s e. _V" % CUS("K", "l'", "U"))], "( l' e. %s -> ( %s ` l' ) = %s )" % (D1, VB("K", "U"), CUS("K", "l'", "U")))],
                   "( %s ` l' ) = %s" % (VB("K", "U"), CUS("K", "l'", "U")))
        HC = "( %s e. _om /\\ ( ( ( l' e. %s /\\ U e. %s ) /\\ %s ) /\\ ( %s e. KEx /\\ %s e. %s ) ) /\\ %s )" % (NS, D1, D3, FPD, PYJ("K"), R0, D2, KPS(PYJ("K"), NS))
        hc = c2.st("3jca", [L(sp, "%s e. _om" % NS),
                            c2.st("jca", [c2.st("jca", [c2.st("jca", [sl, c2.get("U e. %s" % D3)], "( l' e. %s /\\ U e. %s )" % (D1, D3)), L(fpd, FPD)], "( ( l' e. %s /\\ U e. %s ) /\\ %s )" % (D1, D3, FPD)),
                                          c2.st("jca", [c2.get("%s e. KEx" % PYJ("K")), L(r0, "%s e. %s" % (R0, D2))], "( %s e. KEx /\\ %s e. %s )" % (PYJ("K"), R0, D2))],
                                   "( ( ( l' e. %s /\\ U e. %s ) /\\ %s ) /\\ ( %s e. KEx /\\ %s e. %s ) )" % (D1, D3, FPD, PYJ("K"), R0, D2)),
                            c2.get(KPS(PYJ("K"), NS))], HC)
        lw = c2.st("syl", [hc, p.st("kculwc", [], "( %s -> %s e. LW )" % (HC, CUS("K", "l'", "U")))], "%s e. LW" % CUS("K", "l'", "U"))
        return c2.st("eqeltrd", [c2.st("eqtrd", [f0, f1], "( %s ` l' ) = %s" % (KVPu("K", "U"), CUS("K", "l'", "U"))), lw], LWB("l'"))
    al = ral_intro(p, c, "s", "l'", D1, LWB, ps)
    HM = "( %s = %s /\\ A. s e. %s %s )" % (KVPu("K", "U"), VB("K", "U"), D1, LWB("s"))
    c.st("syl", [c.st("jca", [kv, al], HM), p.st("kmptlw", [], "( %s -> %s )" % (HM, KVPLW))], KVPLW)
    p.done()


KVPNM_H = ((("D e. _V", "N e. _V"), ("K e. _om", "u e. %s" % D3, "U e. %s" % D3)), ("Y e. %s" % PM, "A. o e. Y ( u ` o ) = ( U ` o )", "A. k e. %s %s" % (NS, NM(DM(PYJ("K"), "k"), "Y"))),
           ("%s e. KEx" % PYJ("K"), KPS(PYJ("K"), NS), "%s e. _om" % Pp))
KVPNM = "%s = %s" % (KVPu("K", "u"), KVPu("K", "U"))


def gen_kvpnm():
    p = P("kvpnm", "The value of a projection constant depends only on the values at the constants of its type's leading binder domains.")
    c = Ctx(p, KVPNM_H)
    g = c.get
    kvu = kvp_val(p, c, "K", g("K e. _om"), "u", g("u e. %s" % D3))
    kvU = kvp_val(p, c, "K", g("K e. _om"), "U", g("U e. %s" % D3))
    sp = c.st("syl", [g("%s e. _om" % Pp), p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (Pp, NS))], "%s e. _om" % NS)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    FPD = "%s e. %s" % (FPf("K"), FD)
    fpd = c.st("a1i", [p.st("kfpfd", [], FPD)], FPD)
    AG = "A. o e. Y ( u ` o ) = ( U ` o )"
    NMK = "A. k e. %s %s" % (NS, NM(DM(PYJ("K"), "k"), "Y"))
    c2 = Ctx(p, (c.t, "s e. %s" % D1))
    ch = [c.H, c2.H]
    L = lambda lab, st: up(p, lab, st, ch)
    HN = "( ( ( s e. %s /\\ %s ) /\\ ( u e. %s /\\ U e. %s ) /\\ ( Y e. %s /\\ %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s /\\ %s ) )" % (
        D1, FPD, D3, D3, PM, AG, PYJ("K"), NS, KPS(PYJ("K"), NS), R0, D2, NMK)
    hn = c2.st("jca", [c2.st("3jca", [c2.st("jca", [c2.get("s e. %s" % D1), L(fpd, FPD)], "( s e. %s /\\ %s )" % (D1, FPD)), c2.st("jca", [c2.get("u e. %s" % D3), c2.get("U e. %s" % D3)], "( u e. %s /\\ U e. %s )" % (D3, D3)),
                                      c2.st("jca", [c2.get("Y e. %s" % PM), c2.get(AG)], "( Y e. %s /\\ %s )" % (PM, AG))],
                                      "( ( s e. %s /\\ %s ) /\\ ( u e. %s /\\ U e. %s ) /\\ ( Y e. %s /\\ %s ) )" % (D1, FPD, D3, D3, PM, AG)),
                       c2.st("3jca", [c2.st("3jca", [c2.get("%s e. KEx" % PYJ("K")), L(sp, "%s e. _om" % NS), c2.get(KPS(PYJ("K"), NS))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (PYJ("K"), NS, KPS(PYJ("K"), NS))),
                                      L(r0, "%s e. %s" % (R0, D2)), c2.get(NMK)], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s /\\ %s )" % (PYJ("K"), NS, KPS(PYJ("K"), NS), R0, D2, NMK))], HN)
    cu = c2.st("syl", [hn, p.st("kcunm", [], "( %s -> %s = %s )" % (HN, CUS("K", "s", "u"), CUS("K", "s", "U")))], "%s = %s" % (CUS("K", "s", "u"), CUS("K", "s", "U")))
    mp = p.st("mpteq2dva", [cu], "( %s -> %s = %s )" % (c.H, VB("K", "u"), VB("K", "U")))
    c.st("eqtr4d", [c.st("eqtrd", [kvu, mp], "%s = %s" % (KVPu("K", "u"), VB("K", "U"))), kvU], KVPNM)
    p.done()


EXP = lambda x: "E. b' e. %s %s = ( N ` b' )" % (NF, x)
IOTP = lambda x: "( iota_ b' e. %s %s = ( N ` b' ) )" % (NF, x)
IF2b = lambda x: "if ( %s , %s , ( u ` %s ) )" % (EXP(x), W_(KVPu(IOTP(x), "u")), x)
U2 = "( a' e. _om |-> %s )" % IF2b("a'")
INJN = "A. j e. %s A. k e. %s ( ( N ` j ) = ( N ` k ) -> j = k )" % (NF, NF)
KUPDP_H = (("u e. %s" % D3, "Y e. %s" % PM), ("A. j e. %s ( N ` j ) e. _om" % NF, "A. d' e. %s -. ( N ` d' ) e. Y" % NF, INJN))
KUPC = lambda j: "( %s ` ( N ` %s ) ) = %s" % (U2, j, W_(KVPu(j, "u")))
KUPDP = "( %s e. %s /\\ A. j e. %s %s /\\ A. o e. Y ( %s ` o ) = ( u ` o ) )" % (U2, D3, NF, KUPC("j"), U2)


def gen_kupdp():
    p = P("kupdpj", "The assignment that gives a structure's projection names their values (made total) and keeps the old values elsewhere.")
    c = Ctx(p, KUPDP_H)
    g = c.get
    wl = lambda X: p.st("kwlw", [], "%s e. %s" % (W_(X), CV1))
    wv = lambda X: p.st("elexi", [wl(X)], "%s e. _V" % W_(X))
    vx_ = lambda x: p.st("ifex", [wv(KVPu(IOTP(x), "u")), p.st("fvex", [], "( u ` %s ) e. _V" % x)], "%s e. _V" % IF2b(x))
    fvx = lambda x: fv_mpt(p, "a'", U2, IF2b, x, vx_(x))

    def pv(c2):
        x = "a'"
        return c2.st("syl2anc", [c2.st("a1i", [wl(KVPu(IOTP(x), "u"))], "%s e. %s" % (W_(KVPu(IOTP(x), "u")), CV1)), tval(p, c2, c2.get("u e. %s" % D3), x, c2.get("a' e. _om"), "u"),
                                 p.st("ifcl", [], "( ( %s e. %s /\\ ( u ` %s ) e. %s ) -> %s e. %s )" % (W_(KVPu(IOTP(x), "u")), CV1, x, CV1, IF2b(x), CV1))], "%s e. %s" % (IF2b(x), CV1))
    d3 = d3_of(p, c, U2, "a'", IF2b, pv)
    CV = "m'"

    def pc(c2):
        mM = c2.get("%s e. %s" % (CV, NF))
        kw = rsp_at(p, c2, "j", CV, NF, lambda j: "( N ` %s ) e. _om" % j, c2.get("A. j e. %s ( N ` j ) e. _om" % NF), mM)
        K_ = "( N ` %s )" % CV
        f1 = c2.st("syl", [kw, fvx(K_)], "( %s ` %s ) = %s" % (U2, K_, IF2b(K_)))
        ex = c2.st("sylancl", [mM, p.st("eqid", [], "%s = %s" % (K_, K_)), p.st("rspcev", [p.st("!cong", [], "( b' = %s -> ( %s = ( N ` b' ) <-> %s = %s ) )" % (CV, K_, K_, K_))],
                                                                         "( ( %s e. %s /\\ %s = %s ) -> %s )" % (CV, NF, K_, K_, EXP(K_)))], EXP(K_))
        f3 = c2.st("syl", [ex, p.st("iftrue", [], "( %s -> %s = %s )" % (EXP(K_), IF2b(K_), W_(KVPu(IOTP(K_), "u"))))], "%s = %s" % (IF2b(K_), W_(KVPu(IOTP(K_), "u"))))
        cb = Ctx(p, (c2.t, "b' e. %s" % NF))
        bM = cb.get("b' e. %s" % NF)
        inj = rsp_at(p, cb, "k", "b'", NF, lambda k: "( %s = ( N ` %s ) -> %s = %s )" % (K_, k, CV, k),
                     rsp_at(p, cb, "j", CV, NF, lambda j: "A. k e. %s ( ( N ` %s ) = ( N ` k ) -> %s = k )" % (NF, j, j), cb.get(INJN), up(p, mM, "%s e. %s" % (CV, NF), [c2.H, cb.H])), bM)
        fw = cb.st("imbitrdi", [inj, p.st("eqcom", [], "( %s = b' <-> b' = %s )" % (CV, CV))], "( %s = ( N ` b' ) -> b' = %s )" % (K_, CV))
        bw0 = p.st("mpbiri", [p.st("eqid", [], "%s = %s" % (K_, K_)), p.st("!cong", [], "( b' = %s -> ( %s = ( N ` b' ) <-> %s = %s ) )" % (CV, K_, K_, K_))], "( b' = %s -> %s = ( N ` b' ) )" % (CV, K_))
        bi = cb.st("impbid", [fw, cb.st("a1i", [bw0], "( b' = %s -> %s = ( N ` b' ) )" % (CV, K_))], "( %s = ( N ` b' ) <-> b' = %s )" % (K_, CV))
        io = p.st("riota5", [mM, bi], "( %s -> %s = %s )" % (c2.H, IOTP(K_), CV))
        f4 = c2.st("syl", [io, p.st("!cong", [], "( %s = %s -> %s = %s )" % (IOTP(K_), CV, W_(KVPu(IOTP(K_), "u")), W_(KVPu(CV, "u"))))], "%s = %s" % (W_(KVPu(IOTP(K_), "u")), W_(KVPu(CV, "u"))))
        return c2.st("eqtrd", [c2.st("eqtrd", [f1, f3], "( %s ` %s ) = %s" % (U2, K_, W_(KVPu(IOTP(K_), "u")))), f4], KUPC(CV))
    rc = ral_intro(p, c, "j", CV, NF, KUPC, pc)

    def po(c2):
        oY = c2.get("o e. Y")
        yo = c2.st("syl", [c2.get("Y e. %s" % PM), p.st("elpwi", [], "( Y e. %s -> Y C_ _om )" % PM)], "Y C_ _om")
        oo = c2.st("sseldd", [yo, oY], "o e. _om")

        def pb(c3):
            nk = rsp_at(p, c3, "d'", "b'", NF, lambda j: "-. ( N ` %s ) e. Y" % j, c3.get("A. d' e. %s -. ( N ` d' ) e. Y" % NF), c3.get("b' e. %s" % NF))
            return c3.st("neneqd", [c3.st("syl2anc", [up(p, oY, "o e. Y", [c2.H, c3.H]), nk, p.st("nelne2", [], "( ( o e. Y /\\ -. ( N ` b' ) e. Y ) -> o =/= ( N ` b' ) )")], "o =/= ( N ` b' )")], "-. o = ( N ` b' )")
        rb = ral_intro(p, c2, "b'", "b'", NF, lambda b: "-. o = ( N ` %s )" % b, pb)
        nx = c2.st("sylib", [rb, p.st("ralnex", [], "( A. b' e. %s -. o = ( N ` b' ) <-> -. %s )" % (NF, EXP("o")))], "-. %s" % EXP("o"))
        f1 = c2.st("syl", [oo, fvx("o")], "( %s ` o ) = %s" % (U2, IF2b("o")))
        f3 = c2.st("syl", [nx, p.st("iffalse", [], "( -. %s -> %s = ( u ` o ) )" % (EXP("o"), IF2b("o")))], "%s = ( u ` o )" % IF2b("o"))
        return c2.st("eqtrd", [f1, f3], "( %s ` o ) = ( u ` o )" % U2)
    ro = ral_intro(p, c, "o", "o", "Y", lambda o: "( %s ` %s ) = ( u ` %s )" % (U2, o, o), po)
    c.st("3jca", [d3, rc, ro], KUPDP)
    p.done()


if __name__ == "__main__":
    gen_kpyex()
    gen_kvplw()
    gen_kvpnm()
    gen_kupdp()
    open("k57s.msrc", "w").write("\n".join(kh.L) + "\n")
