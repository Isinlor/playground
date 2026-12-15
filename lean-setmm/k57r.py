#!/usr/bin/env python3
"""Step 4e (k57, eighteenth part): the constants of the structure's new
types and entries.  knmkt, knmtyd: k14's instantiated type of a
telescope, and its first binder domain, mention only constants of the
telescope and of the arguments; knmgq: those of the arguments ` GQ ` are
the projection names; knmpy: the projections' types ` KPy ` mention the
parameters' constants, the structure, the constructor's constants and the
projection names; knmmk: the eta entry's spine mentions those of its head
and the projection names; knmee, knmpr: the eta entry and the reduction
entries.  Writes k57r.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, RC
from k16b import Pp, Is, As, US1, KLO
from k17c import us1_klo
from k19a import NM, NMv, PM, nm_eq, nm_split, knmrc_at, knmba_at, knmpl_at, knmtel_at, NTELR
import k56a
import k57g as KG
from k57g import GQ, GQb, BVs, PJs, gq_at
from k57c import C0, NF, SPS
from k57h import NPk, NPF, PYJ, XK, sps_ex
import k57j
import k57k
from k57k import SQ, APP, sq_suc, ind_step_ctx, finish_ind
import k57l
import k57m
import k57n
import k57o
import k57p
from k57p import BTH, KT, XKT, ty_shape, pi_parts
import k57q
from kasm import apply, build, tinst, tsub
del kh.L[:]

KSB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)
NS = "suc %s" % Pp
IC = k57j.IC
K0 = k57l.K0
MK0 = k57n.MK0
YP = "Y e. %s" % PM


def co_nm(p, c, nm, inl):
    """( H -> NM(<. 2o , <. nm , US1 >. >., Y) ) from ( H -> nm e. Y )"""
    X = "<. 2o , <. %s , %s >. >." % (nm, US1)
    IFB = "if ( %s e. Y , 1o , (/) )" % nm
    e = c.st("syl", [c.get(YP), p.st("knmcv", [p.st("fvex", [], "%s e. _V" % nm), p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % US1)], "( %s -> %s = %s )" % (YP, NMv(X, "Y"), IFB))], "%s = %s" % (NMv(X, "Y"), IFB))
    return c.st("eqtrd", [e, c.st("iftrued", [inl], "%s = 1o" % IFB)], NM(X, "Y"))


def bv_nm(p, c, i, iv):
    """( H -> NM(<. (/) , i >., Y) ) ; iv a closed label of i e. _V"""
    return c.st("syl", [c.get(YP), p.st("knmbv", [iv], "( %s -> %s )" % (YP, NM("<. (/) , %s >." % i, "Y")))], NM("<. (/) , %s >." % i, "Y"))


def pi_nm(p, c, X, xK, top, nmX):
    """( NM(A, Y) , NM(B, Y) ) for the domain and body of a Pi X whose constants are in Y"""
    eq, aK, bK, A_, B_, PIW = pi_parts(p, c, X, xK, top)
    cp = c.st("mpbid", [nmX, nm_eq(p, c, eq, X, PIW, "Y")], NM(PIW, "Y"))
    ns = nm_split(p, c, "5o", A_, B_, "Y", c.get(YP), p.st("fvex", [], "%s e. _V" % A_), p.st("fvex", [], "%s e. _V" % B_))
    both = c.st("mpbid", [cp, ns], "( %s /\\ %s )" % (NM(A_, "Y"), NM(B_, "Y")))
    return c.st("simpld", [both], NM(A_, "Y")), c.st("simprd", [both], NM(B_, "Y")), aK, bK, A_, B_


NTH = (("G e. _V", "A. k e. N ( G ` k ) e. KEx"), (YP, NM("A", "Y"), "A. k e. N %s" % NM("( G ` k )", "Y")))
KNMTY_H = (BTH, NTH, ("J e. _om", "J C_ N"))
KNMTY = NM(KT("J"), "Y")


def gen_knmty():
    p = P("knmkt", "Instantiating the first ` J ` binders of a closed telescope by arguments with constants in ` Y ` gives a type with constants in ` Y ` when the telescope's are.")
    BH = (BTH, NTH)
    PH = lambda m: "( %s -> ( %s C_ N -> %s ) )" % (tstr(BH), m, NM(KT(m), "Y"))
    c = Ctx(p, BH)
    g = c.get
    k0 = c.st("syl2anc", [c.st("elexd", [g("A e. KEx")], "A e. _V"), g("G e. _V"), p.st("kty0p", [], "( ( A e. _V /\\ G e. _V ) -> %s = A )" % KT("(/)"))], "%s = A" % KT("(/)"))
    b0 = c.st("mpbird", [g(NM("A", "Y")), nm_eq(p, c, k0, KT("(/)"), "A", "Y")], NM(KT("(/)"), "Y"))
    c1, c2, c3, sn, nN, nsN, ih = ind_step_ctx(p, PH, BH, "N")
    g3 = c3.get
    tyK, top = ty_shape(p, c3, "n", sn, nsN, nN)
    nmA_, nmB, dK, bK, A_, B_ = pi_nm(p, c3, KT("n"), tyK, top, ih)
    gK = rsp_at(p, c3, "k", "n", "N", lambda k: "( G ` %s ) e. KEx" % k, g3("A. k e. N ( G ` k ) e. KEx"), nN)
    gN = rsp_at(p, c3, "k", "n", "N", lambda k: NM("( G ` %s )" % k, "Y"), g3("A. k e. N %s" % NM("( G ` k )", "Y")), nN)
    INS = "( ( KInst ` %s ) ` <. ( G ` n ) , (/) >. )" % B_
    HI = "( ( %s e. KEx /\\ ( G ` n ) e. KEx ) /\\ ( Y e. %s /\\ (/) e. _om ) /\\ ( %s /\\ %s ) )" % (B_, PM, NM(B_, "Y"), NM("( G ` n )", "Y"))
    ki = c3.st("syl3anc", [c3.st("jca", [bK, gK], "( %s e. KEx /\\ ( G ` n ) e. KEx )" % B_), c3.st("jca", [g3(YP), c3.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( Y e. %s /\\ (/) e. _om )" % PM),
                           c3.st("jca", [nmB, gN], "( %s /\\ %s )" % (NM(B_, "Y"), NM("( G ` n )", "Y"))), p.st("knminst", [], "( %s -> %s )" % (HI, NM(INS, "Y")))], NM(INS, "Y"))
    ts = c3.st("syl2anc", [c3.st("jca", [c3.st("elexd", [g3("A e. KEx")], "A e. _V"), g3("G e. _V")], "( A e. _V /\\ G e. _V )"), sn,
                           p.st("ktysucp", [], "( ( ( A e. _V /\\ G e. _V ) /\\ n e. _om ) -> %s = %s )" % (KT("suc n"), INS))], "%s = %s" % (KT("suc n"), INS))
    st = c3.st("mpbird", [ki, nm_eq(p, c3, ts, KT("suc n"), INS, "Y")], NM(KT("suc n"), "Y"))
    PHs = PH("suc n")
    s1 = p.st("ex", [st], "( %s -> ( suc n C_ N -> %s ) )" % (c2.H, NM(KT("suc n"), "Y")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PHs))
    s3 = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PHs))
    b = p.st("a1d", [b0], PH("(/)"))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "J")]
    fn = p.st("finds", f + [b, s3], "( J e. _om -> %s )" % PH("J"))
    cf = Ctx(p, KNMTY_H)
    bh = build(p, cf, BH, {})
    r = cf.st("mpd", [bh, cf.st("syl", [cf.get("J e. _om"), fn], PH("J"))], "( J C_ N -> %s )" % KNMTY)
    cf.st("mpd", [cf.get("J C_ N"), r], KNMTY)
    p.done()


KNMTYD_H = (BTH, NTH, ("J e. _om", "J e. N"))
KNMTYD = NM(XKT("J"), "Y")


def gen_knmtyd():
    p = P("knmtyd", "The first binder domain of a closed telescope with its first ` J ` binders instantiated by arguments with constants in ` Y ` has constants in ` Y ` when the telescope's are.")
    c = Ctx(p, KNMTYD_H)
    g = c.get
    jN = g("J e. N")
    jss = c.st("syl2anc", [c.st("syl", [g("N e. _om"), p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), jN, p.st("ordelss", [], "( ( Ord N /\\ J e. N ) -> J C_ N )")], "J C_ N")
    nm = apply(p, c, "knmkt", KNMTY_H, KNMTY, {"J C_ N": jss})
    tyK, top = ty_shape(p, c, "J", g("J e. _om"), jss, jN)
    nA, nB, aK, bK, A_, B_ = pi_nm(p, c, KT("J"), tyK, top, nm)
    assert A_ == XKT("J")
    c.st("simpld", [c.st("jca", [nA, nB], "( %s /\\ %s )" % (NM(A_, "Y"), NM(B_, "Y")))], KNMTYD)
    p.done()


KNMGQ_H = (("%s e. _om" % Pp, "%s e. _om" % NF), ("A. j e. %s ( N ` j ) e. _om" % NF, YP, "A. j e. %s ( N ` j ) e. Y" % NF))
KNMGQ = "A. a e. %s %s" % (NPF, NM("( %s ` a )" % GQ, "Y"))


def gen_knmgq():
    p = P("knmgq", "The constants of the arguments that instantiate the constructor's type in a projection's type are projection names.")
    c = Ctx(p, KNMGQ_H)
    sP, sF = c.get("%s e. _om" % Pp), c.get("%s e. _om" % NF)
    NMJ = "A. j e. %s ( N ` j ) e. _om" % NF
    NMY = "A. j e. %s ( N ` j ) e. Y" % NF
    pn = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPF))], "%s e. _om" % NPF)
    sp = c.st("syl", [sP, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (Pp, NS))], "%s e. _om" % NS)

    def pb(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bN = c2.get("b e. %s" % NPF)
        bo = c2.st("syl2anc", [bN, L(pn, "%s e. _om" % NPF), p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NPF, NPF))], "b e. _om")
        fv = gq_at(p, c2, "b", bo)
        c3 = Ctx(p, (c2.t, "b e. %s" % Pp))
        KS = KSB(Pp, "b")
        bvn = bv_nm(p, c3, KS, p.st("fvex", [], "%s e. _V" % KS))
        it = c3.st("iftrued", [c3.get("b e. %s" % Pp)], "%s = %s" % (GQb("b"), BVs(KS)))
        r3 = c3.st("mpbird", [bvn, nm_eq(p, c3, it, GQb("b"), BVs(KS), "Y")], NM(GQb("b"), "Y"))
        c4 = Ctx(p, (c2.t, "-. b e. %s" % Pp))
        ch4 = ch + [c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        M = KSB("b", Pp)
        ge = c4.st("syl3anc", [L4(sP, "%s e. _om" % Pp), up(p, bo, "b e. _om", [c2.H, c4.H]), c4.get("-. b e. %s" % Pp),
                               p.st("ksbge", [], "( ( %s e. _om /\\ b e. _om /\\ -. b e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = b ) )" % (Pp, Pp, M, Pp, M))], "( %s e. _om /\\ ( %s +o %s ) = b )" % (M, Pp, M))
        mo = c4.st("simpld", [ge], "%s e. _om" % M)
        pmN = c4.st("eqeltrd", [c4.st("simprd", [ge], "( %s +o %s ) = b" % (Pp, M)), up(p, bN, "b e. %s" % NPF, [c2.H, c4.H])], "( %s +o %s ) e. %s" % (Pp, M, NPF))
        mN = c4.st("mpbird", [pmN, c4.st("syl3anc", [mo, L4(sF, "%s e. _om" % NF), L4(sP, "%s e. _om" % Pp), p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. %s ) )" % (M, NF, Pp, M, NF, Pp, M, NPF))],
                                             "( %s e. %s <-> ( %s +o %s ) e. %s )" % (M, NF, Pp, M, NPF))], "%s e. %s" % (M, NF))
        nmM = rsp_at(p, c4, "j", M, NF, lambda j: "( N ` %s ) e. _om" % j, c4.get(NMJ), mN)
        nyM = rsp_at(p, c4, "j", M, NF, lambda j: "( N ` %s ) e. Y" % j, c4.get(NMY), mN)
        PC = "<. 2o , <. ( N ` %s ) , %s >. >." % (M, US1)
        pcK = c4.st("syl2anc", [nmM, c4.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( ( N ` %s ) e. _om /\\ %s e. %s ) -> %s e. KEx )" % (M, US1, KLO, PC))], "%s e. KEx" % PC)
        pjn = knmba_at(p, c4, PC, pcK, NS, L4(sp, "%s e. _om" % NS), "(/)", c4.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), "Y", c4.get(YP), co_nm(p, c4, "( N ` %s )" % M, nyM))
        assert PJs(M) == "( ( KBa ` <. %s , %s >. ) ` (/) )" % (PC, NS)
        itf = c4.st("iffalsed", [c4.get("-. b e. %s" % Pp)], "%s = %s" % (GQb("b"), PJs(M)))
        r4 = c4.st("mpbird", [pjn, nm_eq(p, c4, itf, GQb("b"), PJs(M), "Y")], NM(GQb("b"), "Y"))
        r = p.st("pm2.61dan", [r3, r4], "( %s -> %s )" % (c2.H, NM(GQb("b"), "Y")))
        return c2.st("mpbird", [r, nm_eq(p, c2, fv, "( %s ` b )" % GQ, GQb("b"), "Y")], NM("( %s ` b )" % GQ, "Y"))
    ral_intro(p, c, "a", "b", NPF, lambda a: NM("( %s ` %s )" % (GQ, a), "Y"), pb)
    p.done()


def sps_nm(p, c, isy):
    """( H -> ( IC e. KEx , NM(SPS, Y) ) ) from Is e. Y ( Is , P e. _om in the context )"""
    ick = c.st("syl2anc", [c.get("%s e. _om" % Is), c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Is, US1, KLO, IC))], "%s e. KEx" % IC)
    return ick, knmba_at(p, c, IC, ick, Pp, c.get("%s e. _om" % Pp), "(/)", c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), "Y", c.get(YP), co_nm(p, c, Is, isy))


def pi_nm2(p, c, Y_, nY, X, nX):
    """( H -> NM(PI(Y_, X), Y) ) from NM(Y_, Y) and NM(X, Y)"""
    Z = "<. 5o , <. %s , %s >. >." % (Y_, X)
    ns = nm_split(p, c, "5o", Y_, X, "Y", c.get(YP), k57q.xv(p, Y_), k57q.xv(p, X))
    return c.st("mpbird", [c.st("jca", [nY, nX], "( %s /\\ %s )" % (NM(Y_, "Y"), NM(X, "Y"))), ns], NM(Z, "Y"))


NMDA = "A. o e. %s %s" % (Pp, NM(DM(As, "o"), "Y"))
KNMPY_H = ((("D e. _V", "N e. _V"), ("%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Is)),
           (("%s e. KEx" % As, KPS(As, Pp), NMDA), ("%s e. KEx" % C0, KPS(C0, NPF), CL(C0, "(/)"))),
           ("A. j e. %s ( N ` j ) e. _om" % NF, (YP, NM(C0, "Y")), ("%s e. Y" % Is, "A. j e. %s ( N ` j ) e. Y" % NF)))
KNMPY = "A. k e. %s %s" % (NF, NM(PYJ("k"), "Y"))


def gen_knmpy():
    p = P("knmpy", "The types of a structure's projection constants mention only the constants of the parameters' domains and of the constructor's type, the structure and the projection names.")
    c = Ctx(p, KNMPY_H)
    g = c.get
    sP, sF = g("%s e. _om" % Pp), g("%s e. _om" % NF)
    pn = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPF))], "%s e. _om" % NPF)
    sp = c.st("syl", [sP, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (Pp, NS))], "%s e. _om" % NS)
    gqx = apply(p, c, "kgqex", KG.KGQEX_H, KG.KGQEX, {})
    gqc = apply(p, c, "kclgq", k57q.KCLGQ_H, k57q.KCLGQ, {})
    gqn = apply(p, c, "knmgq", KNMGQ_H, KNMGQ, {})
    GK = "A. k e. %s ( %s ` k ) e. KEx" % (NPF, GQ)
    GC_ = "A. k e. %s %s" % (NPF, CL("( %s ` k )" % GQ, NS))
    GN = "A. k e. %s %s" % (NPF, NM("( %s ` k )" % GQ, "Y"))
    cbv = lambda lab, F, T, body: c.st("sylib", [lab, p.st("cbvralvw", [p.st("!cong", [], "( a = k -> ( %s <-> %s ) )" % (body("a"), body("k")))], "( %s <-> %s )" % (F, T))], T)
    gqk = cbv(gqx, KG.KGQEX, GK, lambda v: "( %s ` %s ) e. KEx" % (GQ, v))
    gqck = cbv(gqc, k57q.KCLGQ, GC_, lambda v: CL("( %s ` %s )" % (GQ, v), NS))
    gqnk = cbv(gqn, KNMGQ, GN, lambda v: NM("( %s ` %s )" % (GQ, v), "Y"))
    ick, sN = sps_nm(p, c, g("%s e. Y" % Is))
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
        GQV = cc.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % GQ)], "%s e. _V" % GQ)
        MT = {"A": C0, "G": GQ, "N": NPF, "I": NS, "J": PB}
        xd = apply(p, cc, "kcltyd", tinst(k57p.KCLTYD_H, MT), tsub(k57p.KCLTYD, MT), {"%s e. _om" % NPF: L(pn, "%s e. _om" % NPF), "%s e. _V" % GQ: GQV,
                                                                                       GK: L(gqk, GK), "%s e. _om" % NS: L(sp, "%s e. _om" % NS), GC_: L(gqck, GC_), "%s e. _om" % PB: pb_, "%s e. %s" % (PB, NPF): pbN})
        XKb = XK(PB)
        xK = cc.st("simpld", [xd], "%s e. KEx" % XKb)
        MN = {"A": C0, "G": GQ, "N": NPF, "J": PB}
        xn = apply(p, cc, "knmtyd", tinst(KNMTYD_H, MN), tsub(KNMTYD, MN), {"%s e. _om" % NPF: L(pn, "%s e. _om" % NPF), "%s e. _V" % GQ: GQV, GK: L(gqk, GK), GN: L(gqnk, GN),
                                                                            "%s e. _om" % PB: pb_, "%s e. %s" % (PB, NPF): pbN})
        assert tsub(KNMTYD, MN) == NM(XKb, "Y")
        ZP = "<. 5o , <. %s , %s >. >." % (SPS, XKb)
        BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (SPS, XKb, SPS, XKb, ZP)
        zK = cc.st("simp3d", [cc.st("syl2anc", [L(spk, "%s e. KEx" % SPS), xK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (SPS, XKb, BIN))], BIN)], "%s e. KEx" % ZP)
        zN = pi_nm2(p, cc, SPS, L(sN, NM(SPS, "Y")), XKb, xn)
        rcb = knmrc_at(p, cc, As, cc.get("%s e. KEx" % As), Pp, sPc, cc.get(KPS(As, Pp)), ZP, zK, "Y", cc.get(YP))
        RCJ = RC(As, Pp, ZP)
        rn = cc.st("mpbird", [cc.st("jca", [cc.get(NMDA), zN], "( %s /\\ %s )" % (NMDA, NM(ZP, "Y"))), rcb], NM(RCJ, "Y"))
        assert k56a.PY("D", "N", "b") == RCJ
        pv = cc.st("syl3anc", [cc.get("D e. _V"), cc.get("N e. _V"), bo, p.st("kpyval", [], "( ( D e. _V /\\ N e. _V /\\ b e. _om ) -> %s = %s )" % (PYJ("b"), RCJ))], "%s = %s" % (PYJ("b"), RCJ))
        return cc.st("mpbird", [rn, nm_eq(p, cc, pv, PYJ("b"), RCJ, "Y")], NM(PYJ("b"), "Y"))
    ral_intro(p, c, "k", "b", NF, lambda k: NM(PYJ(k), "Y"), pb)
    p.done()


KNMMK_H = (("A e. KEx", "%s e. _om" % Pp, "M e. _om"), ("A. j e. M ( N ` j ) e. _om", YP), (NM("A", "Y"), "A. j e. M ( N ` j ) e. Y"))
KNMMK = NM(SQ("A", "M"), "Y")


def gen_knmmk():
    p = P("knmmk", "An expression applied to the projections applied to the parameters and a bound variable mentions only its own constants and the projection names.")
    BH = KNMMK_H
    PH = lambda m: "( %s -> ( %s C_ M -> %s ) )" % (tstr(BH), m, NM(SQ("A", m), "Y"))
    c = Ctx(p, BH)
    g = c.get
    av = c.st("elexd", [g("A e. KEx")], "A e. _V")
    b0 = c.st("mpbird", [g(NM("A", "Y")), nm_eq(p, c, k57k.sq0(p, c, "A", av), SQ("A", "(/)"), "A", "Y")], NM(SQ("A", "(/)"), "Y"))
    c1, c2, c3, sn, nN, nsN, ih = ind_step_ctx(p, PH, BH, "M")
    g3 = c3.get
    X, Y_ = SQ("A", "n"), PJs("n")
    nm = rsp_at(p, c3, "j", "n", "M", lambda j: "( N ` %s ) e. _om" % j, g3("A. j e. M ( N ` j ) e. _om"), nN)
    ny = rsp_at(p, c3, "j", "n", "M", lambda j: "( N ` %s ) e. Y" % j, g3("A. j e. M ( N ` j ) e. Y"), nN)
    PC = "<. 2o , <. ( N ` n ) , %s >. >." % US1
    pcK = c3.st("syl2anc", [nm, c3.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( ( N ` n ) e. _om /\\ %s e. %s ) -> %s e. KEx )" % (US1, KLO, PC))], "%s e. KEx" % PC)
    sp = c3.st("syl", [g3("%s e. _om" % Pp), p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (Pp, NS))], "%s e. _om" % NS)
    pjn = knmba_at(p, c3, PC, pcK, NS, sp, "(/)", c3.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), "Y", g3(YP), co_nm(p, c3, "( N ` n )", ny))
    ns = nm_split(p, c3, "3o", X, Y_, "Y", g3(YP), p.st("fvex", [], "%s e. _V" % X), p.st("fvex", [], "%s e. _V" % Y_))
    ap = c3.st("mpbird", [c3.st("jca", [ih, pjn], "( %s /\\ %s )" % (NM(X, "Y"), NM(Y_, "Y"))), ns], NM(APP(X, Y_), "Y"))
    st = c3.st("mpbird", [ap, nm_eq(p, c3, sq_suc(p, c3, "A", "n", sn), SQ("A", "suc n"), APP(X, Y_), "Y")], NM(SQ("A", "suc n"), "Y"))
    finish_ind(p, PH, BH, "M", b0, c1, c2, c3, st, KNMMK_H)
    p.done()


KNMEE_H = (("%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Is), ("%s e. KEx" % As, KPS(As, Pp), NMDA),
           (("%s e. _om" % K0, "A. j e. %s ( N ` j ) e. _om" % NF), (YP, "%s e. Y" % Is), ("%s e. Y" % K0, "A. j e. %s ( N ` j ) e. Y" % NF)))
KNMEE = "( %s /\\ %s /\\ %s )" % (NM(k57m.EL, "Y"), NM(k57m.ER, "Y"), NM(k57m.EY, "Y"))


def gen_knmee():
    p = P("knmee", "The sides and the type of a structure's eta entry mention only the constants of the parameters' domains, the structure, the constructor and the projection names.")
    c = Ctx(p, KNMEE_H)
    g = c.get
    sP, sF = g("%s e. _om" % Pp), g("%s e. _om" % NF)
    sp = c.st("syl", [sP, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (Pp, NS))], "%s e. _om" % NS)
    o1 = c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
    klo = c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO))
    ick, sN = sps_nm(p, c, g("%s e. Y" % Is))
    spk = sps_ex(p, c)
    BV0 = k57m.BV0
    bvK = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % BV0)], "%s e. KEx" % BV0)], "%s e. KEx" % BV0)
    bvN = bv_nm(p, c, "(/)", p.st("0ex", [], "(/) e. _V"))
    SPS1 = k57j.SPS1
    s1K = c.st("syl3anc", [ick, sP, o1, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ 1o e. _om ) -> %s e. KEx )" % (IC, Pp, SPS1))], "%s e. KEx" % SPS1)
    s1N = knmba_at(p, c, IC, ick, Pp, sP, "1o", o1, "Y", g(YP), co_nm(p, c, Is, g("%s e. Y" % Is)))
    MKC1 = k57l.MKC1
    mk0 = c.st("syl2anc", [g("%s e. _om" % K0), klo, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (K0, US1, KLO, MK0))], "%s e. KEx" % MK0)
    mk1 = c.st("syl3anc", [mk0, sP, o1, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ 1o e. _om ) -> %s e. KEx )" % (MK0, Pp, MKC1))], "%s e. KEx" % MKC1)
    mk1N = knmba_at(p, c, MK0, mk0, Pp, sP, "1o", o1, "Y", g(YP), co_nm(p, c, K0, g("%s e. Y" % K0)))
    MKA = k57l.MKA
    MX = {"A": MKC1, "M": NF}
    mkaK = apply(p, c, "kmkex", tinst(k57k.KMKEX_H, MX), tsub(k57k.KMKEX, MX), {"%s e. KEx" % MKC1: mk1})
    mkaN = apply(p, c, "knmmk", tinst(KNMMK_H, MX), tsub(KNMMK, MX), {"%s e. KEx" % MKC1: mk1, NM(MKC1, "Y"): mk1N})
    assert tsub(KNMMK, MX) == NM(MKA, "Y")
    outs = []
    for X, xK, xN, lam in ((BV0, bvK, bvN, True), (MKA, mkaK, mkaN, True), (SPS1, s1K, s1N, False)):
        ZP = "<. 5o , <. %s , %s >. >." % (SPS, X)
        BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (SPS, X, SPS, X, ZP)
        zK = c.st("simp3d", [c.st("syl2anc", [spk, xK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (SPS, X, BIN))], BIN)], "%s e. KEx" % ZP)
        zN = pi_nm2(p, c, SPS, sN, X, xN)
        rcb = knmrc_at(p, c, As, g("%s e. KEx" % As), Pp, sP, g(KPS(As, Pp)), ZP, zK, "Y", g(YP))
        RCX = RC(As, Pp, ZP)
        rn = c.st("mpbird", [c.st("jca", [g(NMDA), zN], "( %s /\\ %s )" % (NMDA, NM(ZP, "Y"))), rcb], NM(RCX, "Y"))
        if not lam:
            outs.append(rn)
            continue
        rK, kpR = k57q.rc_shape(p, c, X, xK, spk, g(KPS(As, Pp)))
        PLX = "( ( KPl ` %s ) ` %s )" % (RCX, NS)
        pl = knmpl_at(p, c, RCX, rK, NS, sp, kpR, "Y", g(YP))
        outs.append(c.st("mpbird", [rn, c.st("eqeq1d", [pl], "( %s <-> %s )" % (NM(PLX, "Y"), NM(RCX, "Y")))], NM(PLX, "Y")))
    assert RC(As, Pp, "<. 5o , <. %s , %s >. >." % (SPS, SPS1)) == k57m.EY
    c.st("3jca", outs, KNMEE)
    p.done()


NMDC = "A. o e. %s %s" % (NPF, NM(DM(C0, "o"), "Y"))
KNMPR_H = (("%s e. _om" % Pp, "%s e. _om" % NF, "K e. %s" % NF), ("%s e. KEx" % C0, KPS(C0, NPF), NMDC),
           (("%s e. _om" % K0, "A. j e. %s ( N ` j ) e. _om" % NF), (YP, "%s e. Y" % K0), "A. j e. %s ( N ` j ) e. Y" % NF))
KNMPR = "( %s /\\ %s /\\ %s )" % (NM(k57n.PRL, "Y"), NM(k57n.PRR, "Y"), NM(k57o.PRY, "Y"))


def gen_knmpr():
    p = P("knmpr", "The sides and the type of the reduction entry of a structure's projection ` K ` mention only the constants of the constructor's domains, the constructor and the projection names.")
    c = Ctx(p, KNMPR_H)
    g = c.get
    sP, sF, kN, yl = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("K e. %s" % NF), g(YP)
    pn = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPF))], "%s e. _om" % NPF)
    ko = c.st("syl2anc", [kN, sF, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (NF, NF))], "K e. _om")
    klo = c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO))
    p0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    cK, kpC = g("%s e. KEx" % C0), g(KPS(C0, NPF))
    PCK, PJP, MKN, BL, BR = k57n.PCK, k57n.PJP, k57n.MKN, k57n.BL, k57n.BR
    nk = rsp_at(p, c, "j", "K", NF, lambda j: "( N ` %s ) e. _om" % j, g("A. j e. %s ( N ` j ) e. _om" % NF), kN)
    ny = rsp_at(p, c, "j", "K", NF, lambda j: "( N ` %s ) e. Y" % j, g("A. j e. %s ( N ` j ) e. Y" % NF), kN)
    pcK = c.st("syl2anc", [nk, klo, p.st("kexco", [], "( ( ( N ` K ) e. _om /\\ %s e. %s ) -> %s e. KEx )" % (US1, KLO, PCK))], "%s e. KEx" % PCK)
    pjK = c.st("syl3anc", [pcK, sP, sF, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (PCK, Pp, NF, PJP))], "%s e. KEx" % PJP)
    mk0 = c.st("syl2anc", [g("%s e. _om" % K0), klo, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (K0, US1, KLO, MK0))], "%s e. KEx" % MK0)
    mkn = c.st("syl3anc", [mk0, pn, p0, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (MK0, NPF, MKN))], "%s e. KEx" % MKN)
    BIN = "( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (BL, PJP, MKN, PJP, MKN)
    blK = c.st("simp1d", [c.st("syl2anc", [pjK, mkn, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (PJP, MKN, BIN))], BIN)], "%s e. KEx" % BL)
    pjN = knmba_at(p, c, PCK, pcK, Pp, sP, NF, sF, "Y", yl, co_nm(p, c, "( N ` K )", ny))
    mkN = knmba_at(p, c, MK0, mk0, NPF, pn, "(/)", p0, "Y", yl, co_nm(p, c, K0, g("%s e. Y" % K0)))
    ns = nm_split(p, c, "3o", PJP, MKN, "Y", yl, p.st("fvex", [], "%s e. _V" % PJP), p.st("fvex", [], "%s e. _V" % MKN))
    blN = c.st("mpbird", [c.st("jca", [pjN, mkN], "( %s /\\ %s )" % (NM(PJP, "Y"), NM(MKN, "Y"))), ns], NM(BL, "Y"))
    O = KSB(NF, "suc K")
    oo = k57a_ksb_om(p, c, sF, kN)
    brK = c.st("syl", [oo, p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (O, BR))], "%s e. KEx" % BR)
    brN = bv_nm(p, c, O, p.st("fvex", [], "%s e. _V" % O))
    PK = NPk("K")
    DMK, KK, LFk = k57o.DMK, k57o.KK, k57o.LFk
    pk = c.st("syl2anc", [sP, ko, p.st("nnacl", [], "( ( %s e. _om /\\ K e. _om ) -> %s e. _om )" % (Pp, PK))], "%s e. _om" % PK)
    pkN = c.st("mpbid", [kN, c.st("syl3anc", [ko, sF, sP, p.st("nnaord", [], "( ( K e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( K e. %s <-> %s e. %s ) )" % (NF, Pp, NF, PK, NPF))],
                                  "( K e. %s <-> %s e. %s )" % (NF, PK, NPF))], "%s e. %s" % (PK, NPF))
    pkss = c.st("syl2anc", [c.st("syl", [pn, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NPF, NPF))], "Ord %s" % NPF), pkN, p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (NPF, PK, NPF, PK, NPF))], "%s C_ %s" % (PK, NPF))
    kpPK = c.st("mpd", [kpC, c.st("syl", [pkss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (PK, NPF, KPS(C0, NPF), KPS(C0, PK)))], "( %s -> %s )" % (KPS(C0, NPF), KPS(C0, PK)))], KPS(C0, PK))
    BK_ = BD(C0, PK)
    bdk = c.st("syl3anc", [cK, pk, kpPK, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (C0, PK, KPS(C0, PK), BK_))], "%s e. KEx" % BK_)
    t5 = rsp_at(p, c, "k", PK, NPF, lambda k: "( 1st ` %s ) = 5o" % BD(C0, k), kpC, pkN)
    dmK = pi_parts(p, c, BK_, bdk, t5)[1]
    kkg = c.st("syl2anc", [sF, kN, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (NF, NF, KK, KK, NF))], "( %s e. _om /\\ ( K +o %s ) = %s )" % (KK, KK, NF))
    kko = c.st("simpld", [kkg], "%s e. _om" % KK)
    lfK = c.st("syl3anc", [dmK, kko, p0, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (DMK, KK, LFk))], "%s e. KEx" % LFk)
    dN = rsp_at(p, c, "o", PK, NPF, lambda o: NM(DM(C0, o), "Y"), g(NMDC), pkN)
    HL = "( ( %s e. KEx /\\ %s e. _om ) /\\ ( Y e. %s /\\ (/) e. _om ) )" % (DMK, KK, PM)
    le = c.st("syl2anc", [c.st("jca", [dmK, kko], "( %s e. KEx /\\ %s e. _om )" % (DMK, KK)), c.st("jca", [yl, p0], "( Y e. %s /\\ (/) e. _om )" % PM),
                          p.st("knmlift", [], "( %s -> %s = %s )" % (HL, NMv(LFk, "Y"), NMv(DMK, "Y")))], "%s = %s" % (NMv(LFk, "Y"), NMv(DMK, "Y")))
    lfN = c.st("mpbird", [dN, c.st("eqeq1d", [le], "( %s <-> %s )" % (NM(LFk, "Y"), NM(DMK, "Y")))], NM(LFk, "Y"))
    f = {"cK": cK, "pn": pn, "kpC": kpC}
    outs = []
    for X, xK, xN, lam in ((BL, blK, blN, True), (BR, brK, brN, True), (LFk, lfK, lfN, False)):
        rcb = knmrc_at(p, c, C0, cK, NPF, pn, kpC, X, xK, "Y", yl)
        RCX = RC(C0, NPF, X)
        rn = c.st("mpbird", [c.st("jca", [g(NMDC), xN], "( %s /\\ %s )" % (NMDC, NM(X, "Y"))), rcb], NM(RCX, "Y"))
        if not lam:
            outs.append(rn)
            continue
        rK, kpR, _dm, _bd = k57o.rcd(p, c, f, X, xK)
        PLX = "( ( KPl ` %s ) ` %s )" % (RCX, NPF)
        pl = knmpl_at(p, c, RCX, rK, NPF, pn, kpR, "Y", yl)
        outs.append(c.st("mpbird", [rn, c.st("eqeq1d", [pl], "( %s <-> %s )" % (NM(PLX, "Y"), NM(RCX, "Y")))], NM(PLX, "Y")))
    c.st("3jca", outs, KNMPR)
    p.done()


def k57a_ksb_om(p, c, sF, kN):
    import k57a
    return k57a.ksb_om(p, c, NF, sF, "K", kN)


if __name__ == "__main__":
    gen_knmty()
    gen_knmtyd()
    gen_knmgq()
    gen_knmpy()
    gen_knmmk()
    gen_knmee()
    gen_knmpr()
    open("k57r.msrc", "w").write("\n".join(kh.L) + "\n")
