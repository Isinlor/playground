#!/usr/bin/env python3
"""Step 4e (k57, seventeenth part): the structure's new types and entries
are closed.  kclgq: the arguments ` GQ ` (bound variables for the
parameters, the projections applied to the parameters and ` s ` ) are
closed below ` P + 1 ` .  kclpy: the projections' types ` KPy ` are
closed.  kclee: the eta entry's sides and type are closed.  kclpr: the
reduction entries' sides and types are closed.  Writes k57q.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, RC
from k16b import Pp, Is, As, US1, KLO
from k17c import us1_klo
from k18a import node_split, cl_eq, CLv, TELR
import k56a
import k57a
import k57b
import k57g as KG
from k57g import GQ, GQb, BVs, PJs, gq_at, pj_ex
from k57c import C0, NF, SPS
from k57h import NPk, NPF, PYJ, XK, sps_ex
import k57j
import k57k
import k57l
import k57m
import k57n
import k57o
import k57p
from kasm import apply, build, tinst, tsub
del kh.L[:]

KSB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)
NS = "suc %s" % Pp
IC = k57j.IC
K0 = k57l.K0
MK0 = k57n.MK0


def ba_cl(p, c, H, hK, hC, C, Cl, S, Sl, I, Il, ssl):
    """kclba: ( H -> CL(BA(H, C) at S, I) ) from H e. KEx , CL(H, I) , C , S , I e. _om , ( S +o C ) C_ I"""
    BA = "( ( KBa ` <. %s , %s >. ) ` %s )" % (H, C, S)
    HB = "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) /\\ ( %s e. _om /\\ %s /\\ ( %s +o %s ) C_ %s ) )" % (H, C, S, I, CL(H, I), S, C, I)
    return c.st("syl2anc", [c.st("3jca", [hK, Cl, Sl], "( %s e. KEx /\\ %s e. _om /\\ %s e. _om )" % (H, C, S)), c.st("3jca", [Il, hC, ssl], "( %s e. _om /\\ %s /\\ ( %s +o %s ) C_ %s )" % (I, CL(H, I), S, C, I)),
                            p.st("kclba", [], "( %s -> %s )" % (HB, CL(BA, I)))], CL(BA, I))


def co_cl(p, c, nm, I, Il):
    """( H -> CL(<. 2o , <. nm , US1 >. >., I) )"""
    X = "<. 2o , <. %s , %s >. >." % (nm, US1)
    return c.st("syl", [Il, p.st("kclcv", [p.st("fvex", [], "%s e. _V" % nm), p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % US1)], "( %s e. _om -> %s )" % (I, CL(X, I)))], CL(X, I))


def tel_fwd(p, c, E, eK, N, Nl, kpE, clE):
    """from CL(E, (/)) : ( H -> A. o e. N CL(DM(E, o), ( (/) +o o )) )"""
    T = TELR(E, "(/)", N)
    H = "( %s e. KEx /\\ ( %s e. _om /\\ %s ) /\\ (/) e. _om )" % (E, N, KPS(E, N))
    b = c.st("syl", [c.st("3jca", [eK, c.st("jca", [Nl, kpE], "( %s e. _om /\\ %s )" % (N, KPS(E, N))), c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], H),
                     p.st("kcltel", [], "( %s -> ( %s <-> %s ) )" % (H, CL(E, "(/)"), T))], "( %s <-> %s )" % (CL(E, "(/)"), T))
    t = c.st("mpbid", [clE, b], T)
    return c.st("simpld", [t], "A. o e. %s %s" % (N, CL(DM(E, "o"), "( (/) +o o )")))


def rc_cl(p, c, E, eK, N, Nl, kpE, tel, X, xK, clX):
    """kclrc: ( H -> CL(RC(E, N, X), (/)) ) from the domains' closedness ( tel ) and CL(X, N)"""
    n0 = c.st("syl", [Nl, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (N, N, N))], "( (/) +o %s ) = %s" % (N, N))
    f1 = c.st("fveq2d", [n0], "( ( KCl ` %s ) ` ( (/) +o %s ) ) = ( ( KCl ` %s ) ` %s )" % (X, N, X, N))
    clX2t = CL(X, "( (/) +o %s )" % N)
    clX2 = c.st("mpbird", [clX, c.st("eqeq1d", [f1], "( %s <-> %s )" % (clX2t, CL(X, N)))], clX2t)
    RCX = RC(E, N, X)
    H = "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx /\\ (/) e. _om )" % (E, N, KPS(E, N), X)
    R = "( A. o e. %s %s /\\ %s )" % (N, CL(DM(E, "o"), "( (/) +o o )"), clX2t)
    b = c.st("syl", [c.st("3jca", [c.st("3jca", [eK, Nl, kpE], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))), xK, c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], H),
                     p.st("kclrc", [], "( %s -> ( %s <-> %s ) )" % (H, CL(RCX, "(/)"), R))], "( %s <-> %s )" % (CL(RCX, "(/)"), R))
    return c.st("mpbird", [c.st("jca", [tel, clX2], R), b], CL(RCX, "(/)"))


def pl_cl(p, c, E, eK, N, Nl, kpE, clE):
    """kclpl: ( H -> CL(PL(E, N), (/)) ) from CL(E, (/))"""
    PLE = "( ( KPl ` %s ) ` %s )" % (E, N)
    H = "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ (/) e. _om )" % (E, N, KPS(E, N))
    e = c.st("syl", [c.st("jca", [c.st("3jca", [eK, Nl, kpE], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))), c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], H),
                     p.st("kclpl", [], "( %s -> %s = %s )" % (H, CLv(PLE, "(/)"), CLv(E, "(/)")))], "%s = %s" % (CLv(PLE, "(/)"), CLv(E, "(/)")))
    return c.st("mpbird", [clE, c.st("eqeq1d", [e], "( %s <-> %s )" % (CL(PLE, "(/)"), CL(E, "(/)")))], CL(PLE, "(/)"))


def pi_cl2(p, c, Y, yK, clY, X, xK, clX, I, Il):
    """( H -> ( PI(Y, X) e. KEx /\\ CL(PI(Y, X), I) ) ) from CL(Y, I) and CL(X, suc I)"""
    Z = "<. 5o , <. %s , %s >. >." % (Y, X)
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (Y, X, Y, X, Z)
    zK = c.st("simp3d", [c.st("syl2anc", [yK, xK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (Y, X, BIN))], BIN)], "%s e. KEx" % Z)
    ns = node_split(p, c, "5o", Y, X, I, Il, xv(p, Y), xv(p, X))
    zc = c.st("mpbird", [c.st("jca", [clY, clX], "( %s /\\ %s )" % (CL(Y, I), CL(X, "suc %s" % I))), ns], CL(Z, I))
    return zK, zc


def xv(p, X):
    """closed label of X e. _V for X a function value or an ordered pair"""
    if X.startswith("<. "):
        return p.st("opex", [], "%s e. _V" % X)
    return p.st("fvex", [], "%s e. _V" % X)


KCLGQ_H = KG.KGQEX_H
KCLGQ = "A. a e. %s %s" % (NPF, CL("( %s ` a )" % GQ, NS))


def gen_kclgq():
    p = P("kclgq", "The arguments that instantiate the constructor's type in the type of a projection constant are closed below ` P + 1 ` .")
    c = Ctx(p, KCLGQ_H)
    sP, sF, nm = c.get("%s e. _om" % Pp), c.get("%s e. _om" % NF), c.get(KCLGQ_H[1])
    pn = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPF))], "%s e. _om" % NPF)
    sp = c.st("syl", [sP, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (Pp, NS))], "%s e. _om" % NS)

    def pb(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bN = c2.get("b e. %s" % NPF)
        bo = c2.st("syl2anc", [bN, L(pn, "%s e. _om" % NPF), p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NPF, NPF))], "b e. _om")
        fv = gq_at(p, c2, "b", bo)
        # a parameter: a bound variable below P + 1
        c3 = Ctx(p, (c2.t, "b e. %s" % Pp))
        ch3 = ch + [c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        KS = KSB(Pp, "b")
        kg = c3.st("syl2anc", [L3(sP, "%s e. _om" % Pp), c3.get("b e. %s" % Pp), p.st("ksbkg", [], "( ( %s e. _om /\\ b e. %s ) -> ( %s e. _om /\\ ( b +o %s ) = %s ) )" % (Pp, Pp, KS, KS, Pp))],
                   "( %s e. _om /\\ ( b +o %s ) = %s )" % (KS, KS, Pp))
        kso, ksp = c3.st("simpld", [kg], "%s e. _om" % KS), c3.st("simprd", [kg], "( b +o %s ) = %s" % (KS, Pp))
        bo3 = up(p, bo, "b e. _om", [c2.H, c3.H])
        w2 = c3.st("syl2anc", [kso, bo3, p.st("nnaword2", [], "( ( %s e. _om /\\ b e. _om ) -> %s C_ ( b +o %s ) )" % (KS, KS, KS))], "%s C_ ( b +o %s )" % (KS, KS))
        ssP = c3.st("sseqtrd", [w2, ksp], "%s C_ %s" % (KS, Pp))
        os_ = c3.st("syl2anc", [c3.st("syl", [kso, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (KS, KS))], "%s e. On" % KS), c3.st("syl", [L3(sP, "%s e. _om" % Pp), p.st("nnord", [], "( %s e. _om -> Ord %s )" % (Pp, Pp))], "Ord %s" % Pp),
                                p.st("ordsssuc", [], "( ( %s e. On /\\ Ord %s ) -> ( %s C_ %s <-> %s e. %s ) )" % (KS, Pp, KS, Pp, KS, NS))], "( %s C_ %s <-> %s e. %s )" % (KS, Pp, KS, NS))
        kin = c3.st("mpbid", [ssP, os_], "%s e. %s" % (KS, NS))
        IFB = "if ( %s e. %s , 1o , (/) )" % (KS, NS)
        cb = c3.st("syl", [L3(sp, "%s e. _om" % NS), p.st("kclbv", [p.st("fvex", [], "%s e. _V" % KS)], "( %s e. _om -> %s = %s )" % (NS, CLv(BVs(KS), NS), IFB))], "%s = %s" % (CLv(BVs(KS), NS), IFB))
        bvc = c3.st("eqtrd", [cb, c3.st("iftrued", [kin], "%s = 1o" % IFB)], CL(BVs(KS), NS))
        it = c3.st("iftrued", [c3.get("b e. %s" % Pp)], "%s = %s" % (GQb("b"), BVs(KS)))
        r3 = c3.st("mpbird", [bvc, cl_eq(p, c3, it, GQb("b"), BVs(KS), NS)], CL(GQb("b"), NS))
        # a projection: closed below P + 1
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
        nmM = rsp_at(p, c4, "j", M, NF, lambda j: "( N ` %s ) e. _om" % j, L4(nm, KCLGQ_H[1]), mN)
        PC = "<. 2o , <. ( N ` %s ) , %s >. >." % (M, US1)
        pcK = c4.st("syl2anc", [nmM, c4.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( ( N ` %s ) e. _om /\\ %s e. %s ) -> %s e. KEx )" % (M, US1, KLO, PC))], "%s e. KEx" % PC)
        sp4 = L4(sp, "%s e. _om" % NS)
        s0 = c4.st("syl", [sp4, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (NS, NS, NS))], "( (/) +o %s ) = %s" % (NS, NS))
        pjc = ba_cl(p, c4, PC, pcK, co_cl(p, c4, "( N ` %s )" % M, NS, sp4), NS, sp4, "(/)", c4.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), NS, sp4,
                    c4.st("eqimssd", [s0], "( (/) +o %s ) C_ %s" % (NS, NS)))
        assert PJs(M) == "( ( KBa ` <. %s , %s >. ) ` (/) )" % (PC, NS)
        itf = c4.st("iffalsed", [c4.get("-. b e. %s" % Pp)], "%s = %s" % (GQb("b"), PJs(M)))
        r4 = c4.st("mpbird", [pjc, cl_eq(p, c4, itf, GQb("b"), PJs(M), NS)], CL(GQb("b"), NS))
        r = p.st("pm2.61dan", [r3, r4], "( %s -> %s )" % (c2.H, CL(GQb("b"), NS)))
        return c2.st("mpbird", [r, cl_eq(p, c2, fv, "( %s ` b )" % GQ, GQb("b"), NS)], CL("( %s ` b )" % GQ, NS))
    ral_intro(p, c, "a", "b", NPF, lambda a: CL("( %s ` %s )" % (GQ, a), NS), pb)
    p.done()


KCLPY_H = ((("D e. _V", "N e. _V"), ("%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Is)),
           (("%s e. KEx" % As, KPS(As, Pp), CL(As, "(/)")), ("%s e. KEx" % C0, KPS(C0, NPF), CL(C0, "(/)"))), "A. j e. %s ( N ` j ) e. _om" % NF)
KCLPY = "A. k e. %s %s" % (NF, CL(PYJ("k"), "(/)"))


def sps_cl(p, c, I, Il, sP):
    """( H -> CL(SPS, I) ) for I containing P ( given ( H -> ( (/) +o P ) C_ I ) as sP )"""
    ick = c.st("syl2anc", [c.get("%s e. _om" % Is), c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Is, US1, KLO, IC))], "%s e. KEx" % IC)
    return ick, ba_cl(p, c, IC, ick, co_cl(p, c, Is, I, Il), Pp, c.get("%s e. _om" % Pp), "(/)", c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), I, Il, sP)


def gen_kclpy():
    p = P("kclpy", "The types of a structure's projection constants are closed.")
    c = Ctx(p, KCLPY_H)
    g = c.get
    sP, sF = g("%s e. _om" % Pp), g("%s e. _om" % NF)
    pn = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPF))], "%s e. _om" % NPF)
    sp = c.st("syl", [sP, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (Pp, NS))], "%s e. _om" % NS)
    gqx = apply(p, c, "kgqex", KG.KGQEX_H, KG.KGQEX, {})
    gqc = apply(p, c, "kclgq", KCLGQ_H, KCLGQ, {})
    GK = "A. k e. %s ( %s ` k ) e. KEx" % (NPF, GQ)
    GC_ = "A. k e. %s %s" % (NPF, CL("( %s ` k )" % GQ, NS))
    gqk = c.st("sylib", [gqx, p.st("cbvralvw", [p.st("!cong", [], "( a = k -> ( ( %s ` a ) e. KEx <-> ( %s ` k ) e. KEx ) )" % (GQ, GQ))], "( %s <-> %s )" % (KG.KGQEX, GK))], GK)
    gqck = c.st("sylib", [gqc, p.st("cbvralvw", [p.st("!cong", [], "( a = k -> ( %s <-> %s ) )" % (CL("( %s ` a )" % GQ, NS), CL("( %s ` k )" % GQ, NS)))], "( %s <-> %s )" % (KCLGQ, GC_))], GC_)
    tel = tel_fwd(p, c, As, g("%s e. KEx" % As), Pp, sP, g(KPS(As, Pp)), g(CL(As, "(/)")))
    s0 = c.st("syl", [sP, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (Pp, Pp, Pp))], "( (/) +o %s ) = %s" % (Pp, Pp))
    ick, sC = sps_cl(p, c, Pp, sP, c.st("eqimssd", [s0], "( (/) +o %s ) C_ %s" % (Pp, Pp)))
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
        HT = tinst(k57p.KCLTYD_H, MT)
        xd = apply(p, cc, "kcltyd", HT, tsub(k57p.KCLTYD, MT), {"%s e. _om" % NPF: L(pn, "%s e. _om" % NPF), "%s e. _V" % GQ: cc.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % GQ)], "%s e. _V" % GQ),
                                                                  GK: L(gqk, GK), "%s e. _om" % NS: L(sp, "%s e. _om" % NS), GC_: L(gqck, GC_), "%s e. _om" % PB: pb_, "%s e. %s" % (PB, NPF): pbN})
        XKb = XK(PB)
        assert tsub(k57p.KCLTYD, MT) == "( %s e. KEx /\\ %s )" % (XKb, CL(XKb, NS))
        xK, xC = cc.st("simpld", [xd], "%s e. KEx" % XKb), cc.st("simprd", [xd], CL(XKb, NS))
        zK, zC = pi_cl2(p, cc, SPS, L(spk, "%s e. KEx" % SPS), L(sC, CL(SPS, Pp)), XKb, xK, xC, Pp, sPc)
        ZP = "<. 5o , <. %s , %s >. >." % (SPS, XKb)
        rc = rc_cl(p, cc, As, cc.get("%s e. KEx" % As), Pp, sPc, cc.get(KPS(As, Pp)), L(tel, "A. o e. %s %s" % (Pp, CL(DM(As, "o"), "( (/) +o o )"))), ZP, zK, zC)
        RCJ = RC(As, Pp, ZP)
        assert k56a.PY("D", "N", "b") == RCJ
        pv = cc.st("syl3anc", [cc.get("D e. _V"), cc.get("N e. _V"), bo, p.st("kpyval", [], "( ( D e. _V /\\ N e. _V /\\ b e. _om ) -> %s = %s )" % (PYJ("b"), RCJ))], "%s = %s" % (PYJ("b"), RCJ))
        return cc.st("mpbird", [rc, cl_eq(p, cc, pv, PYJ("b"), RCJ, "(/)")], CL(PYJ("b"), "(/)"))
    ral_intro(p, c, "k", "b", NF, lambda k: CL(PYJ(k), "(/)"), pb)
    p.done()


Z0, Z3 = k57p.Z0, k57p.Z3


def rc_shape(p, c, X, xK, spk, kpP):
    """kxtrcpi at a dummy valuation: ( RC(As, P, PI(SPS, X)) e. KEx , KPS(RC, suc P) )"""
    M = {"S": Z0, "R": R0, "T": Z3, "E": As, "N": Pp, "Y": SPS, "X": X}
    f = {"%s e. %s" % (Z0, D1): c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1)), "%s e. %s" % (R0, D2): c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)),
         "%s e. %s" % (Z3, D3): c.st("a1i", [p.st("kz3", [], "%s e. %s" % (Z3, D3))], "%s e. %s" % (Z3, D3)), KPS(As, Pp): kpP, "%s e. KEx" % SPS: spk, "%s e. KEx" % X: xK}
    kx = apply(p, c, "kxtrcpi", tinst(k57b.KXTRCPI_H, M), tsub(k57b.KXTRCPI, M), f)
    RCX = RC(As, Pp, "<. 5o , <. %s , %s >. >." % (SPS, X))
    a = c.st("simpld", [kx], "( %s e. KEx /\\ %s /\\ %s = %s )" % (RCX, KPS(RCX, NS), BD(RCX, NS), X))
    return c.st("simp1d", [a], "%s e. KEx" % RCX), c.st("simp2d", [a], KPS(RCX, NS))


KCLEE_H = (("%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Is), ("%s e. KEx" % As, KPS(As, Pp), CL(As, "(/)")), ("%s e. _om" % K0, "A. j e. %s ( N ` j ) e. _om" % NF))
EXCL = lambda X: "( %s e. KEx /\\ %s )" % (X, CL(X, "(/)"))
KCLEE = "( %s /\\ %s /\\ %s )" % (EXCL(k57m.EL), EXCL(k57m.ER), EXCL(k57m.EY))


def gen_kclee():
    p = P("kclee", "The sides and the type of a structure's eta entry are closed.")
    c = Ctx(p, KCLEE_H)
    g = c.get
    sP, sF = g("%s e. _om" % Pp), g("%s e. _om" % NF)
    sp = c.st("syl", [sP, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (Pp, NS))], "%s e. _om" % NS)
    o1 = c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
    p0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    klo = c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO))
    tel = tel_fwd(p, c, As, g("%s e. KEx" % As), Pp, sP, g(KPS(As, Pp)), g(CL(As, "(/)")))
    s0 = c.st("syl", [sP, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (Pp, Pp, Pp))], "( (/) +o %s ) = %s" % (Pp, Pp))
    ick, sC = sps_cl(p, c, Pp, sP, c.st("eqimssd", [s0], "( (/) +o %s ) C_ %s" % (Pp, Pp)))
    spk = sps_ex(p, c)
    # 1o + P = suc P
    cm = c.st("syl2anc", [o1, sP, p.st("nnacom", [], "( ( 1o e. _om /\\ %s e. _om ) -> ( 1o +o %s ) = ( %s +o 1o ) )" % (Pp, Pp, Pp))], "( 1o +o %s ) = ( %s +o 1o )" % (Pp, Pp))
    s1 = c.st("eqtrd", [cm, c.st("syl", [c.st("syl", [sP, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Pp, Pp))], "%s e. On" % Pp), p.st("oa1suc", [], "( %s e. On -> ( %s +o 1o ) = %s )" % (Pp, Pp, NS))], "( %s +o 1o ) = %s" % (Pp, NS))],
              "( 1o +o %s ) = %s" % (Pp, NS))
    s1s = c.st("eqimssd", [s1], "( 1o +o %s ) C_ %s" % (Pp, NS))
    # the bodies
    BV0 = k57m.BV0
    bvK = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % BV0)], "%s e. KEx" % BV0)], "%s e. KEx" % BV0)
    IFB = "if ( (/) e. %s , 1o , (/) )" % NS
    cb = c.st("syl", [sp, p.st("kclbv", [p.st("0ex", [], "(/) e. _V")], "( %s e. _om -> %s = %s )" % (NS, CLv(BV0, NS), IFB))], "%s = %s" % (CLv(BV0, NS), IFB))
    z0 = c.st("syl", [c.st("syl", [sP, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (Pp, Pp))], "Ord %s" % Pp), p.st("0elsuc", [], "( Ord %s -> (/) e. %s )" % (Pp, NS))], "(/) e. %s" % NS)
    bvC = c.st("eqtrd", [cb, c.st("iftrued", [z0], "%s = 1o" % IFB)], CL(BV0, NS))
    SPS1 = k57j.SPS1
    s1K = c.st("syl3anc", [ick, sP, o1, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ 1o e. _om ) -> %s e. KEx )" % (IC, Pp, SPS1))], "%s e. KEx" % SPS1)
    s1C = ba_cl(p, c, IC, ick, co_cl(p, c, Is, NS, sp), Pp, sP, "1o", o1, NS, sp, s1s)
    MKC1 = k57l.MKC1
    mk0 = c.st("syl2anc", [g("%s e. _om" % K0), klo, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (K0, US1, KLO, MK0))], "%s e. KEx" % MK0)
    mk1 = c.st("syl3anc", [mk0, sP, o1, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ 1o e. _om ) -> %s e. KEx )" % (MK0, Pp, MKC1))], "%s e. KEx" % MKC1)
    mk1C = ba_cl(p, c, MK0, mk0, co_cl(p, c, K0, NS, sp), Pp, sP, "1o", o1, NS, sp, s1s)
    MX = {"A": MKC1, "M": NF}
    MKA = k57l.MKA
    mkaK = apply(p, c, "kmkex", tinst(k57k.KMKEX_H, MX), tsub(k57k.KMKEX, MX), {"%s e. KEx" % MKC1: mk1})
    MC = {"A": MKC1, "M": NF, "I": NS}
    mkaC = apply(p, c, "kclmk", tinst(k57p.KCLMK_H, MC), tsub(k57p.KCLMK, MC), {"%s e. KEx" % MKC1: mk1, "%s e. _om" % NS: sp, CL(MKC1, NS): mk1C,
                                                                             "%s C_ %s" % (NS, NS): c.st("a1i", [p.st("ssid", [], "%s C_ %s" % (NS, NS))], "%s C_ %s" % (NS, NS))})
    assert tsub(k57p.KCLMK, MC) == CL(MKA, NS)
    outs = []
    for X, xK, xC, top in ((BV0, bvK, bvC, k57m.EL), (MKA, mkaK, mkaC, k57m.ER), (SPS1, s1K, s1C, None)):
        zK, zC = pi_cl2(p, c, SPS, spk, sC, X, xK, xC, Pp, sP)
        ZP = "<. 5o , <. %s , %s >. >." % (SPS, X)
        rc = rc_cl(p, c, As, g("%s e. KEx" % As), Pp, sP, g(KPS(As, Pp)), tel, ZP, zK, zC)
        rK, kpR = rc_shape(p, c, X, xK, spk, g(KPS(As, Pp)))
        RCX = RC(As, Pp, ZP)
        if top is None:
            outs.append(c.st("jca", [rK, rc], EXCL(RCX)))
            continue
        plK = c.st("syl3anc", [rK, sp, kpR, p.st("kplex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (RCX, NS, KPS(RCX, NS), top))], "%s e. KEx" % top)
        outs.append(c.st("jca", [plK, pl_cl(p, c, RCX, rK, NS, sp, kpR, rc)], EXCL(top)))
    assert RC(As, Pp, "<. 5o , <. %s , %s >. >." % (SPS, SPS1)) == k57m.EY
    c.st("3jca", outs, KCLEE)
    p.done()


KCLPR_H = (("%s e. _om" % Pp, "%s e. _om" % NF, "K e. %s" % NF), ("%s e. KEx" % C0, KPS(C0, NPF), CL(C0, "(/)")), ("%s e. _om" % K0, "A. j e. %s ( N ` j ) e. _om" % NF))
KCLPR = "( %s /\\ %s /\\ %s )" % (EXCL(k57n.PRL), EXCL(k57n.PRR), EXCL(k57o.PRY))


def gen_kclpr():
    p = P("kclpr", "The sides and the type of the reduction entry of a structure's projection ` K ` are closed.")
    c = Ctx(p, KCLPR_H)
    g = c.get
    sP, sF, kN = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("K e. %s" % NF)
    pn = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPF))], "%s e. _om" % NPF)
    ko = c.st("syl2anc", [kN, sF, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (NF, NF))], "K e. _om")
    klo = c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO))
    p0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    cK, kpC = g("%s e. KEx" % C0), g(KPS(C0, NPF))
    tel = tel_fwd(p, c, C0, cK, NPF, pn, kpC, g(CL(C0, "(/)")))
    # the left body
    PCK, PJP, MKN, BL, BR = k57n.PCK, k57n.PJP, k57n.MKN, k57n.BL, k57n.BR
    nk = rsp_at(p, c, "j", "K", NF, lambda j: "( N ` %s ) e. _om" % j, g("A. j e. %s ( N ` j ) e. _om" % NF), kN)
    pcK = c.st("syl2anc", [nk, klo, p.st("kexco", [], "( ( ( N ` K ) e. _om /\\ %s e. %s ) -> %s e. KEx )" % (US1, KLO, PCK))], "%s e. KEx" % PCK)
    pjK = c.st("syl3anc", [pcK, sP, sF, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (PCK, Pp, NF, PJP))], "%s e. KEx" % PJP)
    mk0 = c.st("syl2anc", [g("%s e. _om" % K0), klo, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (K0, US1, KLO, MK0))], "%s e. KEx" % MK0)
    mkn = c.st("syl3anc", [mk0, pn, p0, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (MK0, NPF, MKN))], "%s e. KEx" % MKN)
    BIN = "( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (BL, PJP, MKN, PJP, MKN)
    blK = c.st("simp1d", [c.st("syl2anc", [pjK, mkn, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (PJP, MKN, BIN))], BIN)], "%s e. KEx" % BL)
    cmF = c.st("syl2anc", [sF, sP, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = %s )" % (NF, Pp, NF, Pp, NPF))], "( %s +o %s ) = %s" % (NF, Pp, NPF))
    pjC = ba_cl(p, c, PCK, pcK, co_cl(p, c, "( N ` K )", NPF, pn), Pp, sP, NF, sF, NPF, pn, c.st("eqimssd", [cmF], "( %s +o %s ) C_ %s" % (NF, Pp, NPF)))
    n0 = c.st("syl", [pn, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (NPF, NPF, NPF))], "( (/) +o %s ) = %s" % (NPF, NPF))
    mkC = ba_cl(p, c, MK0, mk0, co_cl(p, c, K0, NPF, pn), NPF, pn, "(/)", p0, NPF, pn, c.st("eqimssd", [n0], "( (/) +o %s ) C_ %s" % (NPF, NPF)))
    ns = node_split(p, c, "3o", PJP, MKN, NPF, pn, p.st("fvex", [], "%s e. _V" % PJP), p.st("fvex", [], "%s e. _V" % MKN))
    blC = c.st("mpbird", [c.st("jca", [pjC, mkC], "( %s /\\ %s )" % (CL(PJP, NPF), CL(MKN, NPF))), ns], CL(BL, NPF))
    # the right body
    O = KSB(NF, "suc K")
    rg = c.st("syl2anc", [sF, kN, p.st("ksbreg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. %s /\\ %s = K ) )" % (NF, NF, O, NF, KSB(NF, "suc %s" % O)))], "( %s e. %s /\\ %s = K )" % (O, NF, KSB(NF, "suc %s" % O)))
    oN = c.st("simpld", [rg], "%s e. %s" % (O, NF))
    oo = c.st("syl2anc", [oN, sF, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (O, NF, NF, O))], "%s e. _om" % O)
    brK = c.st("syl", [oo, p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (O, BR))], "%s e. KEx" % BR)
    w2 = c.st("syl2anc", [sF, sP, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (NF, Pp, NF, NPF))], "%s C_ %s" % (NF, NPF))
    oNP = c.st("sseldd", [w2, oN], "%s e. %s" % (O, NPF))
    IFB = "if ( %s e. %s , 1o , (/) )" % (O, NPF)
    cb = c.st("syl", [pn, p.st("kclbv", [p.st("fvex", [], "%s e. _V" % O)], "( %s e. _om -> %s = %s )" % (NPF, CLv(BR, NPF), IFB))], "%s = %s" % (CLv(BR, NPF), IFB))
    brC = c.st("eqtrd", [cb, c.st("iftrued", [oNP], "%s = 1o" % IFB)], CL(BR, NPF))
    # the type's body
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
    dmK = k57p.pi_parts(p, c, BK_, bdk, t5)[1]
    kkg = c.st("syl2anc", [sF, kN, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (NF, NF, KK, KK, NF))], "( %s e. _om /\\ ( K +o %s ) = %s )" % (KK, KK, NF))
    kko = c.st("simpld", [kkg], "%s e. _om" % KK)
    lfK = c.st("syl3anc", [dmK, kko, p0, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (DMK, KK, LFk))], "%s e. KEx" % LFk)
    dC0 = rsp_at(p, c, "o", PK, NPF, lambda o: CL(DM(C0, o), "( (/) +o %s )" % o), tel, pkN)
    p00 = c.st("syl", [pk, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (PK, PK, PK))], "( (/) +o %s ) = %s" % (PK, PK))
    dC, _ = rw(p, c, dC0, CL(DMK, "( (/) +o %s )" % PK), p00, "( (/) +o %s )" % PK, PK)
    HL = "( ( %s e. KEx /\\ %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s )" % (DMK, KK, PK, CL(DMK, PK))
    lc0 = c.st("syl3anc", [c.st("jca", [dmK, kko], "( %s e. KEx /\\ %s e. _om )" % (DMK, KK)), c.st("jca", [p0, pk], "( (/) e. _om /\\ %s e. _om )" % PK), dC,
                           p.st("kcllift", [], "( %s -> %s )" % (HL, CL(LFk, "( %s +o %s )" % (KK, PK))))], CL(LFk, "( %s +o %s )" % (KK, PK)))
    e1 = c.st("syl2anc", [kko, pk, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = ( %s +o %s ) )" % (KK, PK, KK, PK, PK, KK))], "( %s +o %s ) = ( %s +o %s )" % (KK, PK, PK, KK))
    e2 = c.st("syl3anc", [sP, ko, kko, p.st("nnaass", [], "( ( %s e. _om /\\ K e. _om /\\ %s e. _om ) -> ( %s +o %s ) = ( %s +o ( K +o %s ) ) )" % (Pp, KK, PK, KK, Pp, KK))], "( %s +o %s ) = ( %s +o ( K +o %s ) )" % (PK, KK, Pp, KK))
    e3 = c.st("oveq2d", [c.st("simprd", [kkg], "( K +o %s ) = %s" % (KK, NF))], "( %s +o ( K +o %s ) ) = %s" % (Pp, KK, NPF))
    ee = c.st("eqtrd", [c.st("eqtrd", [e1, e2], "( %s +o %s ) = ( %s +o ( K +o %s ) )" % (KK, PK, Pp, KK)), e3], "( %s +o %s ) = %s" % (KK, PK, NPF))
    lfC, _ = rw(p, c, lc0, CL(LFk, "( %s +o %s )" % (KK, PK)), ee, "( %s +o %s )" % (KK, PK), NPF)
    # the telescopes
    f = {"cK": cK, "pn": pn, "kpC": kpC}
    outs = []
    for X, xK, xC, lam in ((BL, blK, blC, True), (BR, brK, brC, True), (LFk, lfK, lfC, False)):
        rc = rc_cl(p, c, C0, cK, NPF, pn, kpC, tel, X, xK, xC)
        rK, kpR, _dm, _bd = k57o.rcd(p, c, f, X, xK)
        RCX = RC(C0, NPF, X)
        if not lam:
            outs.append(c.st("jca", [rK, rc], EXCL(RCX)))
            continue
        PLX = "( ( KPl ` %s ) ` %s )" % (RCX, NPF)
        plK = c.st("syl3anc", [rK, pn, kpR, p.st("kplex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (RCX, NPF, KPS(RCX, NPF), PLX))], "%s e. KEx" % PLX)
        outs.append(c.st("jca", [plK, pl_cl(p, c, RCX, rK, NPF, pn, kpR, rc)], EXCL(PLX)))
    c.st("3jca", outs, KCLPR)
    p.done()


if __name__ == "__main__":
    gen_kclgq()
    gen_kclpy()
    gen_kclee()
    gen_kclpr()
    open("k57q.msrc", "w").write("\n".join(kh.L) + "\n")
