#!/usr/bin/env python3
"""Step 4a (k20, fourth part): the names of the constructors' types and the
existence of the model of the extended environment.  The constants of an
application spine are those of its head and of its arguments ( knmsp );
reindexing the arguments of a spine from the first ( ksbre , kargnm ); the
constants of a constructor's type are among the old names and the type
former's ( knmcs ).  Writes k20d.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import KPS, trep, rw, up
from k13c import ral_intro, rsp_at
from k14b import bd_pi
from k16a import BD, DM
from k16b import HD_t, GC, GCo, Cs, Fs, Ks, Bs, Pp, Qq, Mm, As, Is, NN
from k16d import kps_le_n
from k18a import ral_suc
from k19a import NM, NMv, PM, nm_eq, nm_split, knmtel_at, NTELR, NMD
from k19b import nm_co
from karith import Arith
import k15d as VC_
import k15c as VI_
import k16d as VR_
import k20a as K20A
from k15b import VIbody, VCbody, R0
from k16c import KIl
from k16d import VRbody, VR
from k19b import KNMRT_H
from kasm import tsub, tinst, apply
import k20c as K20
from k20c import CV
del kh.L[:]

SPA_ = lambda E, m: "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (m, E)
NSPR = lambda E, M, m: "( A. o e. %s %s /\\ %s )" % (m, NM("( %s KAg o )" % E, M), NM("( %s KSp %s )" % (E, m), M))
KNMSP_H = lambda E, N, M: ("%s e. KEx" % E, ("%s e. _om" % N, SPA_(E, N)), "%s e. %s" % (M, PM))
KNMSP = lambda E, N, M: "( %s -> ( %s <-> %s ) )" % (tstr(KNMSP_H(E, N, M)), NM(E, M), NSPR(E, M, N))


def knmsp_at(p, c, E, El, N, Nl, spl, M, Ml):
    return c.st("syl3anc", [El, c.st("jca", [Nl, spl], "( %s e. _om /\\ %s )" % (N, SPA_(E, N))), Ml, p.st("knmsp", [], KNMSP(E, N, M))], "( %s <-> %s )" % (NM(E, M), NSPR(E, M, N)))


def gen_knmsp():
    p = P("knmsp", "The constants of an application spine with ` N ` arguments are in ` M ` iff those of its arguments and of its head are.")
    TA_t = ("E e. KEx", "M e. %s" % PM)
    TA = tstr(TA_t)
    BOD = lambda m: "( %s -> ( %s <-> %s ) )" % (SPA_("E", m), NM("E", "M"), NSPR("E", "M", m))
    PH = lambda m: "( %s -> %s )" % (TA, BOD(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    KS = lambda m: "( E KSp %s )" % m
    KA = lambda m: "( E KAg %s )" % m
    c0 = Ctx(p, TA_t)
    from k16d import SPF
    R0_ = "( rec ( %s , E ) ` (/) )" % SPF
    k0 = c0.st("syl2anc", [c0.st("elexd", [c0.get("E e. KEx")], "E e. _V"), c0.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("kspval", [], "( ( E e. _V /\\ (/) e. _om ) -> ( E KSp (/) ) = %s )" % R0_)], "( E KSp (/) ) = %s" % R0_)
    k0b = c0.st("eqtrd", [k0, c0.st("syl", [c0.get("E e. KEx"), p.st("rdg0g", [], "( E e. KEx -> %s = E )" % R0_)], "%s = E" % R0_)], "( E KSp (/) ) = E")
    b1 = nm_eq(p, c0, k0b, KS("(/)"), "E", "M")
    r0 = p.st("ral0", [], "A. o e. (/) %s" % NM(KA("o"), "M"))
    bt = p.st("biantrur", [r0], "( %s <-> %s )" % (NM(KS("(/)"), "M"), NSPR("E", "M", "(/)")))
    b2 = c0.st("bitr3d", [b1, c0.st("a1i", [bt], "( %s <-> %s )" % (NM(KS("(/)"), "M"), NSPR("E", "M", "(/)")))], "( %s <-> %s )" % (NM("E", "M"), NSPR("E", "M", "(/)")))
    base = c0.st("a1d", [b2], BOD("(/)"))
    c = Ctx(p, ((("n e. _om", PH("n")), TA_t), SPA_("E", "suc n")))
    sN, sE, sM = c.get("n e. _om"), c.get("E e. KEx"), c.get("M e. %s" % PM)
    T3 = lambda o: "( 1st ` ( E KSp %s ) ) = 3o" % o
    rs = ral_suc(p, "o", "n", T3("o"))
    sp = c.st("sylib", [c.get(SPA_("E", "suc n")), rs], "( %s /\\ %s )" % (SPA_("E", "n"), T3("n")))
    spn, t3n = c.st("simpld", [sp], SPA_("E", "n")), c.st("simprd", [sp], T3("n"))
    ih0 = c.st("mpd", [c.get(TA), c.get(PH("n"))], BOD("n"))
    ih = c.st("mpd", [spn, ih0], "( %s <-> %s )" % (NM("E", "M"), NSPR("E", "M", "n")))
    kx = c.st("syl3anc", [sE, sN, spn, p.st("kspex", [], "( ( E e. KEx /\\ n e. _om /\\ %s ) -> ( %s e. KEx /\\ A. o e. n %s e. KEx ) )" % (SPA_("E", "n"), KS("n"), KA("o")))],
              "( %s e. KEx /\\ A. o e. n %s e. KEx )" % (KS("n"), KA("o")))
    kK = c.st("simpld", [kx], "%s e. KEx" % KS("n"))
    A_, B_ = "( 1st ` ( 2nd ` %s ) )" % KS("n"), "( 2nd ` ( 2nd ` %s ) )" % KS("n")
    X3 = "<. 3o , <. %s , %s >. >." % (A_, B_)
    k3 = c.st("sylc", [kK, t3n, p.st("kex3", [], "( %s e. KEx -> ( ( 1st ` %s ) = 3o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (KS("n"), KS("n"), KS("n"), X3, A_, B_))],
              "( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (KS("n"), X3, A_, B_))
    eq = c.st("simpld", [k3], "%s = %s" % (KS("n"), X3))
    va, vb = p.st("fvex", [], "%s e. _V" % A_), p.st("fvex", [], "%s e. _V" % B_)
    x12 = c.st("bitrd", [nm_eq(p, c, eq, KS("n"), X3, "M"), nm_split(p, c, "3o", A_, B_, "M", sM, va, vb)], "( %s <-> ( %s /\\ %s ) )" % (NM(KS("n"), "M"), NM(A_, "M"), NM(B_, "M")))
    s2 = c.st("syl2anc", [sE, sN, p.st("kspsuc2", [], "( ( E e. KEx /\\ n e. _om ) -> %s = %s )" % (KS("suc n"), A_))], "%s = %s" % (KS("suc n"), A_))
    ag = c.st("syl2anc", [c.st("elexd", [sE], "E e. _V"), sN, p.st("kagval", [], "( ( E e. _V /\\ n e. _om ) -> %s = %s )" % (KA("n"), B_))], "%s = %s" % (KA("n"), B_))
    y1, y1t = rw(p, c, x12, "( %s <-> ( %s /\\ %s ) )" % (NM(KS("n"), "M"), NM(A_, "M"), NM(B_, "M")), c.st("eqcomd", [s2], "%s = %s" % (A_, KS("suc n"))), A_, KS("suc n"))
    y2, y2t = rw(p, c, y1, y1t, c.st("eqcomd", [ag], "%s = %s" % (B_, KA("n"))), B_, KA("n"))
    assert y2t == "( %s <-> ( %s /\\ %s ) )" % (NM(KS("n"), "M"), NM(KS("suc n"), "M"), NM(KA("n"), "M")), y2t
    BS = NM(KS("suc n"), "M")
    AG = NM(KA("n"), "M")
    y3 = c.st("bitrd", [y2, c.st("a1i", [p.st("ancom", [], "( ( %s /\\ %s ) <-> ( %s /\\ %s ) )" % (BS, AG, AG, BS))], "( ( %s /\\ %s ) <-> ( %s /\\ %s ) )" % (BS, AG, AG, BS))],
              "( %s <-> ( %s /\\ %s ) )" % (NM(KS("n"), "M"), AG, BS))
    AN = "A. o e. n %s" % NM(KA("o"), "M")
    t2 = c.st("anbi2d", [y3], "( ( %s /\\ %s ) <-> ( %s /\\ ( %s /\\ %s ) ) )" % (AN, NM(KS("n"), "M"), AN, AG, BS))
    t12 = c.st("bitrd", [ih, t2], "( %s <-> ( %s /\\ ( %s /\\ %s ) ) )" % (NM("E", "M"), AN, AG, BS))
    rs2 = ral_suc(p, "o", "n", NM(KA("o"), "M"))
    t3 = p.st("anass", [], "( ( ( %s /\\ %s ) /\\ %s ) <-> ( %s /\\ ( %s /\\ %s ) ) )" % (AN, AG, BS, AN, AG, BS))
    t4 = p.st("anbi1i", [rs2], "( %s <-> ( ( %s /\\ %s ) /\\ %s ) )" % (NSPR("E", "M", "suc n"), AN, AG, BS))
    t34 = p.st("bitri", [t4, t3], "( %s <-> ( %s /\\ ( %s /\\ %s ) ) )" % (NSPR("E", "M", "suc n"), AN, AG, BS))
    fin0 = c.st("bitr4d", [t12, c.st("a1i", [t34], "( %s <-> ( %s /\\ ( %s /\\ %s ) ) )" % (NSPR("E", "M", "suc n"), AN, AG, BS))], "( %s <-> %s )" % (NM("E", "M"), NSPR("E", "M", "suc n")))
    H0 = "( ( n e. _om /\\ %s ) /\\ %s )" % (PH("n"), TA)
    s1 = p.st("ex", [fin0], "( %s -> %s )" % (H0, BOD("suc n")))
    s2_ = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s3 = p.st("ex", [s2_], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PH("N"))
    c = Ctx(p, KNMSP_H("E", "N", "M"))
    a = c.st("syl", [c.get("N e. _om"), fin], PH("N"))
    b = c.st("mpd", [c.st("jca", [c.get("E e. KEx"), c.get("M e. %s" % PM)], TA), a], BOD("N"))
    c.st("mpd", [c.get(SPA_("E", "N")), b], "( %s <-> %s )" % (NM("E", "M"), NSPR("E", "M", "N")))
    p.done()


# ------------------------------------------------------------------ reindexing the arguments
KSBo = "( KSb ` <. N , suc o >. )"
KSBRE = "( %s e. N /\\ ( KSb ` <. N , suc %s >. ) = o )" % (KSBo, KSBo)


def gen_ksbre():
    p = P("ksbre", "Counting the arguments of a spine of length ` N ` from the other end twice gives back the position.")
    c = Ctx(p, ("N e. _om", "o e. N"))
    nN, oN = c.get("N e. _om"), c.get("o e. N")
    oo = c.st("syl2anc", [oN, nN, p.st("elnn", [], "( ( o e. N /\\ N e. _om ) -> o e. _om )")], "o e. _om")
    so = c.st("syl", [oo, p.st("peano2", [], "( o e. _om -> suc o e. _om )")], "suc o e. _om")
    ss = c.st("sylc", [c.st("syl", [nN, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), oN, p.st("ordsucss", [], "( Ord N -> ( o e. N -> suc o C_ N ) )")], "suc o C_ N")
    ex = c.st("mpbid", [ss, c.st("syl2anc", [so, nN, p.st("nnawordex", [], "( ( suc o e. _om /\\ N e. _om ) -> ( suc o C_ N <-> E. m e. _om ( suc o +o m ) = N ) )")],
                                  "( suc o C_ N <-> E. m e. _om ( suc o +o m ) = N )")], "E. m e. _om ( suc o +o m ) = N")
    cm = Ctx(p, (c.t, "m e. _om"))
    ce = Ctx(p, (cm.t, "( suc o +o m ) = N"))
    mm, e = ce.get("m e. _om"), ce.get("( suc o +o m ) = N")
    oo3 = up(p, oo, "o e. _om", [c.H, cm.H, ce.H])
    so3 = up(p, so, "suc o e. _om", [c.H, cm.H, ce.H])
    k0 = ce.st("syl2anc", [so3, mm, p.st("ksbadd", [], "( ( suc o e. _om /\\ m e. _om ) -> ( KSb ` <. ( suc o +o m ) , suc o >. ) = m )")], "( KSb ` <. ( suc o +o m ) , suc o >. ) = m")
    kA, _ = rw(p, ce, k0, "( KSb ` <. ( suc o +o m ) , suc o >. ) = m", e, "( suc o +o m )", "N")
    A = Arith(p, ce, {"o": oo3, "m": mm})
    eqA = A.eq("( suc o +o m )", "( suc m +o o )")
    nq = ce.st("eqtr3d", [e, eqA], "N = ( suc m +o o )")
    sm = ce.st("syl", [mm, p.st("peano2", [], "( m e. _om -> suc m e. _om )")], "suc m e. _om")
    w1 = ce.st("syl2anc", [sm, oo3, p.st("nnaword1", [], "( ( suc m e. _om /\\ o e. _om ) -> suc m C_ ( suc m +o o ) )")], "suc m C_ ( suc m +o o )")
    smN = ce.st("sseqtrrd", [w1, nq], "suc m C_ N")
    mN = ce.st("sylc", [ce.st("a1i", [p.st("vex", [], "m e. _V")], "m e. _V"), smN, p.st("sucssel", [], "( m e. _V -> ( suc m C_ N -> m e. N ) )")], "m e. N")
    k1 = ce.st("syl2anc", [sm, oo3, p.st("ksbadd", [], "( ( suc m e. _om /\\ o e. _om ) -> ( KSb ` <. ( suc m +o o ) , suc m >. ) = o )")], "( KSb ` <. ( suc m +o o ) , suc m >. ) = o")
    kB, _ = rw(p, ce, k1, "( KSb ` <. ( suc m +o o ) , suc m >. ) = o", ce.st("eqcomd", [nq], "( suc m +o o ) = N"), "( suc m +o o )", "N")
    G = lambda x: "( %s e. N /\\ ( KSb ` <. N , suc %s >. ) = o )" % (x, x)
    gm = ce.st("jca", [mN, kB], G("m"))
    g = ce.st("mpbird", [gm, ce.st("syl", [kA, p.st("!cong", [], "( %s = m -> ( %s <-> %s ) )" % (KSBo, G(KSBo), G("m")))], "( %s <-> %s )" % (G(KSBo), G("m")))], G(KSBo))
    r = p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( ( suc o +o m ) = N -> %s ) )" % (cm.H, KSBRE))], "( %s -> ( E. m e. _om ( suc o +o m ) = N -> %s ) )" % (c.H, KSBRE))
    c.st("mpd", [ex, r], KSBRE)
    p.done()


GCF = K20.GCF
KARGNM_H = (("N e. _om", "M e. %s" % PM), "A. k e. N %s" % NM("( %s ` k )" % GCF("B", "N"), "M"))
KARGNM = "A. o e. N %s" % NM("( B KAg o )", "M")


def gen_kargnm():
    p = P("kargnm", "If the arguments of a spine listed from the first have their constants in ` M ` , so do the arguments counted from the last.")
    c = Ctx(p, KARGNM_H)
    G = GCF("B", "N")
    BODY = lambda x: "( B KAg ( KSb ` <. N , suc %s >. ) )" % x

    def prove(c2):
        nN, oN = c2.get("N e. _om"), c2.get("o e. N")
        sb = c2.st("syl2anc", [nN, oN, p.st("ksbre", [], "( ( N e. _om /\\ o e. N ) -> %s )" % KSBRE)], KSBRE)
        kN, kb = c2.st("simpld", [sb], "%s e. N" % KSBo), c2.st("simprd", [sb], "( KSb ` <. N , suc %s >. ) = o" % KSBo)
        ng = rsp_at(p, c2, "k", KSBo, "N", lambda k: NM("( %s ` %s )" % (G, k), "M"), c2.get(KARGNM_H[1]), kN)
        ko = c2.st("syl2anc", [kN, nN, p.st("elnn", [], "( ( %s e. N /\\ N e. _om ) -> %s e. _om )" % (KSBo, KSBo))], "%s e. _om" % KSBo)
        fv = c2.st("syl", [ko, p.st("fvmpt", [p.st("!cong", [], "( c' = %s -> %s = %s )" % (KSBo, BODY("c'"), BODY(KSBo))), p.st("eqid", [], "%s = %s" % (G, G)), p.st("ovex", [], "%s e. _V" % BODY(KSBo))],
                                     "( %s e. _om -> ( %s ` %s ) = %s )" % (KSBo, G, KSBo, BODY(KSBo)))], "( %s ` %s ) = %s" % (G, KSBo, BODY(KSBo)))
        fv2, _ = rw(p, c2, fv, "( %s ` %s ) = %s" % (G, KSBo, BODY(KSBo)), kb, "( KSb ` <. N , suc %s >. )" % KSBo, "o")
        return c2.st("mpbid", [ng, nm_eq(p, c2, fv2, "( %s ` %s )" % (G, KSBo), "( B KAg o )", "M")], NM("( B KAg o )", "M"))
    ral_intro(p, c, "o", "o", "N", lambda o: NM("( B KAg %s )" % o, "M"), prove)
    p.done()


# ------------------------------------------------------------------ the constants of a constructor's type
NJ = "( %s +o %s )" % (Pp, Fs("J"))
BJ = Bs("J")
assert BJ == BD(Cs("J"), NJ)
SPNJ, SPHJ = K20.SPNj("J"), K20.SPHj("J")
NMCY = tsub(VC_.NMC, {"J": "J", "Y": "Y"})
NMGY = tsub(VC_.NMG, {"J": "J", "Y": "Y", "G": K20.GJ("J")})
KNMCS_H = ((HD_t[0], "J e. %s" % Mm, GCo("J")), (SPNJ, SPHJ), (("Y e. %s" % PM, "M e. %s" % PM, "Y C_ M"), "%s e. M" % Is, (NMCY, NMGY)))
KNMCS = NM(Cs("J"), "M")


def knmss_at(p, c, X, Xl, Yl, Ml, ssl, nl, Y="Y", M="M"):
    h = "( ( ( %s e. %s /\\ %s e. %s ) /\\ %s C_ %s ) /\\ %s e. KEx )" % (Y, PM, M, PM, Y, M, X)
    hl = c.st("jca", [c.st("jca", [c.st("jca", [Yl, Ml], "( %s e. %s /\\ %s e. %s )" % (Y, PM, M, PM)), ssl], "( ( %s e. %s /\\ %s e. %s ) /\\ %s C_ %s )" % (Y, PM, M, PM, Y, M)), Xl], h)
    return c.st("sylc", [hl, nl, p.st("knmss", [], "( %s -> ( %s -> %s ) )" % (h, NM(X, Y), NM(X, M)))], NM(X, M))


def gen_knmcs():
    p = P("knmcs", "The constants of a constructor's type are among the names its binder domains and index arguments mention and the type former's name.")
    c = Ctx(p, KNMCS_H)
    g = c.get
    gc = g(GCo("J"))
    G2 = "( %s e. _om /\\ %s /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (Ks("J"), KPS(Cs("J"), NJ), Qq, BJ)
    assert GCo("J") == "( ( %s e. KEx /\\ %s e. _om ) /\\ %s )" % (Cs("J"), Fs("J"), G2)
    g1 = c.st("simpld", [gc], "( %s e. KEx /\\ %s e. _om )" % (Cs("J"), Fs("J")))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs("J")), c.st("simprd", [g1], "%s e. _om" % Fs("J"))
    kpC = c.st("simp2d", [c.st("simprd", [gc], G2)], KPS(Cs("J"), NJ))
    sP, sQ = g("%s e. _om" % Pp), g("%s e. _om" % Qq)
    Yl, Ml, ssl = g("Y e. %s" % PM), g("M e. %s" % PM), g("Y C_ M")
    nJ = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Fs("J"), NJ))], "%s e. _om" % NJ)
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    tel = knmtel_at(p, c, Cs("J"), sC, NJ, nJ, kpC, "M", Ml)
    # the binder domains

    def pdm(c2):
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        wN = c2.get("w' e. %s" % NJ)
        nmY = rsp_at(p, c2, "k", "w'", NJ, lambda k: NM(DM(Cs("J"), k), "Y"), c2.get(NMCY), wN)
        wo = c2.st("syl2anc", [wN, L(nJ, "%s e. _om" % NJ), p.st("elnn", [], "( ( w' e. %s /\\ %s e. _om ) -> w' e. _om )" % (NJ, NJ))], "w' e. _om")
        sw = c2.st("sylc", [c2.st("syl", [L(nJ, "%s e. _om" % NJ), p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NJ, NJ))], "Ord %s" % NJ), wN,
                            p.st("ordsucss", [], "( Ord %s -> ( w' e. %s -> suc w' C_ %s ) )" % (NJ, NJ, NJ))], "suc w' C_ %s" % NJ)
        kps1 = kps_le_n(p, c2, Cs("J"), "suc w'", NJ, None, None, sw, L(kpC, KPS(Cs("J"), NJ)))
        bp = bd_pi(p, c2, Cs("J"), L(sC, "%s e. KEx" % Cs("J")), "w'", wo, kps1)
        assert bp["A"] == DM(Cs("J"), "w'")
        return knmss_at(p, c2, DM(Cs("J"), "w'"), bp["aK"], c2.get("Y e. %s" % PM), c2.get("M e. %s" % PM), c2.get("Y C_ M"), nmY)
    adm = ral_intro(p, c, "o", "w'", NJ, lambda o: NMD(Cs("J"), "M", o), pdm)
    # the body: a spine of the type former
    bK = c.st("syl3anc", [sC, nJ, kpC, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs("J"), NJ, KPS(Cs("J"), NJ), BJ))], "%s e. KEx" % BJ)
    spn = g(SPNJ)
    assert SPNJ == SPA_(BJ, NN)
    sp = knmsp_at(p, c, BJ, bK, NN, nn, spn, "M", Ml)
    LV = "( i e. _om |-> <. 4o , i >. )"
    HDt = "<. 2o , <. %s , %s >. >." % (Is, LV)
    assert SPHJ == "( %s KSp %s ) = %s" % (BJ, NN, HDt)
    lvV = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % LV)
    hd0 = c.st("syl", [Ml, p.st("knmcv", [p.st("fvex", [], "%s e. _V" % Is), lvV], "( M e. %s -> %s = if ( %s e. M , 1o , (/) ) )" % (PM, NMv(HDt, "M"), Is))], "%s = if ( %s e. M , 1o , (/) )" % (NMv(HDt, "M"), Is))
    hd1 = c.st("eqtrd", [hd0, c.st("syl", [g("%s e. M" % Is), p.st("iftrue", [], "( %s e. M -> if ( %s e. M , 1o , (/) ) = 1o )" % (Is, Is))], "if ( %s e. M , 1o , (/) ) = 1o" % Is)], NM(HDt, "M"))
    hd = c.st("mpbird", [hd1, nm_eq(p, c, g(SPHJ), "( %s KSp %s )" % (BJ, NN), HDt, "M")], NM("( %s KSp %s )" % (BJ, NN), "M"))
    # the arguments
    GG = K20.GJ("J")
    assert GG == GCF(BJ, NN)
    ka = apply(p, c, "kargnm", tinst(KARGNM_H, {"N": NN, "M": "Y", "B": BJ}), tsub(KARGNM, {"N": NN, "M": "Y", "B": BJ}), {"%s e. _om" % NN: nn})
    kx = c.st("syl3anc", [bK, nn, spn, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (BJ, NN, SPNJ, BJ, NN, NN, BJ))],
              "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (BJ, NN, NN, BJ))
    agK = c.st("simprd", [kx], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, BJ))
    AGo = lambda o: "( %s KAg %s )" % (BJ, o)

    def parg(c2):
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        wN = c2.get("w' e. %s" % NN)
        nY = rsp_at(p, c2, "o", "w'", NN, lambda o: NM(AGo(o), "Y"), L(ka, tsub(KARGNM, {"N": NN, "M": "Y", "B": BJ})), wN)
        aK = rsp_at(p, c2, "o", "w'", NN, lambda o: "%s e. KEx" % AGo(o), L(agK, "A. o e. %s ( %s KAg o ) e. KEx" % (NN, BJ)), wN)
        return knmss_at(p, c2, AGo("w'"), aK, c2.get("Y e. %s" % PM), c2.get("M e. %s" % PM), c2.get("Y C_ M"), nY)
    aM = ral_intro(p, c, "o", "w'", NN, lambda o: NM(AGo(o), "M"), parg)
    body = c.st("mpbird", [c.st("jca", [aM, hd], NSPR(BJ, "M", NN)), sp], NM(BJ, "M"))
    c.st("mpbird", [c.st("jca", [adm, body], NTELR(Cs("J"), "M", NJ)), tel], KNMCS)
    p.done()



# ------------------------------------------------------------------ the assignment of the extended environment
CV1 = "( LW ^m %s )" % D1
Z1 = "( %s X. { (/) } )" % D1
W_ = lambda X: "if ( %s e. %s , %s , %s )" % (X, CV1, X, Z1)


def gen_kwlw():
    p = P("kwlw", "The value at a constant, made total: a family of values in ` LW ` indexed by the level valuations, or the empty family.")
    a = p.st("fconst6", [p.st("lw0", [], "(/) e. LW")], "%s : %s --> LW" % (Z1, D1))
    eg = p.st("elmap", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D1)], "( %s e. %s <-> %s : %s --> LW )" % (Z1, CV1, Z1, D1))
    z = p.st("mpbir", [a, eg], "%s e. %s" % (Z1, CV1))
    t = p.st("eleq1d", [p.st("iftrue", [], "( X e. %s -> %s = X )" % (CV1, W_("X")))], "( X e. %s -> ( %s e. %s <-> X e. %s ) )" % (CV1, W_("X"), CV1, CV1))
    t1 = p.st("mpbird", [p.st("id", [], "( X e. %s -> X e. %s )" % (CV1, CV1)), t], "( X e. %s -> %s e. %s )" % (CV1, W_("X"), CV1))
    f = p.st("iffalse", [], "( -. X e. %s -> %s = %s )" % (CV1, W_("X"), Z1))
    f1 = p.st("eqeltrd", [f, p.st("a1i", [z], "( -. X e. %s -> %s e. %s )" % (CV1, Z1, CV1))], "( -. X e. %s -> %s e. %s )" % (CV1, W_("X"), CV1))
    p.st("pm2.61i", [t1, f1], "%s e. %s" % (W_("X"), CV1))
    p.done()


KMPTLW = "( ( X = ( s e. %s |-> ( F ` A ) ) /\\ A. s e. %s ( X ` s ) e. LW ) -> X e. %s )" % (D1, D1, CV1)


def gen_kmptlw():
    p = P("kmptlw", "A family over the level valuations with values in ` LW ` is in ` ( LW ^m ( _om ^m _om ) ) ` .")
    c = Ctx(p, ("X = ( s e. %s |-> ( F ` A ) )" % D1, "A. s e. %s ( X ` s ) e. LW" % D1))
    MP = "( s e. %s |-> ( F ` A ) )" % D1
    fn = p.st("fnmpti", [p.st("fvex", [], "( F ` A ) e. _V"), p.st("eqid", [], "%s = %s" % (MP, MP))], "%s Fn %s" % (MP, D1))
    xf = c.st("mpbird", [c.st("a1i", [fn], "%s Fn %s" % (MP, D1)), c.st("syl", [c.get("X = %s" % MP), p.st("fneq1", [], "( X = %s -> ( X Fn %s <-> %s Fn %s ) )" % (MP, D1, MP, D1))], "( X Fn %s <-> %s Fn %s )" % (D1, MP, D1))], "X Fn %s" % D1)
    ff = c.st("mpbird", [c.st("jca", [xf, c.get("A. s e. %s ( X ` s ) e. LW" % D1)], "( X Fn %s /\\ A. s e. %s ( X ` s ) e. LW )" % (D1, D1)),
                         c.st("a1i", [p.st("ffnfv", [], "( X : %s --> LW <-> ( X Fn %s /\\ A. s e. %s ( X ` s ) e. LW ) )" % (D1, D1, D1))], "( X : %s --> LW <-> ( X Fn %s /\\ A. s e. %s ( X ` s ) e. LW ) )" % (D1, D1, D1))], "X : %s --> LW" % D1)
    eg = p.st("elmap", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D1)], "( X e. %s <-> X : %s --> LW )" % (CV1, D1))
    c.st("mpbird", [ff, c.st("a1i", [eg], "( X e. %s <-> X : %s --> LW )" % (CV1, D1))], "X e. %s" % CV1)
    p.done()


UUg = lambda V, X, R: "( n' e. _om |-> if ( n' = %s , %s , ( %s ` n' ) ) )" % (R, W_(X), V)
KUPD = "( %s e. %s /\\ ( %s ` R ) = %s /\\ A. y' e. _om ( -. y' = R -> ( %s ` y' ) = ( V ` y' ) ) )" % (UUg("V", "X", "R"), D3, UUg("V", "X", "R"), W_("X"), UUg("V", "X", "R"))


def fv_mpt(p, var, F, body, x, vlab):
    """closed: ( x e. _om -> ( F ` x ) = body(x) ) for F = ( var e. _om |-> body(var) )"""
    return p.st("fvmpt", [p.st("!cong", [], "( %s = %s -> %s = %s )" % (var, x, body(var), body(x))), p.st("eqid", [], "%s = %s" % (F, F)), vlab], "( %s e. _om -> ( %s ` %s ) = %s )" % (x, F, x, body(x)))


def d3_of(p, c, F, var, body, prove_val):
    """( H -> F e. D3 ) for F = ( var e. _om |-> body(var) ), prove_val(c2) gives ( c2.H -> body(var) e. CV1 ) with c2 = c + var e. _om"""
    al = ral_intro(p, c, var, var, "_om", lambda v: "%s e. %s" % (body(v), CV1), prove_val)
    fm = c.st("sylib", [al, p.st("fmpt", [p.st("eqid", [], "%s = %s" % (F, F))], "( A. %s e. _om %s e. %s <-> %s : _om --> %s )" % (var, body(var), CV1, F, CV1))], "%s : _om --> %s" % (F, CV1))
    eg = p.st("elmap", [p.st("ovex", [], "%s e. _V" % CV1), p.st("omex", [], "_om e. _V")], "( %s e. %s <-> %s : _om --> %s )" % (F, D3, F, CV1))
    return c.st("mpbird", [fm, c.st("a1i", [eg], "( %s e. %s <-> %s : _om --> %s )" % (F, D3, F, CV1))], "%s e. %s" % (F, D3))


def tval(p, c, Tl, x, xl, T="T"):
    """( H -> ( T ` x ) e. CV1 ) from T e. D3 and x e. _om"""
    return c.st("syl2anc", [c.st("syl", [Tl, p.st("elmapi", [], "( %s e. %s -> %s : _om --> %s )" % (T, D3, T, CV1))], "%s : _om --> %s" % (T, CV1)), xl,
                            p.st("ffvelcdm", [], "( ( %s : _om --> %s /\\ %s e. _om ) -> ( %s ` %s ) e. %s )" % (T, CV1, x, T, x, CV1))], "( %s ` %s ) e. %s" % (T, x, CV1))


def gen_kupd():
    p = P("kupd", "Changing an assignment at one name: the result is an assignment, with the new value there and the old values elsewhere.")
    c = Ctx(p, ("V e. %s" % D3, "R e. _om"))
    F = UUg("V", "X", "R")
    body = lambda v: "if ( %s = R , %s , ( V ` %s ) )" % (v, W_("X"), v)
    wl = p.st("kwlw", [], "%s e. %s" % (W_("X"), CV1))

    def pv(c2):
        return c2.st("syl2anc", [c2.st("a1i", [wl], "%s e. %s" % (W_("X"), CV1)), tval(p, c2, c2.get("V e. %s" % D3), "n'", c2.get("n' e. _om"), "V"),
                                 p.st("ifcl", [], "( ( %s e. %s /\\ ( V ` n' ) e. %s ) -> %s e. %s )" % (W_("X"), CV1, CV1, body("n'"), CV1))], "%s e. %s" % (body("n'"), CV1))
    d3 = d3_of(p, c, F, "n'", body, pv)
    wV = p.st("elexi", [wl], "%s e. _V" % W_("X"))
    fvx = lambda x: fv_mpt(p, "n'", F, body, x, p.st("ifex", [wV, p.st("fvex", [], "( V ` %s ) e. _V" % x)], "%s e. _V" % body(x)))
    rR = c.st("syl", [c.get("R e. _om"), fvx("R")], "( %s ` R ) = %s" % (F, body("R")))
    rR2 = c.st("eqtrd", [rR, c.st("a1i", [p.st("ax-mp", [p.st("eqid", [], "R = R"), p.st("iftrue", [], "( R = R -> %s = %s )" % (body("R"), W_("X")))], "%s = %s" % (body("R"), W_("X")))], "%s = %s" % (body("R"), W_("X")))],
                "( %s ` R ) = %s" % (F, W_("X")))
    cb = Ctx(p, (c.t, "y' e. _om"))
    cn = Ctx(p, (cb.t, "-. y' = R"))
    e1 = cn.st("syl", [cn.get("y' e. _om"), fvx("y'")], "( %s ` y' ) = %s" % (F, body("y'")))
    e2 = cn.st("syl", [cn.get("-. y' = R"), p.st("iffalse", [], "( -. y' = R -> %s = ( V ` y' ) )" % body("y'"))], "%s = ( V ` y' )" % body("y'"))
    e3 = cn.st("eqtrd", [e1, e2], "( %s ` y' ) = ( V ` y' )" % F)
    r = p.st("ralrimiva", [p.st("ex", [e3], "( %s -> ( -. y' = R -> ( %s ` y' ) = ( V ` y' ) ) )" % (cb.H, F))], "( %s -> A. y' e. _om ( -. y' = R -> ( %s ` y' ) = ( V ` y' ) ) )" % (c.H, F))
    c.st("3jca", [d3, rR2, r], KUPD)
    p.done()



VI = "( KVi ` <. D , T >. )"
IOT = lambda x: "( iota_ b' e. %s %s = %s )" % (Mm, x, Ks("b'"))
VCx = lambda x, T="T": "( KVc ` <. D , <. %s , %s >. >. )" % (x, T)
EXK = lambda x: "E. b' e. %s %s = %s" % (Mm, x, Ks("b'"))
IF1b = lambda x: "if ( %s , %s , ( T ` %s ) )" % (EXK(x), W_(VCx(IOT(x))), x)
IF1 = lambda x: "if ( %s = %s , %s , %s )" % (x, Is, W_(VI), IF1b(x))
U1 = "( a' e. _om |-> %s )" % IF1("a'")
INJ = "A. j e. %s A. k e. %s ( %s = %s -> j = k )" % (Mm, Mm, Ks("j"), Ks("k"))
KU1_H = (("T e. %s" % D3, "Y e. %s" % PM), ("%s e. _om" % Is, "A. j e. %s %s e. _om" % (Mm, Ks("j"))),
         (("-. %s e. Y" % Is, "A. j e. %s -. %s e. Y" % (Mm, Ks("j"))), ("A. j e. %s -. %s = %s" % (Mm, Ks("j"), Is), INJ)))
KU1C = lambda j: "( %s ` %s ) = %s" % (U1, Ks(j), W_(VCx(j)))
KU1 = "( %s e. %s /\\ ( %s ` %s ) = %s /\\ ( A. j e. %s %s /\\ A. o e. Y ( %s ` o ) = ( T ` o ) ) )" % (U1, D3, U1, Is, W_(VI), Mm, KU1C("j"), U1)


def gen_kindu1():
    p = P("kindu1", "The assignment that gives the type former and the constructors their values (made total) and keeps the old values elsewhere.")
    c = Ctx(p, KU1_H)
    g = c.get
    wl = lambda X: p.st("kwlw", [], "%s e. %s" % (W_(X), CV1))
    wv = lambda X: p.st("elexi", [wl(X)], "%s e. _V" % W_(X))
    vx_ = lambda x: p.st("ifex", [wv(VI), p.st("ifex", [wv(VCx(IOT(x))), p.st("fvex", [], "( T ` %s ) e. _V" % x)], "%s e. _V" % IF1b(x))], "%s e. _V" % IF1(x))
    fvx = lambda x: fv_mpt(p, "a'", U1, IF1, x, vx_(x))

    def pv(c2):
        x = "a'"
        i2 = c2.st("syl2anc", [c2.st("a1i", [wl(VCx(IOT(x)))], "%s e. %s" % (W_(VCx(IOT(x))), CV1)), tval(p, c2, c2.get("T e. %s" % D3), x, c2.get("a' e. _om")),
                               p.st("ifcl", [], "( ( %s e. %s /\\ ( T ` %s ) e. %s ) -> %s e. %s )" % (W_(VCx(IOT(x))), CV1, x, CV1, IF1b(x), CV1))], "%s e. %s" % (IF1b(x), CV1))
        return c2.st("syl2anc", [c2.st("a1i", [wl(VI)], "%s e. %s" % (W_(VI), CV1)), i2, p.st("ifcl", [], "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (W_(VI), CV1, IF1b(x), CV1, IF1(x), CV1))], "%s e. %s" % (IF1(x), CV1))
    d3 = d3_of(p, c, U1, "a'", IF1, pv)
    # the type former
    e1 = c.st("syl", [g("%s e. _om" % Is), fvx(Is)], "( %s ` %s ) = %s" % (U1, Is, IF1(Is)))
    e2 = p.st("ax-mp", [p.st("eqid", [], "%s = %s" % (Is, Is)), p.st("iftrue", [], "( %s = %s -> %s = %s )" % (Is, Is, IF1(Is), W_(VI)))], "%s = %s" % (IF1(Is), W_(VI)))
    ei = c.st("eqtrd", [e1, c.st("a1i", [e2], "%s = %s" % (IF1(Is), W_(VI)))], "( %s ` %s ) = %s" % (U1, Is, W_(VI)))
    # the constructors

    def pc(c2):
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        mM = c2.get("%s e. %s" % (CV, Mm))
        kw = rsp_at(p, c2, "j", CV, Mm, lambda j: "%s e. _om" % Ks(j), c2.get("A. j e. %s %s e. _om" % (Mm, Ks("j"))), mM)
        ne = rsp_at(p, c2, "j", CV, Mm, lambda j: "-. %s = %s" % (Ks(j), Is), c2.get("A. j e. %s -. %s = %s" % (Mm, Ks("j"), Is)), mM)
        K0 = Ks(CV)
        f1 = c2.st("syl", [kw, fvx(K0)], "( %s ` %s ) = %s" % (U1, K0, IF1(K0)))
        f2 = c2.st("syl", [ne, p.st("iffalse", [], "( -. %s = %s -> %s = %s )" % (K0, Is, IF1(K0), IF1b(K0)))], "%s = %s" % (IF1(K0), IF1b(K0)))
        ex = c2.st("sylancl", [mM, p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("rspcev", [p.st("!cong", [], "( b' = %s -> ( %s = %s <-> %s = %s ) )" % (CV, K0, Ks("b'"), K0, K0))],
                                                                         "( ( %s e. %s /\\ %s = %s ) -> %s )" % (CV, Mm, K0, K0, EXK(K0)))], EXK(K0))
        f3 = c2.st("syl", [ex, p.st("iftrue", [], "( %s -> %s = %s )" % (EXK(K0), IF1b(K0), W_(VCx(IOT(K0)))))], "%s = %s" % (IF1b(K0), W_(VCx(IOT(K0)))))
        # the constructor named K0 is m'
        cb = Ctx(p, (c2.t, "b' e. %s" % Mm))
        bM = cb.get("b' e. %s" % Mm)
        inj = rsp_at(p, cb, "k", "b'", Mm, lambda k: "( %s = %s -> %s = %s )" % (K0, Ks(k), CV, k),
                     rsp_at(p, cb, "j", CV, Mm, lambda j: "A. k e. %s ( %s = %s -> %s = k )" % (Mm, Ks(j), Ks("k"), j), cb.get(INJ), up(p, mM, "%s e. %s" % (CV, Mm), [c2.H, cb.H])), bM)
        fw = cb.st("imbitrdi", [inj, p.st("eqcom", [], "( %s = b' <-> b' = %s )" % (CV, CV))], "( %s = %s -> b' = %s )" % (K0, Ks("b'"), CV))
        bw0 = p.st("mpbiri", [p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("!cong", [], "( b' = %s -> ( %s = %s <-> %s = %s ) )" % (CV, K0, Ks("b'"), K0, K0))], "( b' = %s -> %s = %s )" % (CV, K0, Ks("b'")))
        bi = cb.st("impbid", [fw, cb.st("a1i", [bw0], "( b' = %s -> %s = %s )" % (CV, K0, Ks("b'")))], "( %s = %s <-> b' = %s )" % (K0, Ks("b'"), CV))
        io = p.st("riota5", [mM, bi], "( %s -> %s = %s )" % (c2.H, IOT(K0), CV))
        f4 = c2.st("syl", [io, p.st("!cong", [], "( %s = %s -> %s = %s )" % (IOT(K0), CV, W_(VCx(IOT(K0))), W_(VCx(CV))))], "%s = %s" % (W_(VCx(IOT(K0))), W_(VCx(CV))))
        return c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [f1, f2], "( %s ` %s ) = %s" % (U1, K0, IF1b(K0))), f3], "( %s ` %s ) = %s" % (U1, K0, W_(VCx(IOT(K0))))), f4], KU1C(CV))
    rc = ral_intro(p, c, "j", CV, Mm, KU1C, pc)
    # the old names

    def po(c2):
        oY = c2.get("o e. Y")
        yo = c2.st("syl", [c2.get("Y e. %s" % PM), p.st("elpwi", [], "( Y e. %s -> Y C_ _om )" % PM)], "Y C_ _om")
        oo = c2.st("sseldd", [yo, oY], "o e. _om")
        nI = c2.st("neneqd", [c2.st("syl2anc", [oY, c2.get("-. %s e. Y" % Is), p.st("nelne2", [], "( ( o e. Y /\\ -. %s e. Y ) -> o =/= %s )" % (Is, Is))], "o =/= %s" % Is)], "-. o = %s" % Is)

        def pb(c3):
            nk = rsp_at(p, c3, "j", "b'", Mm, lambda j: "-. %s e. Y" % Ks(j), c3.get("A. j e. %s -. %s e. Y" % (Mm, Ks("j"))), c3.get("b' e. %s" % Mm))
            return c3.st("neneqd", [c3.st("syl2anc", [up(p, oY, "o e. Y", [c2.H, c3.H]), nk, p.st("nelne2", [], "( ( o e. Y /\\ -. %s e. Y ) -> o =/= %s )" % (Ks("b'"), Ks("b'")))], "o =/= %s" % Ks("b'"))], "-. o = %s" % Ks("b'"))
        rb = ral_intro(p, c2, "b'", "b'", Mm, lambda b: "-. o = %s" % Ks(b), pb)
        nx = c2.st("sylib", [rb, p.st("ralnex", [], "( A. b' e. %s -. o = %s <-> -. %s )" % (Mm, Ks("b'"), EXK("o")))], "-. %s" % EXK("o"))
        f1 = c2.st("syl", [oo, fvx("o")], "( %s ` o ) = %s" % (U1, IF1("o")))
        f2 = c2.st("syl", [nI, p.st("iffalse", [], "( -. o = %s -> %s = %s )" % (Is, IF1("o"), IF1b("o")))], "%s = %s" % (IF1("o"), IF1b("o")))
        f3 = c2.st("syl", [nx, p.st("iffalse", [], "( -. %s -> %s = ( T ` o ) )" % (EXK("o"), IF1b("o")))], "%s = ( T ` o )" % IF1b("o"))
        return c2.st("eqtrd", [c2.st("eqtrd", [f1, f2], "( %s ` o ) = %s" % (U1, IF1b("o"))), f3], "( %s ` o ) = ( T ` o )" % U1)
    ro = ral_intro(p, c, "o", "o", "Y", lambda o: "( %s ` %s ) = ( T ` %s )" % (U1, o, o), po)
    c.st("3jca", [d3, ei, c.st("jca", [rc, ro], "( A. j e. %s %s /\\ A. o e. Y ( %s ` o ) = ( T ` o ) )" % (Mm, KU1C("j"), U1))], KU1)
    p.done()



Z0 = "( _om X. { (/) } )"


def gen_kz0():
    p = P("kz0", "The level valuation sending every level variable to zero.")
    a = p.st("fconst6", [p.st("peano1", [], "(/) e. _om")], "%s : _om --> _om" % Z0)
    eg = p.st("elmap", [p.st("omex", [], "_om e. _V"), p.st("omex", [], "_om e. _V")], "( %s e. %s <-> %s : _om --> _om )" % (Z0, D1, Z0))
    p.st("mpbir", [a, eg], "%s e. %s" % (Z0, D1))
    p.done()


RTD, NRD = K20A.RTD, K20A.NRD
RTK3 = "( %s e. KEx /\\ %s e. _om /\\ %s )" % (RTD, NRD, KPS(RTD, NRD))


def gen_krtkps():
    p = P("krtkps", "The recursor type of a declaration is an expression with ` NR ` leading binder types.")
    c = Ctx(p, HD_t)
    g = c.get
    f = VR_.rt_facts(p, c)
    kr = c.st("syl", [g("D e. _V"), p.st("krtp", [], "( D e. _V -> %s = %s )" % (RTD, VR_.RTp))], "%s = %s" % (RTD, VR_.RTp))
    rk = c.st("eqeltrd", [kr, f["rtK"]], "%s e. KEx" % RTD)
    sP, sQ, sM = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm)
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM})
    assert NRD == VR_.NR
    nr = A.mem(NRD)
    kp, _ = rw(p, c, f["kpRT"], KPS(VR_.RTp, NRD), c.st("eqcomd", [kr], "%s = %s" % (VR_.RTp, RTD)), VR_.RTp, RTD)
    c.st("3jca", [rk, nr, kp], RTK3)
    p.done()


# ------------------------------------------------------------------ the assignment exists
Y_ = K20.Y_
FRESH = (("-. %s e. %s" % (Is, Y_), "-. R e. %s" % Y_, "A. j e. %s -. %s e. %s" % (Mm, Ks("j"), Y_)),
         ("-. %s = R" % Is, "A. j e. %s ( -. %s = %s /\\ -. %s = R )" % (Mm, Ks("j"), Is, Ks("j")), INJ))
KINDU_H = (("T e. %s" % D3, "%s e. %s" % (Y_, PM), FRESH), ((HD_t[0], GC, "R e. _om"), (K20.SHI, K20.G3, K20.SHJ), K20.CLH),
           ((K20.NMAd, K20.NMJd, K20.UNIFd), (K20.NMCG, K20.SEMS)))
BODYU = lambda u: "( %s /\\ ( %s /\\ %s ) /\\ %s )" % (tsub(K20.AGRd, {"U": u}), tsub(K20.UIV, {"U": u}), tsub(K20.KVCALL, {"U": u}), tsub(K20.URd, {"U": u}))
KINDU = "E. u e. %s %s" % (D3, BODYU("u"))
VR1 = VR("D", "T", U1)
UU = UUg(U1, VR1, "R")
MPK = "( r' e. %s |-> %s )" % (Mm, Ks("r'"))
RNK = "ran %s" % MPK
YI = "( %s u. { %s } )" % (Y_, Is)
YP = "( %s u. %s )" % (YI, RNK)
ZS = K20.ZS


def mem_cv1(p, c, X, valeq, body, typ):
    """( H -> X e. CV1 ) from ( H -> X = body ), body = ( s e. D1 |-> ( F ` A ) ), and typ(c2) giving ( c2.H -> ( X ` e' ) e. LW ) in c2 = c + e' e. D1"""
    al = ral_intro(p, c, "s", ZS, D1, lambda s_: "( %s ` %s ) e. LW" % (X, s_), typ)
    assert body.startswith("( s e. %s |-> ( " % D1)
    km = p.st("kmptlw", [], "( ( %s = %s /\\ A. s e. %s ( %s ` s ) e. LW ) -> %s e. %s )" % (X, body, D1, X, X, CV1))
    return c.st("syl2anc", [valeq, al, km], "%s e. %s" % (X, CV1))


def lw_of(p, c, X, E, El, z, zl, r, rl, V, Vl, vlab):
    """from ( H -> X e. KIl(E, r, z, V) ) get ( H -> X e. LW )"""
    KK = KIl(E, r, z, V)
    kl = c.st("syl2anc", [El, c.st("3jca", [zl, rl, Vl], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (z, D1, r, D2, V, D3)),
                          p.st("kilw", [], "( ( %s e. KEx /\\ ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) ) -> %s e. LW )" % (E, z, D1, r, D2, V, D3, KK))], "%s e. LW" % KK)
    return c.st("syl2anc", [kl, vlab, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (KK, X, KK, X))], "%s e. LW" % X)


def yp_basic(p, c, kom, sI, yo):
    """the names YP: a set of naturals containing the old names, the type former and the constructors"""
    kor = c.st("sylib", [kom, p.st("cbvralvw", [p.st("!cong", [], "( j = r' -> ( %s e. _om <-> %s e. _om ) )" % (Ks("j"), Ks("r'")))], "( A. j e. %s %s e. _om <-> A. r' e. %s %s e. _om )" % (Mm, Ks("j"), Mm, Ks("r'")))],
               "A. r' e. %s %s e. _om" % (Mm, Ks("r'")))
    ksub = c.st("syl", [kor, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MPK, MPK))], "( A. r' e. %s %s e. _om -> %s C_ _om )" % (Mm, Ks("r'"), RNK))], "%s C_ _om" % RNK)
    isub = c.st("syl", [sI, p.st("snssi", [], "( %s e. _om -> { %s } C_ _om )" % (Is, Is))], "{ %s } C_ _om" % Is)
    yisub = c.st("sylib", [c.st("jca", [yo, isub], "( %s C_ _om /\\ { %s } C_ _om )" % (Y_, Is)), p.st("unss", [], "( ( %s C_ _om /\\ { %s } C_ _om ) <-> %s C_ _om )" % (Y_, Is, YI))], "%s C_ _om" % YI)
    ypsub = c.st("sylib", [c.st("jca", [yisub, ksub], "( %s C_ _om /\\ %s C_ _om )" % (YI, RNK)), p.st("unss", [], "( ( %s C_ _om /\\ %s C_ _om ) <-> %s C_ _om )" % (YI, RNK, YP))], "%s C_ _om" % YP)
    ep = p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("elpw2g", [], "( _om e. _V -> ( %s e. ~P _om <-> %s C_ _om ) )" % (YP, YP))], "( %s e. ~P _om <-> %s C_ _om )" % (YP, YP))
    ypP = c.st("mpbird", [ypsub, c.st("a1i", [ep], "( %s e. ~P _om <-> %s C_ _om )" % (YP, YP))], "%s e. %s" % (YP, PM))
    yyp = c.st("a1i", [p.st("sstri", [p.st("ssun1", [], "%s C_ %s" % (Y_, YI)), p.st("ssun1", [], "%s C_ %s" % (YI, YP))], "%s C_ %s" % (Y_, YP))], "%s C_ %s" % (Y_, YP))
    iv = p.st("fvex", [], "%s e. _V" % Is)
    iy0 = p.st("ax-mp", [p.st("ax-mp", [iv, p.st("snidg", [], "( %s e. _V -> %s e. { %s } )" % (Is, Is, Is))], "%s e. { %s }" % (Is, Is)), p.st("elun2", [], "( %s e. { %s } -> %s e. %s )" % (Is, Is, Is, YI))], "%s e. %s" % (Is, YI))
    iyp = c.st("a1i", [p.st("ax-mp", [iy0, p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (Is, YI, Is, YP))], "%s e. %s" % (Is, YP))], "%s e. %s" % (Is, YP))

    def pky(c2):
        mM = c2.get("%s e. %s" % (CV, Mm))
        K0 = Ks(CV)
        er = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % K0), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPK, MPK))], "( %s e. _V -> ( %s e. %s <-> E. r' e. %s %s = %s ) )" % (K0, K0, RNK, Mm, K0, Ks("r'")))],
                   "( %s e. %s <-> E. r' e. %s %s = %s )" % (K0, RNK, Mm, K0, Ks("r'")))
        ex = c2.st("sylancl", [mM, p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("rspcev", [p.st("!cong", [], "( r' = %s -> ( %s = %s <-> %s = %s ) )" % (CV, K0, Ks("r'"), K0, K0))], "( ( %s e. %s /\\ %s = %s ) -> E. r' e. %s %s = %s )" % (CV, Mm, K0, K0, Mm, K0, Ks("r'")))],
                   "E. r' e. %s %s = %s" % (Mm, K0, Ks("r'")))
        kr = c2.st("mpbird", [ex, c2.st("a1i", [er], "( %s e. %s <-> E. r' e. %s %s = %s )" % (K0, RNK, Mm, K0, Ks("r'")))], "%s e. %s" % (K0, RNK))
        return c2.st("syl", [kr, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (K0, RNK, K0, YP))], "%s e. %s" % (K0, YP))
    kyp = ral_intro(p, c, "j'", CV, Mm, lambda j: "%s e. %s" % (Ks(j), YP), pky)
    return dict(ypsub=ypsub, ypP=ypP, yyp=yyp, iyp=iyp, kyp=kyp)


def yp_names(p, c, d, sA, yP, z0, rsub=None, extra=None):
    """the declaration's types mention only names in YP"""
    ypP, yyp, iyp, kyp = d['ypP'], d['yyp'], d['iyp'], d['kyp']
    nmAY, _ = K20.nm_as(p, c)
    nmA = knmss_at(p, c, As, sA, yP, ypP, yyp, nmAY, Y=Y_, M=YP)

    def pnc(c2):
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        mM = c2.get("%s e. %s" % (CV, Mm))
        gcj = rsp_at(p, c2, "j'", CV, Mm, GCo, c2.get(GC), mM)
        S3 = "( %s /\\ %s /\\ %s )" % (K20.SPNj(CV), K20.SPHj(CV), K20.SHPj(CV))
        shj = rsp_at(p, c2, "j", CV, Mm, lambda j: "( %s /\\ %s /\\ %s )" % (K20.SPNj(j), K20.SPHj(j), K20.SHPj(j)), c2.get(K20.SHJ), mM)
        ncg = rsp_at(p, c2, "j", CV, Mm, lambda j: "( %s /\\ %s )" % (K20.NMCj(j), K20.NMGj(j)), c2.get(K20.NMCG), mM)
        f = {GCo(CV): gcj, K20.SPNj(CV): c2.st("simp1d", [shj], K20.SPNj(CV)), K20.SPHj(CV): c2.st("simp2d", [shj], K20.SPHj(CV)),
             K20.NMCj(CV): c2.st("simpld", [ncg], K20.NMCj(CV)), K20.NMGj(CV): c2.st("simprd", [ncg], K20.NMGj(CV)),
             "%s e. %s" % (YP, PM): L(ypP, "%s e. %s" % (YP, PM)), "%s C_ %s" % (Y_, YP): L(yyp, "%s C_ %s" % (Y_, YP)), "%s e. %s" % (Is, YP): L(iyp, "%s e. %s" % (Is, YP))}
        return apply(p, c2, "knmcs", tinst(KNMCS_H, {"J": CV, "Y": Y_, "M": YP}), NM(Cs(CV), YP), f)
    nmC = ral_intro(p, c, "j'", CV, Mm, lambda j: NM(Cs(j), YP), pnc)
    NCA = "A. j' e. %s %s" % (Mm, NM(Cs("j'"), YP))
    KYA = "A. j' e. %s %s e. %s" % (Mm, Ks("j'"), YP)
    nmR = apply(p, c, "knmrt", tinst(KNMRT_H, rsub or {"M": YP, "S": Z0}), NM(RTD, YP),
                dict({"%s e. %s" % (Z0, D1): z0, "%s e. %s" % (YP, PM): ypP, NM(As, YP): nmA, NCA: nmC, "%s e. %s" % (Is, YP): iyp, KYA: kyp}, **(extra or {})))
    return dict(nmA=nmA, nmC=nmC, nmR=nmR)

def gen_kindu():
    p = P("kindu", "Under the semantic hypotheses and with fresh, distinct names, there is an assignment agreeing with a given one on the old names and giving the type former, the constructors and the recursor their values.")
    c = Ctx(p, KINDU_H)
    g = c.get
    tD, yP, sD, sI, sR = g("T e. %s" % D3), g("%s e. %s" % (Y_, PM)), g("D e. _V"), g("%s e. _om" % Is), g("R e. _om")
    nIY, nRY, nKY, nIR, nK2 = g(FRESH[0][0]), g(FRESH[0][1]), g(FRESH[0][2]), g(FRESH[1][0]), g(FRESH[1][1])
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    tV = c.st("elexd", [tD], "T e. _V")
    K2 = lambda j: "( -. %s = %s /\\ -. %s = R )" % (Ks(j), Is, Ks(j))
    nKI = ral_intro(p, c, "j", CV, Mm, lambda j: "-. %s = %s" % (Ks(j), Is), lambda c2: c2.st("simpld", [rsp_at(p, c2, "j", CV, Mm, K2, c2.get(FRESH[1][1]), c2.get("%s e. %s" % (CV, Mm)))], "-. %s = %s" % (Ks(CV), Is)))
    nKR = ral_intro(p, c, "j", CV, Mm, lambda j: "-. %s = R" % Ks(j), lambda c2: c2.st("simprd", [rsp_at(p, c2, "j", CV, Mm, K2, c2.get(FRESH[1][1]), c2.get("%s e. %s" % (CV, Mm)))], "-. %s = R" % Ks(CV)))
    G2 = lambda j: "( %s e. _om /\\ %s /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (Ks(j), KPS(Cs(j), "( %s +o %s )" % (Pp, Fs(j))), Qq, Bs(j))
    kom = ral_intro(p, c, "j", CV, Mm, lambda j: "%s e. _om" % Ks(j),
                    lambda c2: c2.st("simp1d", [c2.st("simprd", [rsp_at(p, c2, "j'", CV, Mm, GCo, c2.get(GC), c2.get("%s e. %s" % (CV, Mm)))], G2(CV))], "%s e. _om" % Ks(CV)))
    # the type former's value is a family in LW
    sA = g("%s e. KEx" % As)

    def tvi(c2):
        zl = c2.get("%s e. %s" % (ZS, D1))
        sem = rsp_at(p, c2, "l'", ZS, D1, K20.SEMB, c2.get(K20.SEMS), zl)
        ub = c2.st("simp1d", [sem], tsub(K20.UBs, {"S": ZS}))
        vi = apply(p, c2, "kvityp", tinst(VI_.KVI_H, {"S": ZS}), "( %s ` %s ) e. %s" % (VI, ZS, KIl(As, R0, ZS, "T")), {tsub(K20.UBs, {"S": ZS}): ub})
        return lw_of(p, c2, "( %s ` %s )" % (VI, ZS), As, up(p, sA, "%s e. KEx" % As, [c.H, c2.H]), ZS, zl, R0, up(p, r0, "%s e. %s" % (R0, D2), [c.H, c2.H]), "T", c2.get("T e. %s" % D3), vi)
    vie = c.st("syl2anc", [sD, tV, p.st("kvival", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (VI, VIbody("D", "T")))], "%s = %s" % (VI, VIbody("D", "T")))
    vic = mem_cv1(p, c, VI, vie, VIbody("D", "T"), tvi)
    # the assignment with the type former and the constructors
    u1 = apply(p, c, "kindu1", tinst(KU1_H, {"Y": Y_}), tsub(KU1, {"Y": Y_}), {"A. j e. %s %s e. _om" % (Mm, Ks("j")): kom, "A. j e. %s -. %s = %s" % (Mm, Ks("j"), Is): nKI})
    U1C = "A. j e. %s %s" % (Mm, KU1C("j"))
    U1O = "A. o e. %s ( %s ` o ) = ( T ` o )" % (Y_, U1)
    u1D = c.st("simp1d", [u1], "%s e. %s" % (U1, D3))
    u1I = c.st("simp2d", [u1], "( %s ` %s ) = %s" % (U1, Is, W_(VI)))
    u13 = c.st("simp3d", [u1], "( %s /\\ %s )" % (U1C, U1O))
    u1C, u1O = c.st("simpld", [u13], U1C), c.st("simprd", [u13], U1O)
    # and the recursor
    KUPDi = tinst(KUPD, {"V": U1, "X": VR1})
    uu = apply(p, c, "kupd", tinst(("V e. %s" % D3, "R e. _om"), {"V": U1}), KUPDi, {"%s e. %s" % (U1, D3): u1D})
    UUO = "A. y' e. _om ( -. y' = R -> ( %s ` y' ) = ( %s ` y' ) )" % (UU, U1)
    uuD = c.st("simp1d", [uu], "%s e. %s" % (UU, D3))
    uuR = c.st("simp2d", [uu], "( %s ` R ) = %s" % (UU, W_(VR1)))
    uuO = c.st("simp3d", [uu], UUO)

    def uu_u1(c2, x, xl, nl):
        r = rsp_at(p, c2, "y'", x, "_om", lambda y: "( -. %s = R -> ( %s ` %s ) = ( %s ` %s ) )" % (y, UU, y, U1, y), up(p, uuO, UUO, [c.H, c2.H]) if c2 is not c else uuO, xl)
        return c2.st("mpd", [nl, r], "( %s ` %s ) = ( %s ` %s )" % (UU, x, U1, x))
    # agreement on the old names
    yo = c.st("syl", [yP, p.st("elpwi", [], "( %s e. %s -> %s C_ _om )" % (Y_, PM, Y_))], "%s C_ _om" % Y_)

    def pagr(c2):
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        wY = c2.get("w' e. %s" % Y_)
        wo = c2.st("sseldd", [L(yo, "%s C_ _om" % Y_), wY], "w' e. _om")
        nW = c2.st("neneqd", [c2.st("syl2anc", [wY, c2.get("-. R e. %s" % Y_), p.st("nelne2", [], "( ( w' e. %s /\\ -. R e. %s ) -> w' =/= R )" % (Y_, Y_))], "w' =/= R")], "-. w' = R")
        e1 = uu_u1(c2, "w'", wo, nW)
        e2 = rsp_at(p, c2, "o", "w'", Y_, lambda o: "( %s ` %s ) = ( T ` %s )" % (U1, o, o), L(u1O, U1O), wY)
        return c2.st("eqcomd", [c2.st("eqtrd", [e1, e2], "( %s ` w' ) = ( T ` w' )" % UU)], "( T ` w' ) = ( %s ` w' )" % UU)
    agr = ral_intro(p, c, "o", "w'", Y_, lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UU, o), pagr)
    AGRU = tsub(K20.AGRd, {"U": UU})
    # the type former
    UIVU = tsub(K20.UIV, {"U": UU})
    e1 = uu_u1(c, Is, sI, nIR)
    wi = c.st("syl", [vic, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (VI, CV1, W_(VI), VI))], "%s = %s" % (W_(VI), VI))
    uiv = c.st("eqtrd", [c.st("eqtrd", [e1, u1I], "( %s ` %s ) = %s" % (UU, Is, W_(VI))), wi], UIVU)
    # the constructors
    KVCU = lambda j: "( %s ` %s ) = ( KVc ` <. D , <. %s , %s >. >. )" % (UU, Ks(j), j, UU)

    def pkv(c3):
        L3 = lambda lab, st: up(p, lab, st, [c.H, c3.H])
        mM = c3.get("%s e. %s" % (CV, Mm))
        f3 = K20.ctor_ctx(p, c, c3, kvc=False)
        kw = rsp_at(p, c3, "j", CV, Mm, lambda j: "%s e. _om" % Ks(j), L3(kom, "A. j e. %s %s e. _om" % (Mm, Ks("j"))), mM)
        nk = rsp_at(p, c3, "j", CV, Mm, lambda j: "-. %s = R" % Ks(j), L3(nKR, "A. j e. %s -. %s = R" % (Mm, Ks("j"))), mM)
        e1 = uu_u1(c3, Ks(CV), kw, nk)
        e2 = rsp_at(p, c3, "j", CV, Mm, KU1C, L3(u1C, U1C), mM)
        mo = c3.st("syl2anc", [mM, c3.get("%s e. _om" % Mm), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (CV, Mm, Mm, CV))], "%s e. _om" % CV)
        NJm = "( %s +o %s )" % (Pp, Fs(CV))
        nj = c3.st("syl2anc", [c3.get("%s e. _om" % Pp), f3["%s e. _om" % Fs(CV)], p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Fs(CV), NJm))], "%s e. _om" % NJm)
        HN = tinst(K20A.KVCNM_H, {"J": CV, "U": UU, "Y": Y_})
        vn = apply(p, c3, "kvcnm", HN, "%s = %s" % (VCx(CV), VCx(CV, UU)),
                   dict(f3, **{"%s e. _om" % CV: mo, "%s e. %s" % (UU, D3): L3(uuD, "%s e. %s" % (UU, D3)), AGRU: L3(agr, AGRU), "%s e. _om" % NJm: nj}))
        GG = K20.GJ(CV)

        def tvc(c4x):
            c4, L4, f = K20.lev_ctx(p, c, c3, f3, False, tD=tD)
            assert c4.H == c4x.H
            extra = {"%s e. %s" % (UU, D3): up(p, uuD, "%s e. %s" % (UU, D3), [c.H, c3.H, c4.H]), UIVU: up(p, uiv, UIVU, [c.H, c3.H, c4.H]), AGRU: up(p, agr, AGRU, [c.H, c3.H, c4.H])}
            H_vc = tinst(VC_.KVC_H, {"S": ZS, "J": CV, "G": GG, "Y": Y_, "U": UU})
            CVC = "( %s ` %s ) e. %s" % (VCx(CV, UU), ZS, KIl(Cs(CV), R0, ZS, UU))
            vc = apply(p, c4, "kvctyp", H_vc, CVC, dict(f, **extra))
            return lw_of(p, c4, "( %s ` %s )" % (VCx(CV, UU), ZS), Cs(CV), f["%s e. KEx" % Cs(CV)], ZS, c4.get("%s e. %s" % (ZS, D1)), R0, up(p, r0, "%s e. %s" % (R0, D2), [c.H, c3.H, c4.H]),
                         UU, extra["%s e. %s" % (UU, D3)], vc)
        vcb = c3.st("syl3anc", [L3(sD, "D e. _V"), c3.st("a1i", [p.st("vex", [], "%s e. _V" % CV)], "%s e. _V" % CV), c3.st("elexd", [L3(uuD, "%s e. %s" % (UU, D3))], "%s e. _V" % UU),
                                p.st("kvcval", [], "( ( D e. _V /\\ %s e. _V /\\ %s e. _V ) -> %s = %s )" % (CV, UU, VCx(CV, UU), VCbody("D", CV, UU)))], "%s = %s" % (VCx(CV, UU), VCbody("D", CV, UU)))
        vcu = mem_cv1(p, c3, VCx(CV, UU), vcb, VCbody("D", CV, UU), tvc)
        vct = c3.st("eqeltrd", [vn, vcu], "%s e. %s" % (VCx(CV), CV1))
        wc = c3.st("syl", [vct, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (VCx(CV), CV1, W_(VCx(CV)), VCx(CV)))], "%s = %s" % (W_(VCx(CV)), VCx(CV)))
        return c3.st("eqtrd", [c3.st("eqtrd", [c3.st("eqtrd", [e1, e2], "( %s ` %s ) = %s" % (UU, Ks(CV), W_(VCx(CV)))), wc], "( %s ` %s ) = %s" % (UU, Ks(CV), VCx(CV))), vn], KVCU(CV))
    kvc = ral_intro(p, c, "j", CV, Mm, KVCU, pkv)
    KVCALLU = tsub(K20.KVCALL, {"U": UU})
    assert KVCALLU == "A. j e. %s %s" % (Mm, KVCU("j"))
    # the names the recursor's type mentions
    z0 = c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    rk3 = apply(p, c, "krtkps", tinst(HD_t, {"S": Z0}), RTK3, {"%s e. %s" % (Z0, D1): z0})
    rtK, nrd, kpR = c.st("simp1d", [rk3], "%s e. KEx" % RTD), c.st("simp2d", [rk3], "%s e. _om" % NRD), c.st("simp3d", [rk3], KPS(RTD, NRD))
    d_yp = yp_basic(p, c, kom, sI, yo)
    ypsub, ypP, yyp, iyp, kyp = d_yp['ypsub'], d_yp['ypP'], d_yp['yyp'], d_yp['iyp'], d_yp['kyp']
    # R is not among them
    nRI = c.st("mtbird", [nIR, c.st("a1i", [p.st("eqcom", [], "( R = %s <-> %s = R )" % (Is, Is))], "( R = %s <-> %s = R )" % (Is, Is))], "-. R = %s" % Is)
    nRs = c.st("mtbird", [nRI, c.st("syl", [sR, p.st("elsng", [], "( R e. _om -> ( R e. { %s } <-> R = %s ) )" % (Is, Is))], "( R e. { %s } <-> R = %s )" % (Is, Is))], "-. R e. { %s }" % Is)

    def nun(nA, nB, A_, B_):
        o_ = c.st("mpbird", [c.st("jca", [nA, nB], "( -. R e. %s /\\ -. R e. %s )" % (A_, B_)), c.st("a1i", [p.st("ioran", [], "( -. ( R e. %s \\/ R e. %s ) <-> ( -. R e. %s /\\ -. R e. %s ) )" % (A_, B_, A_, B_))],
                                                                                                                "( -. ( R e. %s \\/ R e. %s ) <-> ( -. R e. %s /\\ -. R e. %s ) )" % (A_, B_, A_, B_))], "-. ( R e. %s \\/ R e. %s )" % (A_, B_))
        return c.st("mtbird", [o_, c.st("a1i", [p.st("elun", [], "( R e. ( %s u. %s ) <-> ( R e. %s \\/ R e. %s ) )" % (A_, B_, A_, B_))], "( R e. ( %s u. %s ) <-> ( R e. %s \\/ R e. %s ) )" % (A_, B_, A_, B_))],
                    "-. R e. ( %s u. %s )" % (A_, B_))
    nRYI = nun(nRY, nRs, Y_, "{ %s }" % Is)

    def prk(c2):
        nk = rsp_at(p, c2, "j", "r'", Mm, lambda j: "-. %s = R" % Ks(j), up(p, nKR, "A. j e. %s -. %s = R" % (Mm, Ks("j")), [c.H, c2.H]), c2.get("r' e. %s" % Mm))
        return c2.st("mtbird", [nk, c2.st("a1i", [p.st("eqcom", [], "( R = %s <-> %s = R )" % (Ks("r'"), Ks("r'")))], "( R = %s <-> %s = R )" % (Ks("r'"), Ks("r'")))], "-. R = %s" % Ks("r'"))
    rk_ = ral_intro(p, c, "r'", "r'", Mm, lambda r: "-. R = %s" % Ks(r), prk)
    nex = c.st("sylib", [rk_, p.st("ralnex", [], "( A. r' e. %s -. R = %s <-> -. E. r' e. %s R = %s )" % (Mm, Ks("r'"), Mm, Ks("r'")))], "-. E. r' e. %s R = %s" % (Mm, Ks("r'")))
    erR = c.st("syl", [c.st("elexd", [sR], "R e. _V"), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPK, MPK))], "( R e. _V -> ( R e. %s <-> E. r' e. %s R = %s ) )" % (RNK, Mm, Ks("r'")))],
               "( R e. %s <-> E. r' e. %s R = %s )" % (RNK, Mm, Ks("r'")))
    nRK = c.st("mtbird", [nex, erR], "-. R e. %s" % RNK)
    nRYP = nun(nRYI, nRK, YI, RNK)
    # the old assignment and the new agree on these names

    def pag1(c2):
        wY = c2.get("w' e. %s" % YP)
        wo = c2.st("sseldd", [up(p, ypsub, "%s C_ _om" % YP, [c.H, c2.H]), wY], "w' e. _om")
        nW = c2.st("neneqd", [c2.st("syl2anc", [wY, up(p, nRYP, "-. R e. %s" % YP, [c.H, c2.H]), p.st("nelne2", [], "( ( w' e. %s /\\ -. R e. %s ) -> w' =/= R )" % (YP, YP))], "w' =/= R")], "-. w' = R")
        return c2.st("eqcomd", [uu_u1(c2, "w'", wo, nW)], "( %s ` w' ) = ( %s ` w' )" % (U1, UU))
    agr1 = ral_intro(p, c, "o", "w'", YP, lambda o: "( %s ` %s ) = ( %s ` %s )" % (U1, o, UU, o), pag1)
    d_nm = yp_names(p, c, d_yp, sA, yP, z0)
    nmA, nmC, nmR = d_nm['nmA'], d_nm['nmC'], d_nm['nmR']
    tel = knmtel_at(p, c, RTD, rtK, NRD, nrd, kpR, YP, ypP)
    nd = c.st("simpld", [c.st("mpbid", [nmR, tel], NTELR(RTD, YP, NRD))], "A. o e. %s %s" % (NRD, NMD(RTD, YP, "o")))
    nms = c.st("sylib", [nd, p.st("cbvralvw", [p.st("!cong", [], "( o = k -> ( %s <-> %s ) )" % (NMD(RTD, YP, "o"), NMD(RTD, YP, "k")))], "( A. o e. %s %s <-> A. k e. %s %s )" % (NRD, NMD(RTD, YP, "o"), NRD, NMD(RTD, YP, "k")))],
               "A. k e. %s %s" % (NRD, NMD(RTD, YP, "k")))
    VRU = VR("D", "T", UU)
    vrn = apply(p, c, "kvrnm", tinst(K20A.KVRNM_H, {"U": U1, "V": UU, "Y": YP}), "%s = %s" % (VR1, VRU),
                {"T e. _V": tV, "%s e. %s" % (U1, D3): u1D, "%s e. %s" % (UU, D3): uuD, "%s e. %s" % (YP, PM): ypP, "A. o e. %s ( %s ` o ) = ( %s ` o )" % (YP, U1, UU): agr1,
                 "%s e. KEx" % RTD: rtK, "%s e. _om" % NRD: nrd, KPS(RTD, NRD): kpR, "A. k e. %s %s" % (NRD, NMD(RTD, YP, "k")): nms})

    def tvr(c4):
        L4 = lambda lab, st: up(p, lab, st, [c.H, c4.H])
        zl = c4.get("%s e. %s" % (ZS, D1))
        sem = rsp_at(p, c4, "l'", ZS, D1, K20.SEMB, c4.get(K20.SEMS), zl)
        f = {"%s e. %s" % (UU, D3): L4(uuD, "%s e. %s" % (UU, D3)), UIVU: L4(uiv, UIVU), KVCALLU: L4(kvc, KVCALLU), AGRU: L4(agr, AGRU),
             tsub(K20.HLEs, {"S": ZS}): c4.st("simp2d", [sem], tsub(K20.HLEs, {"S": ZS}))}
        vr = apply(p, c4, "kvrtyp", tinst(VR_.KVRTYP_H, {"S": ZS, "Y": Y_, "U": UU}), "( %s ` %s ) e. %s" % (VRU, ZS, KIl(RTD, R0, ZS, UU)), f)
        return lw_of(p, c4, "( %s ` %s )" % (VRU, ZS), RTD, L4(rtK, "%s e. KEx" % RTD), ZS, zl, R0, L4(r0, "%s e. %s" % (R0, D2)), UU, f["%s e. %s" % (UU, D3)], vr)
    vrb = c.st("syl3anc", [sD, tV, c.st("elexd", [uuD], "%s e. _V" % UU), p.st("kvrval", [], "( ( D e. _V /\\ T e. _V /\\ %s e. _V ) -> %s = %s )" % (UU, VRU, VRbody("D", "T", UU)))], "%s = %s" % (VRU, VRbody("D", "T", UU)))
    vru = mem_cv1(p, c, VRU, vrb, VRbody("D", "T", UU), tvr)
    vr1c = c.st("eqeltrd", [vrn, vru], "%s e. %s" % (VR1, CV1))
    wr = c.st("syl", [vr1c, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (VR1, CV1, W_(VR1), VR1))], "%s = %s" % (W_(VR1), VR1))
    URU = tsub(K20.URd, {"U": UU})
    ur = c.st("eqtrd", [c.st("eqtrd", [uuR, wr], "( %s ` R ) = %s" % (UU, VR1)), vrn], URU)
    body = c.st("3jca", [agr, c.st("jca", [uiv, kvc], "( %s /\\ %s )" % (UIVU, KVCALLU)), ur], BODYU(UU))
    c.st("syl2anc", [uuD, body, p.st("rspcev", [p.st("!cong", [], "( u = %s -> ( %s <-> %s ) )" % (UU, BODYU("u"), BODYU(UU)))], "( ( %s e. %s /\\ %s ) -> %s )" % (UU, D3, BODYU(UU), KINDU))], KINDU)
    p.done()


if __name__ == "__main__":
    gen_knmsp()
    gen_ksbre()
    gen_kargnm()
    gen_knmcs()
    gen_kwlw()
    gen_kmptlw()
    gen_kupd()
    gen_kindu1()
    gen_kz0()
    gen_krtkps()
    gen_kindu()
    open("k20d.msrc", "w").write("\n".join(kh.L) + "\n")
