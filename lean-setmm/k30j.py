#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), tenth part: generic
facts about a field's domain lifted twice, used to compare the induction
hypotheses of the right side of a rule with those of the recursor's value.
` knmdl ` : lifting a telescope does not change which of its binder types
mention a constant set ( ` kdmlift ` , ` knmlift ` ); ` kdmlk ` : a binder
type of a lifted level instance is the lifted level instance of the binder
type; ` kbkg ` : an expression instantiated at levels ` G ` and lifted
twice has the binder count, the binder shape and the body of the
expression; ` kdagl ` : two such lifts (by ` A1 ` , ` L1 ` and by ` A2 ` ,
` L2 ` above the same cut ` K ` ) have the same binder types at valuations
reached with equal tuples from bases whose read-back valuations agree
( ` kdmliftc ` twice, ` kiinsl ` , ` kxtbk ` , ` kxteq ` ), the domain
hypothesis of ` kcutr ` .  Writes k30j.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, KPS, rw, up, trep
from k13c import ral_intro, rsp_at
from k16a import BD, DM, LIFT, INSL
from k16b import KLO
from k16c import XTl, KIl
from k16d import kps_le_n, elnn_l, fvmpt_at

NPIn = lambda x: "|^| { n e. _om | -. ( 1st ` ( ( KBd ` %s ) ` n ) ) = 5o }" % x


def dm_kex(p, c, E, El, k, kl_om, kpsk1):
    """( H -> DM(E,k) e. KEx ) from E e. KEx , k e. _om , KPS(E, suc k)"""
    kp = kps_le_n(p, c, E, k, "suc %s" % k, None, None, c.st("a1i", [p.st("sssucid", [], "%s C_ suc %s" % (k, k))], "%s C_ suc %s" % (k, k)), kpsk1)
    bK = c.st("syl3anc", [El, kl_om, kp, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( KBd ` %s ) ` %s ) e. KEx )" % (E, k, KPS(E, k), E, k))], "( ( KBd ` %s ) ` %s ) e. KEx" % (E, k))
    f5 = rsp_at(p, c, "k", k, "suc %s" % k, lambda x: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (E, x), kpsk1,
                c.st("syl", [kl_om, p.st("sucidg", [], "( %s e. _om -> %s e. suc %s )" % (k, k, k))], "%s e. suc %s" % (k, k)))
    B = "( ( KBd ` %s ) ` %s )" % (E, k)
    K5 = "( %s = <. 5o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >. /\\ ( ( 1st ` ( 2nd ` %s ) ) e. KEx /\\ ( 2nd ` ( 2nd ` %s ) ) e. KEx ) )" % (B, B, B, B, B)
    k5 = c.st("sylc", [bK, f5, p.st("kex5", [], "( %s e. KEx -> ( ( 1st ` %s ) = 5o -> %s ) )" % (B, B, K5))], K5)
    return c.st("simpld", [c.st("simprd", [k5], "( ( 1st ` ( 2nd ` %s ) ) e. KEx /\\ ( 2nd ` ( 2nd ` %s ) ) e. KEx )" % (B, B))], "%s e. KEx" % DM(E, k))


def sucss(p, c, o, ol, N, Nl):
    """( H -> suc o C_ N ) from o e. N , N e. _om"""
    return c.st("mpd", [ol, c.st("syl", [c.st("syl", [Nl, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (N, N))], "Ord %s" % N),
                                         p.st("ordsucss", [], "( Ord %s -> ( %s e. %s -> suc %s C_ %s ) )" % (N, o, N, o, N))], "( %s e. %s -> suc %s C_ %s )" % (o, N, o, N))], "suc %s C_ %s" % (o, N))


# ------------------------------------------------------------------ knmdl
LC = LIFT("E", "C", "(/)")
KNMDL_H = (("E e. KEx", "N e. _om", KPS("E", "N")), ("C e. _om", "Y e. ~P _om"))
NMB = lambda k: "( ( KNm ` %s ) ` Y ) = ( ( KNm ` %s ) ` Y )" % (DM(LC, k), DM("E", k))
KNMDL_C = "A. k e. N %s" % NMB("k")


def gen_knmdl():
    p = P("knmdl", "A binder type of a lifted telescope mentions the constants that the telescope's binder type mentions.")
    c = Ctx(p, KNMDL_H)
    g = c.get
    sE, sN, kpN, sC, sY = g("E e. KEx"), g("N e. _om"), g(KPS("E", "N")), g("C e. _om"), g("Y e. ~P _om")
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. N %s = %s /\\ %s = %s ) )" % (LC, KPS(LC, "N"), DM(LC, "k"), LIFT(DM("E", "k"), "C", "( (/) +o k )"), BD(LC, "N"), LIFT(BD("E", "N"), "C", "( (/) +o N )"))
    kl = c.st("syl2anc", [c.st("3jca", [sE, sN, kpN], "( E e. KEx /\\ N e. _om /\\ %s )" % KPS("E", "N")), c.st("jca", [sC, z0], "( C e. _om /\\ (/) e. _om )"),
                          p.st("kdmlift", [], "( ( ( E e. KEx /\\ N e. _om /\\ %s ) /\\ ( C e. _om /\\ (/) e. _om ) ) -> %s )" % (KPS("E", "N"), KL))], KL)
    DME = "A. k e. N %s = %s" % (DM(LC, "k"), LIFT(DM("E", "k"), "C", "( (/) +o k )"))
    dmL = c.st("simpld", [c.st("simp3d", [kl], "( %s /\\ %s = %s )" % (DME, BD(LC, "N"), LIFT(BD("E", "N"), "C", "( (/) +o N )")))], DME)

    def pk(c2):
        ch = [c.H, c2.H]
        L = lambda lab, s: up(p, lab, s, ch)
        dN = c2.get("d e. N")
        do = elnn_l(p, c2, "d", dN, "N", L(sN, "N e. _om"))
        e1 = rsp_at(p, c2, "k", "d", "N", lambda k: "%s = %s" % (DM(LC, k), LIFT(DM("E", k), "C", "( (/) +o %s )" % k)), L(dmL, DME), dN)
        kp1 = kps_le_n(p, c2, "E", "suc d", "N", None, None, sucss(p, c2, "d", dN, "N", L(sN, "N e. _om")), L(kpN, KPS("E", "N")))
        dK = dm_kex(p, c2, "E", L(sE, "E e. KEx"), "d", do, kp1)
        zd = c2.st("syl2anc", [L(z0, "(/) e. _om"), do, p.st("nnacl", [], "( ( (/) e. _om /\\ d e. _om ) -> ( (/) +o d ) e. _om )")], "( (/) +o d ) e. _om")
        nm = c2.st("syl2anc", [c2.st("jca", [dK, L(sC, "C e. _om")], "( %s e. KEx /\\ C e. _om )" % DM("E", "d")), c2.st("jca", [L(sY, "Y e. ~P _om"), zd], "( Y e. ~P _om /\\ ( (/) +o d ) e. _om )"),
                                p.st("knmlift", [], "( ( ( %s e. KEx /\\ C e. _om ) /\\ ( Y e. ~P _om /\\ ( (/) +o d ) e. _om ) ) -> ( ( KNm ` %s ) ` Y ) = ( ( KNm ` %s ) ` Y ) )" % (
                                    DM("E", "d"), LIFT(DM("E", "d"), "C", "( (/) +o d )"), DM("E", "d")))],
                     "( ( KNm ` %s ) ` Y ) = ( ( KNm ` %s ) ` Y )" % (LIFT(DM("E", "d"), "C", "( (/) +o d )"), DM("E", "d")))
        a = c2.st("fveq1d", [c2.st("fveq2d", [e1], "( KNm ` %s ) = ( KNm ` %s )" % (DM(LC, "d"), LIFT(DM("E", "d"), "C", "( (/) +o d )")))],
                  "( ( KNm ` %s ) ` Y ) = ( ( KNm ` %s ) ` Y )" % (DM(LC, "d"), LIFT(DM("E", "d"), "C", "( (/) +o d )")))
        return c2.st("eqtrd", [a, nm], NMB("d"))
    ral_intro(p, c, "k", "d", "N", NMB, pk)
    p.done()


# ------------------------------------------------------------------ kdmlk
KDMLK_H = (("E e. KEx", "F e. _om", KPS("E", "F")), ("K e. F", "C e. _om", "G e. %s" % KLO))
KDMLK_C = "%s = %s" % (DM(LIFT(INSL("E", "G"), "C", "(/)"), "K"), LIFT(INSL(DM("E", "K"), "G"), "C", "K"))


def gen_kdmlk():
    p = P("kdmlk", "A binder type of a lifted level instance of a telescope is the lifted level instance of the binder type, above the earlier binders.")
    c = Ctx(p, KDMLK_H)
    g = c.get
    sE, sF, kpF, kF, sC, sG = g("E e. KEx"), g("F e. _om"), g(KPS("E", "F")), g("K e. F"), g("C e. _om"), g("G e. %s" % KLO)
    IB = INSL("E", "G")
    KI1 = "( %s e. KEx /\\ %s /\\ ( A. k e. F %s = %s /\\ %s = %s ) )" % (IB, KPS(IB, "F"), DM(IB, "k"), INSL(DM("E", "k"), "G"), BD(IB, "F"), INSL(BD("E", "F"), "G"))
    ki1 = c.st("syl2anc", [c.st("3jca", [sE, sF, kpF], "( E e. KEx /\\ F e. _om /\\ %s )" % KPS("E", "F")), sG,
                           p.st("kdminsl", [], "( ( ( E e. KEx /\\ F e. _om /\\ %s ) /\\ G e. %s ) -> %s )" % (KPS("E", "F"), KLO, KI1))], KI1)
    ibK, kpIB = c.st("simp1d", [ki1], "%s e. KEx" % IB), c.st("simp2d", [ki1], KPS(IB, "F"))
    dmIB = c.st("simpld", [c.st("simp3d", [ki1], "( A. k e. F %s = %s /\\ %s = %s )" % (DM(IB, "k"), INSL(DM("E", "k"), "G"), BD(IB, "F"), INSL(BD("E", "F"), "G")))],
                "A. k e. F %s = %s" % (DM(IB, "k"), INSL(DM("E", "k"), "G")))
    L0 = LIFT(IB, "C", "(/)")
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. F %s = %s /\\ %s = %s ) )" % (L0, KPS(L0, "F"), DM(L0, "k"), LIFT(DM(IB, "k"), "C", "( (/) +o k )"), BD(L0, "F"), LIFT(BD(IB, "F"), "C", "( (/) +o F )"))
    kl = c.st("syl2anc", [c.st("3jca", [ibK, sF, kpIB], "( %s e. KEx /\\ F e. _om /\\ %s )" % (IB, KPS(IB, "F"))), c.st("jca", [sC, z0], "( C e. _om /\\ (/) e. _om )"),
                          p.st("kdmlift", [], "( ( ( %s e. KEx /\\ F e. _om /\\ %s ) /\\ ( C e. _om /\\ (/) e. _om ) ) -> %s )" % (IB, KPS(IB, "F"), KL))], KL)
    dmL = c.st("simpld", [c.st("simp3d", [kl], "( A. k e. F %s = %s /\\ %s = %s )" % (DM(L0, "k"), LIFT(DM(IB, "k"), "C", "( (/) +o k )"), BD(L0, "F"), LIFT(BD(IB, "F"), "C", "( (/) +o F )")))],
               "A. k e. F %s = %s" % (DM(L0, "k"), LIFT(DM(IB, "k"), "C", "( (/) +o k )")))
    d1 = rsp_at(p, c, "k", "K", "F", lambda k: "%s = %s" % (DM(L0, k), LIFT(DM(IB, k), "C", "( (/) +o %s )" % k)), dmL, kF)
    d2 = rsp_at(p, c, "k", "K", "F", lambda k: "%s = %s" % (DM(IB, k), INSL(DM("E", k), "G")), dmIB, kF)
    sK = elnn_l(p, c, "K", kF, "F", sF)
    k0 = c.st("syl", [sK, p.st("nna0r", [], "( K e. _om -> ( (/) +o K ) = K )")], "( (/) +o K ) = K")
    e1, E1 = rw(p, c, d1, "%s = %s" % (DM(L0, "K"), LIFT(DM(IB, "K"), "C", "( (/) +o K )")), d2, DM(IB, "K"), INSL(DM("E", "K"), "G"))
    e2, E2 = rw(p, c, e1, E1, k0, "( (/) +o K )", "K")
    assert E2 == KDMLK_C
    p.done()


# ------------------------------------------------------------------ kbkg
BKG = LIFT(LIFT(INSL("X", "G"), "A", "K"), "L", "(/)")
NX = NPIn("X")
BDG = LIFT(LIFT(INSL(BD("X", NX), "G"), "A", "( K +o %s )" % NX), "L", NX)
KBKG_H = (("X e. KEx", "G e. %s" % KLO), ("A e. _om", "K e. _om", "L e. _om"))
KBKG_C = "( ( ( KNy ` X ) = %s /\\ %s = %s ) /\\ ( %s e. KEx /\\ %s ) /\\ %s = %s )" % (NX, NPIn(BKG), NX, BKG, KPS(BKG, NX), BD(BKG, NX), BDG)


def gen_kbkg():
    p = P("kbkg", "An expression instantiated at levels and lifted twice has the expression's binder count, as many binder types, and the expression's body after them instantiated and lifted twice.")
    c = Ctx(p, KBKG_H)
    g = c.get
    sX, sG, sA, sK, sL = g("X e. KEx"), g("G e. %s" % KLO), g("A e. _om"), g("K e. _om"), g("L e. _om")
    pe = c.st("syl", [sX, p.st("knpiexn", [], "( X e. KEx -> ( %s e. _om /\\ A. k e. %s ( 1st ` ( ( KBd ` X ) ` k ) ) = 5o /\\ -. ( 1st ` ( ( KBd ` X ) ` %s ) ) = 5o ) )" % (NX, NX, NX))],
              "( %s e. _om /\\ A. k e. %s ( 1st ` ( ( KBd ` X ) ` k ) ) = 5o /\\ -. ( 1st ` ( ( KBd ` X ) ` %s ) ) = 5o )" % (NX, NX, NX))
    nO, kpX = c.st("simp1d", [pe], "%s e. _om" % NX), c.st("simp2d", [pe], KPS("X", NX))
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    IX = INSL("X", "G")
    KI1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (IX, KPS(IX, NX), NX, DM(IX, "k"), INSL(DM("X", "k"), "G"), BD(IX, NX), INSL(BD("X", NX), "G"))
    ki1 = c.st("syl2anc", [c.st("3jca", [sX, nO, kpX], "( X e. KEx /\\ %s e. _om /\\ %s )" % (NX, KPS("X", NX))), sG,
                           p.st("kdminsl", [], "( ( ( X e. KEx /\\ %s e. _om /\\ %s ) /\\ G e. %s ) -> %s )" % (NX, KPS("X", NX), KLO, KI1))], KI1)
    ixK, kpIX = c.st("simp1d", [ki1], "%s e. KEx" % IX), c.st("simp2d", [ki1], KPS(IX, NX))
    bdIX = c.st("simprd", [c.st("simp3d", [ki1], "( A. k e. %s %s = %s /\\ %s = %s )" % (NX, DM(IX, "k"), INSL(DM("X", "k"), "G"), BD(IX, NX), INSL(BD("X", NX), "G")))], "%s = %s" % (BD(IX, NX), INSL(BD("X", NX), "G")))
    L1 = LIFT(IX, "A", "K")
    KL1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (L1, KPS(L1, NX), NX, DM(L1, "k"), LIFT(DM(IX, "k"), "A", "( K +o k )"), BD(L1, NX), LIFT(BD(IX, NX), "A", "( K +o %s )" % NX))
    kl1 = c.st("syl2anc", [c.st("3jca", [ixK, nO, kpIX], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (IX, NX, KPS(IX, NX))), c.st("jca", [sA, sK], "( A e. _om /\\ K e. _om )"),
                           p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( A e. _om /\\ K e. _om ) ) -> %s )" % (IX, NX, KPS(IX, NX), KL1))], KL1)
    l1K, kpL1 = c.st("simp1d", [kl1], "%s e. KEx" % L1), c.st("simp2d", [kl1], KPS(L1, NX))
    bdL1 = c.st("simprd", [c.st("simp3d", [kl1], "( A. k e. %s %s = %s /\\ %s = %s )" % (NX, DM(L1, "k"), LIFT(DM(IX, "k"), "A", "( K +o k )"), BD(L1, NX), LIFT(BD(IX, NX), "A", "( K +o %s )" % NX)))],
                "%s = %s" % (BD(L1, NX), LIFT(BD(IX, NX), "A", "( K +o %s )" % NX)))
    KL2 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (BKG, KPS(BKG, NX), NX, DM(BKG, "k"), LIFT(DM(L1, "k"), "L", "( (/) +o k )"), BD(BKG, NX), LIFT(BD(L1, NX), "L", "( (/) +o %s )" % NX))
    kl2 = c.st("syl2anc", [c.st("3jca", [l1K, nO, kpL1], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (L1, NX, KPS(L1, NX))), c.st("jca", [sL, z0], "( L e. _om /\\ (/) e. _om )"),
                           p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( L e. _om /\\ (/) e. _om ) ) -> %s )" % (L1, NX, KPS(L1, NX), KL2))], KL2)
    bkK, kpBK = c.st("simp1d", [kl2], "%s e. KEx" % BKG), c.st("simp2d", [kl2], KPS(BKG, NX))
    bd2 = c.st("simprd", [c.st("simp3d", [kl2], "( A. k e. %s %s = %s /\\ %s = %s )" % (NX, DM(BKG, "k"), LIFT(DM(L1, "k"), "L", "( (/) +o k )"), BD(BKG, NX), LIFT(BD(L1, NX), "L", "( (/) +o %s )" % NX)))],
               "%s = %s" % (BD(BKG, NX), LIFT(BD(L1, NX), "L", "( (/) +o %s )" % NX)))
    n0 = c.st("syl", [nO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (NX, NX, NX))], "( (/) +o %s ) = %s" % (NX, NX))
    b1, B1 = rw(p, c, bd2, "%s = %s" % (BD(BKG, NX), LIFT(BD(L1, NX), "L", "( (/) +o %s )" % NX)), n0, "( (/) +o %s )" % NX, NX)
    b2, B2 = rw(p, c, b1, B1, bdL1, BD(L1, NX), LIFT(BD(IX, NX), "A", "( K +o %s )" % NX))
    b3, B3 = rw(p, c, b2, B2, bdIX, BD(IX, NX), INSL(BD("X", NX), "G"))
    assert B3 == "%s = %s" % (BD(BKG, NX), BDG), B3
    n1 = c.st("syl12anc", [l1K, sL, z0, p.st("knpilift", [], "( ( %s e. KEx /\\ ( L e. _om /\\ (/) e. _om ) ) -> %s = %s )" % (L1, NPIn(BKG), NPIn(L1)))], "%s = %s" % (NPIn(BKG), NPIn(L1)))
    n2 = c.st("syl12anc", [ixK, sA, sK, p.st("knpilift", [], "( ( %s e. KEx /\\ ( A e. _om /\\ K e. _om ) ) -> %s = %s )" % (IX, NPIn(L1), NPIn(IX)))], "%s = %s" % (NPIn(L1), NPIn(IX)))
    n3 = c.st("syl2anc", [sX, sG, p.st("knpiinsl", [], "( ( X e. KEx /\\ G e. %s ) -> %s = %s )" % (KLO, NPIn(IX), NX))], "%s = %s" % (NPIn(IX), NX))
    nb = c.st("eqtrd", [c.st("eqtrd", [n1, n2], "%s = %s" % (NPIn(BKG), NPIn(IX))), n3], "%s = %s" % (NPIn(BKG), NX))
    nv = c.st("syl", [c.st("elexd", [sX], "X e. _V"), p.st("knyval", [], "( X e. _V -> ( KNy ` X ) = ( _om i^i %s ) )" % NX)], "( KNy ` X ) = ( _om i^i %s )" % NX)
    pss = c.st("syl2anc", [c.st("a1i", [p.st("ordom", [], "Ord _om")], "Ord _om"), nO, p.st("ordelss", [], "( ( Ord _om /\\ %s e. _om ) -> %s C_ _om )" % (NX, NX))], "%s C_ _om" % NX)
    pin = c.st("sylib", [pss, p.st("sseqin2", [], "( %s C_ _om <-> ( _om i^i %s ) = %s )" % (NX, NX, NX))], "( _om i^i %s ) = %s" % (NX, NX))
    ny = c.st("eqtrd", [nv, pin], "( KNy ` X ) = %s" % NX)
    c.st("3jca", [c.st("jca", [ny, nb], "( ( KNy ` X ) = %s /\\ %s = %s )" % (NX, NPIn(BKG), NX)), c.st("jca", [bkK, kpBK], "( %s e. KEx /\\ %s )" % (BKG, KPS(BKG, NX))), b3], KBKG_C)
    p.done()


# ------------------------------------------------------------------ kdagl
E1 = LIFT(LIFT(INSL("X", "G"), "A", "K"), "L", "(/)")
E2 = LIFT(LIFT(INSL("X", "G"), "B", "K"), "M", "(/)")
RBASE = lambda Y, L, A: "( v e. _om |-> ( ( w e. _om |-> ( %s ` ( %s +o w ) ) ) ` if ( v e. K , v , ( %s +o v ) ) ) )" % (Y, L, A)
SGg = "( j e. _om |-> ( ( KEv ` ( G ` j ) ) ` S ) )"
DAGb = lambda o, q, h: "( ( %s KTu %s ) = ( %s KTu %s ) -> %s = %s )" % (q, o, h, o, KIl(DM(E1, o), q, "S", "T"), KIl(DM(E2, o), h, "S", "T"))
DAGq = lambda o, q: "A. h e. %s %s" % (XTl(E2, o, "V", "S", "T"), DAGb(o, q, "h"))
DAGo = lambda o: "A. q e. %s %s" % (XTl(E1, o, "R", "S", "T"), DAGq(o, "q"))
KDAGL_H = ((("S e. %s" % D1, "T e. %s" % D3), ("X e. KEx", "N e. _om", KPS("X", "N")), "G e. %s" % KLO),
           (("A e. _om", "B e. _om", "K e. _om"), ("L e. _om", "M e. _om")),
           (("R e. %s" % D2, "V e. %s" % D2), "%s = %s" % (RBASE("R", "L", "A"), RBASE("V", "M", "B"))))
KDAGL_C = "A. o e. N %s" % DAGo("o")
RB = lambda q, o, L, A: "( m e. _om |-> ( ( l e. _om |-> ( %s ` if ( l e. %s , l , ( %s +o l ) ) ) ) ` if ( m e. ( K +o %s ) , m , ( %s +o m ) ) ) )" % (q, o, L, o, A)


def gen_kdagl():
    p = P("kdagl", "Two lifts of a level instance of a telescope above the same cut have equal binder types at valuations reached with equal tuples from bases with equal read-back valuations.")
    c = Ctx(p, KDAGL_H)
    g = c.get
    sS, sT, sX, sN, kpN, sG = g("S e. %s" % D1), g("T e. %s" % D3), g("X e. KEx"), g("N e. _om"), g(KPS("X", "N")), g("G e. %s" % KLO)
    sA, sB, sK, sL, sM, sR, sV, rbe = g("A e. _om"), g("B e. _om"), g("K e. _om"), g("L e. _om"), g("M e. _om"), g("R e. %s" % D2), g("V e. %s" % D2), g(KDAGL_H[2][1])
    IX = INSL("X", "G")
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    SGl = c.st("syl2anc", [sS, sG, p.st("kusucl", [], "( ( S e. %s /\\ G e. %s ) -> %s e. %s )" % (D1, KLO, SGg, D1))], "%s e. %s" % (SGg, D1))

    def lifts(cc, ch, n, nl, kpn, Av, Lv):
        """( cc.H -> ... ) facts: IX , LA , E e. KEx with KPS at n , DM ( IX , k ) for k e. n"""
        L = lambda lab, s: up(p, lab, s, ch)
        LA = LIFT(IX, Av, "K")
        EE = LIFT(LA, Lv, "(/)")
        KI1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (IX, KPS(IX, n), n, DM(IX, "k"), INSL(DM("X", "k"), "G"), BD(IX, n), INSL(BD("X", n), "G"))
        ki1 = cc.st("syl2anc", [cc.st("3jca", [L(sX, "X e. KEx"), nl, kpn], "( X e. KEx /\\ %s e. _om /\\ %s )" % (n, KPS("X", n))), L(sG, "G e. %s" % KLO),
                                p.st("kdminsl", [], "( ( ( X e. KEx /\\ %s e. _om /\\ %s ) /\\ G e. %s ) -> %s )" % (n, KPS("X", n), KLO, KI1))], KI1)
        ixK, kpIX = cc.st("simp1d", [ki1], "%s e. KEx" % IX), cc.st("simp2d", [ki1], KPS(IX, n))
        dmIX = cc.st("simpld", [cc.st("simp3d", [ki1], "( A. k e. %s %s = %s /\\ %s = %s )" % (n, DM(IX, "k"), INSL(DM("X", "k"), "G"), BD(IX, n), INSL(BD("X", n), "G")))],
                     "A. k e. %s %s = %s" % (n, DM(IX, "k"), INSL(DM("X", "k"), "G")))
        sAv, sLv = L(sA if Av == "A" else sB, "%s e. _om" % Av), L(sL if Lv == "L" else sM, "%s e. _om" % Lv)
        sK2, z2 = L(sK, "K e. _om"), L(z0, "(/) e. _om")
        KL1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LA, KPS(LA, n), n, DM(LA, "k"), LIFT(DM(IX, "k"), Av, "( K +o k )"), BD(LA, n), LIFT(BD(IX, n), Av, "( K +o %s )" % n))
        kl1 = cc.st("syl2anc", [cc.st("3jca", [ixK, nl, kpIX], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (IX, n, KPS(IX, n))), cc.st("jca", [sAv, sK2], "( %s e. _om /\\ K e. _om )" % Av),
                                p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. _om /\\ K e. _om ) ) -> %s )" % (IX, n, KPS(IX, n), Av, KL1))], KL1)
        laK, kpLA = cc.st("simp1d", [kl1], "%s e. KEx" % LA), cc.st("simp2d", [kl1], KPS(LA, n))
        KL2 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (EE, KPS(EE, n), n, DM(EE, "k"), LIFT(DM(LA, "k"), Lv, "( (/) +o k )"), BD(EE, n), LIFT(BD(LA, n), Lv, "( (/) +o %s )" % n))
        kl2 = cc.st("syl2anc", [cc.st("3jca", [laK, nl, kpLA], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (LA, n, KPS(LA, n))), cc.st("jca", [sLv, z2], "( %s e. _om /\\ (/) e. _om )" % Lv),
                                p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. _om /\\ (/) e. _om ) ) -> %s )" % (LA, n, KPS(LA, n), Lv, KL2))], KL2)
        eK, kpE = cc.st("simp1d", [kl2], "%s e. KEx" % EE), cc.st("simp2d", [kl2], KPS(EE, n))
        return dict(ixK=ixK, kpIX=kpIX, dmIX=dmIX, laK=laK, kpLA=kpLA, eK=eK, kpE=kpE, sAv=sAv, sLv=sLv, sK=sK2, z0=z2, LA=LA, EE=EE)

    def side(cc, ch, o, ol, kpo1, kpo, Av, Lv, q, ql, Y, Yl):
        """( cc.H -> KI(DM(E,o))(S,q,T) = KI(DM(X,o))(SG,RB(q),T) ) and ( cc.H -> RB(q) e. XT(X,o,SG,RBASE(Y),T) )"""
        L = lambda lab, s: up(p, lab, s, ch)
        so = "suc %s" % o
        sO = cc.st("syl", [ol, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (o, so))], "%s e. _om" % so)
        f1 = lifts(cc, ch, so, sO, kpo1, Av, Lv)
        f0 = lifts(cc, ch, o, ol, kpo, Av, Lv)
        LA, EE = f1["LA"], f1["EE"]
        sS2, sT2 = L(sS, "S e. %s" % D1), L(sT, "T e. %s" % D3)
        SYT = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, Y, D2, D3)
        syt = cc.st("3jca", [sS2, Yl, sT2], SYT)
        EKP = "( %s e. KEx /\\ %s e. _om /\\ %s )" % (EE, o, KPS(EE, o))
        SHR = "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (q, D2, q, o, Y)
        qsh = cc.st("syl", [cc.st("jca", [cc.st("jca", [syt, cc.st("3jca", [f0["eK"], ol, f0["kpE"]], EKP)], "( %s /\\ %s )" % (SYT, EKP)), ql], "( ( %s /\\ %s ) /\\ %s e. %s )" % (SYT, EKP, q, XTl(EE, o, Y, "S", "T"))),
                            p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ %s e. %s ) -> %s )" % (SYT, EKP, q, XTl(EE, o, Y, "S", "T"), SHR))], SHR)
        qD = cc.st("simpld", [qsh], "%s e. %s" % (q, D2))
        ZO = "( (/) +o %s )" % o
        M1 = "( v e. _om |-> ( %s ` if ( v e. %s , v , ( %s +o v ) ) ) )" % (q, ZO, Lv)
        STQ = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, q, D2, D3)
        A1 = "( %s e. KEx /\\ %s e. _om /\\ A. k e. suc %s ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o )" % (LA, o, o, LA)
        assert KPS(LA, so) == "A. k e. suc %s ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o" % (o, LA)
        d1 = cc.st("syl3anc", [cc.st("3jca", [sS2, qD, sT2], STQ), cc.st("3jca", [f1["laK"], ol, f1["kpLA"]], A1), cc.st("jca", [f1["sLv"], f1["z0"]], "( %s e. _om /\\ (/) e. _om )" % Lv),
                               p.st("kdmliftc", [], "( ( %s /\\ %s /\\ ( %s e. _om /\\ (/) e. _om ) ) -> %s = %s )" % (STQ, A1, Lv, KIl(DM(EE, o), q, "S", "T"), KIl(DM(LA, o), M1, "S", "T")))],
                    "%s = %s" % (KIl(DM(EE, o), q, "S", "T"), KIl(DM(LA, o), M1, "S", "T")))
        zo = cc.st("syl2anc", [f1["z0"], ol, p.st("nnacl", [], "( ( (/) e. _om /\\ %s e. _om ) -> %s e. _om )" % (o, ZO))], "%s e. _om" % ZO)
        m1D = cc.st("syl3anc", [qD, f1["sLv"], zo, p.st("kmapcl", [], "( ( %s e. %s /\\ %s e. _om /\\ %s e. _om ) -> %s e. %s )" % (q, D2, Lv, ZO, M1, D2))], "%s e. %s" % (M1, D2))
        # rename the read-back's bound variable before the second lift
        M1l = "( l e. _om |-> ( %s ` if ( l e. %s , l , ( %s +o l ) ) ) )" % (q, o, Lv)
        M1o = "( v e. _om |-> ( %s ` if ( v e. %s , v , ( %s +o v ) ) ) )" % (q, o, Lv)
        n0 = cc.st("syl", [ol, p.st("nna0r", [], "( %s e. _om -> %s = %s )" % (o, ZO, o))], "%s = %s" % (ZO, o))
        e1 = cc.st("syl", [n0, p.st("!cong", [], "( %s = %s -> %s = %s )" % (ZO, o, M1, M1o))], "%s = %s" % (M1, M1o))
        e2 = cc.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = l -> ( %s ` if ( v e. %s , v , ( %s +o v ) ) ) = ( %s ` if ( l e. %s , l , ( %s +o l ) ) ) )" % (q, o, Lv, q, o, Lv))], "%s = %s" % (M1o, M1l))], "%s = %s" % (M1o, M1l))
        e12 = cc.st("eqtrd", [e1, e2], "%s = %s" % (M1, M1l))
        d1b = cc.st("eqtrd", [d1, cc.st("syl", [e12, p.st("!cong", [], "( %s = %s -> %s = %s )" % (M1, M1l, KIl(DM(LA, o), M1, "S", "T"), KIl(DM(LA, o), M1l, "S", "T")))],
                                        "%s = %s" % (KIl(DM(LA, o), M1, "S", "T"), KIl(DM(LA, o), M1l, "S", "T")))], "%s = %s" % (KIl(DM(EE, o), q, "S", "T"), KIl(DM(LA, o), M1l, "S", "T")))
        m1lD = cc.st("eqeltrd", [cc.st("eqcomd", [e12], "%s = %s" % (M1l, M1)), m1D], "%s e. %s" % (M1l, D2))
        KO = "( K +o %s )" % o
        M2 = "( v e. _om |-> ( %s ` if ( v e. %s , v , ( %s +o v ) ) ) )" % (M1l, KO, Av)
        STM = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, M1l, D2, D3)
        A2 = "( %s e. KEx /\\ %s e. _om /\\ %s )" % (IX, o, KPS(IX, so))
        d2 = cc.st("syl3anc", [cc.st("3jca", [sS2, m1lD, sT2], STM), cc.st("3jca", [f1["ixK"], ol, f1["kpIX"]], A2), cc.st("jca", [f1["sAv"], f1["sK"]], "( %s e. _om /\\ K e. _om )" % Av),
                               p.st("kdmliftc", [], "( ( %s /\\ %s /\\ ( %s e. _om /\\ K e. _om ) ) -> %s = %s )" % (STM, A2, Av, KIl(DM(LA, o), M1l, "S", "T"), KIl(DM(IX, o), M2, "S", "T")))],
                    "%s = %s" % (KIl(DM(LA, o), M1l, "S", "T"), KIl(DM(IX, o), M2, "S", "T")))
        ko = cc.st("syl2anc", [f1["sK"], ol, p.st("nnacl", [], "( ( K e. _om /\\ %s e. _om ) -> %s e. _om )" % (o, KO))], "%s e. _om" % KO)
        m2D = cc.st("syl3anc", [m1lD, f1["sAv"], ko, p.st("kmapcl", [], "( ( %s e. %s /\\ %s e. _om /\\ %s e. _om ) -> %s e. %s )" % (M1l, D2, Av, KO, M2, D2))], "%s e. %s" % (M2, D2))
        osn = cc.st("syl", [ol, p.st("sucidg", [], "( %s e. _om -> %s e. %s )" % (o, o, so))], "%s e. %s" % (o, so))
        dmo = rsp_at(p, cc, "k", o, so, lambda k: "%s = %s" % (DM(IX, k), INSL(DM("X", k), "G")), f1["dmIX"], osn)
        dK = dm_kex(p, cc, "X", L(sX, "X e. KEx"), o, ol, kpo1)
        d3 = cc.st("fveq1d", [cc.st("fveq2d", [dmo], "( KI ` %s ) = ( KI ` %s )" % (DM(IX, o), INSL(DM("X", o), "G")))], "%s = %s" % (KIl(DM(IX, o), M2, "S", "T"), KIl(INSL(DM("X", o), "G"), M2, "S", "T")))
        STM2 = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, M2, D2, D3)
        d4 = cc.st("syl3anc", [dK, L(sG, "G e. %s" % KLO), cc.st("3jca", [sS2, m2D, sT2], STM2),
                               p.st("kiinsl", [], "( ( %s e. KEx /\\ G e. %s /\\ %s ) -> %s = %s )" % (DM("X", o), KLO, STM2, KIl(INSL(DM("X", o), "G"), M2, "S", "T"), KIl(DM("X", o), M2, SGg, "T")))],
                    "%s = %s" % (KIl(INSL(DM("X", o), "G"), M2, "S", "T"), KIl(DM("X", o), M2, SGg, "T")))
        RBq = RB(q, o, Lv, Av)
        e34 = cc.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = m -> ( %s ` if ( v e. %s , v , ( %s +o v ) ) ) = ( %s ` if ( m e. %s , m , ( %s +o m ) ) ) )" % (M1l, KO, Av, M1l, KO, Av))], "%s = %s" % (M2, RBq))], "%s = %s" % (M2, RBq))
        d5 = cc.st("syl", [e34, p.st("!cong", [], "( %s = %s -> %s = %s )" % (M2, RBq, KIl(DM("X", o), M2, SGg, "T"), KIl(DM("X", o), RBq, SGg, "T")))], "%s = %s" % (KIl(DM("X", o), M2, SGg, "T"), KIl(DM("X", o), RBq, SGg, "T")))
        val = cc.st("eqtrd", [cc.st("eqtrd", [cc.st("eqtrd", [cc.st("eqtrd", [d1b, d2], "%s = %s" % (KIl(DM(EE, o), q, "S", "T"), KIl(DM(IX, o), M2, "S", "T"))), d3],
                                                               "%s = %s" % (KIl(DM(EE, o), q, "S", "T"), KIl(INSL(DM("X", o), "G"), M2, "S", "T"))), d4],
                                              "%s = %s" % (KIl(DM(EE, o), q, "S", "T"), KIl(DM("X", o), M2, SGg, "T"))), d5], "%s = %s" % (KIl(DM(EE, o), q, "S", "T"), KIl(DM("X", o), RBq, SGg, "T")))
        H1 = "( ( %s /\\ ( ( X e. KEx /\\ %s e. _om /\\ %s ) /\\ G e. %s ) ) /\\ ( %s e. _om /\\ K e. _om /\\ %s e. _om ) /\\ %s e. %s )" % (SYT, o, KPS("X", o), KLO, Av, Lv, q, XTl(EE, o, Y, "S", "T"))
        RBY = RBASE(Y, Lv, Av)
        xb = cc.st("syl", [cc.st("3jca", [cc.st("jca", [syt, cc.st("jca", [cc.st("3jca", [L(sX, "X e. KEx"), ol, kpo], "( X e. KEx /\\ %s e. _om /\\ %s )" % (o, KPS("X", o))), L(sG, "G e. %s" % KLO)],
                                                                        "( ( X e. KEx /\\ %s e. _om /\\ %s ) /\\ G e. %s )" % (o, KPS("X", o), KLO))],
                                                         "( %s /\\ ( ( X e. KEx /\\ %s e. _om /\\ %s ) /\\ G e. %s ) )" % (SYT, o, KPS("X", o), KLO)),
                                          cc.st("3jca", [f1["sAv"], f1["sK"], f1["sLv"]], "( %s e. _om /\\ K e. _om /\\ %s e. _om )" % (Av, Lv)), ql], H1),
                           p.st("kxtbk", [], "( %s -> %s e. %s )" % (H1, RBq, XTl("X", o, RBY, SGg, "T")))], "%s e. %s" % (RBq, XTl("X", o, RBY, SGg, "T")))
        return val, xb, qD

    def entry(cc, ch, o, ol, q, Lv, Av, b, bl, bo):
        """( cc.H -> ( RB(q) ` b ) = ( q ` b ) ) for b e. o"""
        L = lambda lab, s: up(p, lab, s, ch)
        KO = "( K +o %s )" % o
        M1l = "( l e. _om |-> ( %s ` if ( l e. %s , l , ( %s +o l ) ) ) )" % (q, o, Lv)
        RBq = RB(q, o, Lv, Av)
        IFm = lambda m: "if ( %s e. %s , %s , ( %s +o %s ) )" % (m, KO, m, Av, m)
        f1 = fvmpt_at(p, cc, "m", RBq, lambda m: "( %s ` %s )" % (M1l, IFm(m)), b, bo, p.st("fvex", [], "( %s ` %s ) e. _V" % (M1l, IFm(b))))
        oss = cc.st("syl2anc", [ol, L(sK, "K e. _om"), p.st("nnaword2", [], "( ( %s e. _om /\\ K e. _om ) -> %s C_ %s )" % (o, o, KO))], "%s C_ %s" % (o, KO))
        bk = cc.st("sseldd", [oss, bl], "%s e. %s" % (b, KO))
        i1 = cc.st("iftrued", [bk], "%s = %s" % (IFm(b), b))
        f2 = cc.st("fveq2d", [i1], "( %s ` %s ) = ( %s ` %s )" % (M1l, IFm(b), M1l, b))
        IFl = lambda l: "if ( %s e. %s , %s , ( %s +o %s ) )" % (l, o, l, Lv, l)
        f3 = fvmpt_at(p, cc, "l", M1l, lambda l: "( %s ` %s )" % (q, IFl(l)), b, bo, p.st("fvex", [], "( %s ` %s ) e. _V" % (q, IFl(b))))
        f4 = cc.st("fveq2d", [cc.st("iftrued", [bl], "%s = %s" % (IFl(b), b))], "( %s ` %s ) = ( %s ` %s )" % (q, IFl(b), q, b))
        return cc.st("eqtrd", [cc.st("eqtrd", [cc.st("eqtrd", [f1, f2], "( %s ` %s ) = ( %s ` %s )" % (RBq, b, M1l, b)), f3], "( %s ` %s ) = ( %s ` %s )" % (RBq, b, q, IFl(b))), f4],
                       "( %s ` %s ) = ( %s ` %s )" % (RBq, b, q, b))

    def po(c1):
        ch1 = [c.H, c1.H]
        L1 = lambda lab, s: up(p, lab, s, ch1)
        oN = c1.get("o e. N")
        ol = elnn_l(p, c1, "o", oN, "N", L1(sN, "N e. _om"))
        kpo1 = kps_le_n(p, c1, "X", "suc o", "N", None, None, sucss(p, c1, "o", oN, "N", L1(sN, "N e. _om")), L1(kpN, KPS("X", "N")))
        kpo = kps_le_n(p, c1, "X", "o", "suc o", None, None, c1.st("a1i", [p.st("sssucid", [], "o C_ suc o")], "o C_ suc o"), kpo1)

        def pq(c2):
            def ph(c3):
                c4 = Ctx(p, (c3.t, "( q KTu o ) = ( h KTu o )"))
                ch4 = [c.H, c1.H, c2.H, c3.H, c4.H]
                L4 = lambda lab, s: up(p, lab, s, ch4)
                qX = up(p, c2.get("q e. %s" % XTl(E1, "o", "R", "S", "T")), "q e. %s" % XTl(E1, "o", "R", "S", "T"), [c2.H, c3.H, c4.H])
                hX = up(p, c3.get("h e. %s" % XTl(E2, "o", "V", "S", "T")), "h e. %s" % XTl(E2, "o", "V", "S", "T"), [c3.H, c4.H])
                ol4, kpo14, kpo4 = [up(p, x, s, [c1.H, c2.H, c3.H, c4.H]) for x, s in ((ol, "o e. _om"), (kpo1, KPS("X", "suc o")), (kpo, KPS("X", "o")))]
                v1, x1, qD = side(c4, ch4, "o", ol4, kpo14, kpo4, "A", "L", "q", qX, "R", L4(sR, "R e. %s" % D2))
                v2, x2, hD = side(c4, ch4, "o", ol4, kpo14, kpo4, "B", "M", "h", hX, "V", L4(sV, "V e. %s" % D2))
                RB1, RB2 = RB("q", "o", "L", "A"), RB("h", "o", "M", "B")
                RBR, RBV = RBASE("R", "L", "A"), RBASE("V", "M", "B")
                x2r, _ = rw(p, c4, x2, "%s e. %s" % (RB2, XTl("X", "o", RBV, SGg, "T")), c4.st("eqcomd", [L4(rbe, "%s = %s" % (RBR, RBV))], "%s = %s" % (RBV, RBR)), RBV, RBR)
                ti = c4.st("sylc", [c4.st("jca", [c4.st("jca", [c4.st("elexd", [qD], "q e. _V"), c4.st("elexd", [hD], "h e. _V")], "( q e. _V /\\ h e. _V )"), ol4], "( ( q e. _V /\\ h e. _V ) /\\ o e. _om )"),
                                       c4.get("( q KTu o ) = ( h KTu o )"),
                                       p.st("ktuinj", [], "( ( ( q e. _V /\\ h e. _V ) /\\ o e. _om ) -> ( ( q KTu o ) = ( h KTu o ) -> A. k e. o ( q ` k ) = ( h ` k ) ) )")],
                               "A. k e. o ( q ` k ) = ( h ` k )")

                def pa(c5):
                    ch5 = ch4 + [c5.H]
                    bl = c5.get("b e. o")
                    L5 = lambda lab, s: up(p, lab, s, [c4.H, c5.H])
                    bo = elnn_l(p, c5, "b", bl, "o", L5(ol4, "o e. _om"))
                    r1 = entry(c5, ch5, "o", L5(ol4, "o e. _om"), "q", "L", "A", "b", bl, bo)
                    r2 = entry(c5, ch5, "o", L5(ol4, "o e. _om"), "h", "M", "B", "b", bl, bo)
                    qh = rsp_at(p, c5, "k", "b", "o", lambda k: "( q ` %s ) = ( h ` %s )" % (k, k), L5(ti, "A. k e. o ( q ` k ) = ( h ` k )"), bl)
                    return c5.st("eqtr4d", [c5.st("eqtrd", [r1, qh], "( %s ` b ) = ( h ` b )" % RB1), r2], "( %s ` b ) = ( %s ` b )" % (RB1, RB2))
                ae = ral_intro(p, c4, "a", "b", "o", lambda a: "( %s ` %s ) = ( %s ` %s )" % (RB1, a, RB2, a), pa)
                shD = c4.st("syl2anc", [L4(sR, "R e. %s" % D2), L4(sL, "L e. _om"), p.st("kshncl", [], "( ( R e. %s /\\ L e. _om ) -> ( w e. _om |-> ( R ` ( L +o w ) ) ) e. %s )" % (D2, D2))],
                                "( w e. _om |-> ( R ` ( L +o w ) ) ) e. %s" % D2)
                rbD = c4.st("syl3anc", [shD, L4(sA, "A e. _om"), L4(sK, "K e. _om"),
                                        p.st("kmapcl", [], "( ( ( w e. _om |-> ( R ` ( L +o w ) ) ) e. %s /\\ A e. _om /\\ K e. _om ) -> %s e. %s )" % (D2, RBR, D2))], "%s e. %s" % (RBR, D2))
                XH = "( ( ( %s e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( X e. KEx /\\ X e. KEx /\\ o e. _om ) /\\ ( %s /\\ %s ) ) /\\ ( %s e. %s /\\ %s e. %s /\\ A. a e. o ( %s ` a ) = ( %s ` a ) ) )" % (
                    SGg, D1, RBR, D2, D3, KPS("X", "o"), KPS("X", "o"), RB1, XTl("X", "o", RBR, SGg, "T"), RB2, XTl("X", "o", RBR, SGg, "T"), RB1, RB2)
                sX4 = L4(sX, "X e. KEx")
                xh = c4.st("jca", [c4.st("3jca", [c4.st("3jca", [L4(SGl, "%s e. %s" % (SGg, D1)), rbD, L4(sT, "T e. %s" % D3)], "( %s e. %s /\\ %s e. %s /\\ T e. %s )" % (SGg, D1, RBR, D2, D3)),
                                                  c4.st("3jca", [sX4, sX4, ol4], "( X e. KEx /\\ X e. KEx /\\ o e. _om )"), c4.st("jca", [kpo4, kpo4], "( %s /\\ %s )" % (KPS("X", "o"), KPS("X", "o")))],
                                                 "( ( %s e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( X e. KEx /\\ X e. KEx /\\ o e. _om ) /\\ ( %s /\\ %s ) )" % (SGg, D1, RBR, D2, D3, KPS("X", "o"), KPS("X", "o"))),
                                   c4.st("3jca", [x1, x2r, ae], "( %s e. %s /\\ %s e. %s /\\ A. a e. o ( %s ` a ) = ( %s ` a ) )" % (RB1, XTl("X", "o", RBR, SGg, "T"), RB2, XTl("X", "o", RBR, SGg, "T"), RB1, RB2))], XH)
                xe = c4.st("syl", [xh, p.st("kxteq", [], "( %s -> %s = %s )" % (XH, RB1, RB2))], "%s = %s" % (RB1, RB2))
                v12 = c4.st("syl", [xe, p.st("!cong", [], "( %s = %s -> %s = %s )" % (RB1, RB2, KIl(DM("X", "o"), RB1, SGg, "T"), KIl(DM("X", "o"), RB2, SGg, "T")))],
                            "%s = %s" % (KIl(DM("X", "o"), RB1, SGg, "T"), KIl(DM("X", "o"), RB2, SGg, "T")))
                fin = c4.st("eqtr4d", [c4.st("eqtrd", [v1, v12], "%s = %s" % (KIl(DM(E1, "o"), "q", "S", "T"), KIl(DM("X", "o"), RB2, SGg, "T"))), v2],
                            "%s = %s" % (KIl(DM(E1, "o"), "q", "S", "T"), KIl(DM(E2, "o"), "h", "S", "T")))
                return p.st("ex", [fin], "( %s -> %s )" % (c3.H, DAGb("o", "q", "h")))
            return ral_intro(p, c2, "h", "h", XTl(E2, "o", "V", "S", "T"), lambda h: DAGb("o", "q", h), ph)
        return ral_intro(p, c1, "q", "q", XTl(E1, "o", "R", "S", "T"), lambda q: DAGq("o", q), pq)
    ral_intro(p, c, "o", "o", "N", DAGo, po)
    p.done()


if __name__ == "__main__":
    gen_knmdl()
    gen_kdmlk()
    gen_kbkg()
    gen_kdagl()
    open("k30j.msrc", "w").write("\n".join(kh.L) + "\n")
