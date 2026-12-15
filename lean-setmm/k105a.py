#!/usr/bin/env python3
"""v3 (k105, first part): the recursor type of former ` E ` of a mutual
block with parameters and without indices ( kmrtzp , k72a's ` kmrtz `
without ` P = 0 ` ).  Its first ` P ` binder types are the parameters'
(former ` (/) ` 's type at the levels); after them ( ` RT1 ` , the recursor
type's body after ` P ` binders) the motive types
` <. 5o , <. ( ( KBa ` <. I_t , P >. ) ` t ) , Sort >. >. ` (the former's
constant applied to the parameters' bound variables), the minor premises
` ( MNRF ` j ) ` , the constant of ` E ` applied to the parameters (the
major premise), and the body applies the motive of ` E ` to the major
premise, as in v1.  Writes k105a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from k13b import KPS, up, rw, eq_sub
from k13c import rsp_at, ral_intro
from k16a import BD, DM
from k40b import FORM
from k41h import Pp, NF, Mm, Ae, Qe, Ie, MOFF, USp
from k41e import KMIDX_H, kmidx_out, IDXp, PMB, Qq
from k41f import KMRTGSH_H, KMRTGSH_C, NRm, NQ, MQ, R1, R2, R3, R4, A1z
from k41g import MTF, MNRF, MTk, RTG2
from k43b import TB
from k43e import INM
from k69a import VNI
from k72a import RT, NFM, NS, ICz, SVL, BODz, HDz, KB, KLO
del kh.L[:]

RT1 = BD(RT, Pp)
PNS = "( %s +o %s )" % (Pp, NS)
MOTp = lambda t: "<. 5o , <. %s , %s >. >." % (KB(ICz(t), Pp, t), SVL)
MAJp = KB(ICz("E"), Pp, NFM)
Y0 = "A. k e. %s %s = %s" % (Pp, DM(RT, "k"), DM(A1z, "k"))
Y1 = "( %s e. KEx /\\ %s )" % (RT, KPS(RT, PNS))
Z1p = "( %s e. KEx /\\ %s )" % (RT1, KPS(RT1, NS))
Z2p = "A. t e. %s %s = %s" % (NF, DM(RT1, "t"), MOTp("t"))
Z3p = "A. j e. %s %s = ( %s ` j )" % (Mm, DM(RT1, "( %s +o j )" % NF), MNRF)
Z4p = "%s = %s" % (DM(RT1, NFM), MAJp)
Z5p = "%s = %s" % (BD(RT1, NS), BODz)
Z6p = "%s = %s" % (NRm, PNS)
KMRTZP_H = (TB(KMRTGSH_H), (FORM, INM, "E e. %s" % NF), VNI)
KMRTZP_C = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) /\\ ( %s /\\ %s /\\ %s ) )" % (Y0, Y1, Z1p, Z2p, Z3p, Z4p, Z5p, Z6p)


def kba0v(p, c, h, s_, s_om):
    """( c.H -> KB ( h , (/) , s_ ) = h ) for a function value h"""
    return c.st("syl", [s_om, p.st("kba0", [p.st("fvex", [], "%s e. _V" % h)], "( %s e. _om -> %s = %s )" % (s_, KB(h, "(/)", s_), h))], "%s = %s" % (KB(h, "(/)", s_), h))


def gen_kmrtzp():
    p = P("kmrtzp", "With parameters and no indices, the recursor type of former ` E ` of a mutual block has the parameters' types as its first binder types, then the motive types over the formers' constants applied to the parameters, the minor premises and the constant of ` E ` applied to the parameters, and applies the motive of ` E ` to the major premise.")
    c = Ctx(p, KMRTZP_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    assert not set(["t", "j"]) & set(c.H.split())
    sD, sE, eN = g("D e. _V"), g("E e. _om"), g("E e. %s" % NF)
    sM, sN, sO, sP = g(om(Mm)), g(om(NF)), g(om(MOFF("E"))), g(om(Pp))
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    one = c.st("a1i", [p.st("eqeltri", [p.st("df-1o", [], "1o = suc (/)"), p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("peano2", [], "( (/) e. _om -> suc (/) e. _om )")], "suc (/) e. _om")], "1o e. _om")], "1o e. _om")
    nacl = lambda la, a, lb, b: c.st("syl2anc", [la, lb, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) e. _om )" % (a, b, a, b))], "( %s +o %s ) e. _om" % (a, b))
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    kr = kasm.apply(p, c, "kmrtgsh", TB(KMRTGSH_H), TB(KMRTGSH_C), {})
    r1, r2, r3, r4 = TB(R1), TB(R2), TB(R3), TB(R4)
    l1 = c.st("simp1d", [kr], r1)
    l2 = c.st("simp2d", [kr], r2)
    l34 = c.st("simp3d", [kr], "( %s /\\ %s )" % (r3, r4))
    l3, l4 = c.st("simpld", [l34], r3), c.st("simprd", [l34], r4)
    MOTH = r3[2:].split(" e. KEx /\\ ")[0]
    CHG = r4[2:].split(" e. KEx /\\ ")[0]
    assert r3 == "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = ( %s ` k ) /\\ %s = %s ) )" % (MOTH, KPS(MOTH, NQ), NF, DM(MOTH, "k"), MTF, BD(MOTH, NF), CHG)
    assert r4 == "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = ( %s ` k ) /\\ %s = %s ) )" % (CHG, KPS(CHG, MQ), Mm, DM(CHG, "k"), MNRF, BD(CHG, Mm), IDXp)
    Y0g = "A. k e. %s %s = %s" % (Pp, DM(RTG2, "k"), DM(A1z, "k"))
    assert r2 == "( %s /\\ %s = %s )" % (Y0g, BD(RTG2, Pp), MOTH)
    mK, kpM = c.st("simp1d", [l3], "%s e. KEx" % MOTH), c.st("simp2d", [l3], KPS(MOTH, NQ))
    m3 = c.st("simp3d", [l3], "( A. k e. %s %s = ( %s ` k ) /\\ %s = %s )" % (NF, DM(MOTH, "k"), MTF, BD(MOTH, NF), CHG))
    dmM, bdM = c.st("simpld", [m3], "A. k e. %s %s = ( %s ` k )" % (NF, DM(MOTH, "k"), MTF)), c.st("simprd", [m3], "%s = %s" % (BD(MOTH, NF), CHG))
    c3 = c.st("simp3d", [l4], "( A. k e. %s %s = ( %s ` k ) /\\ %s = %s )" % (Mm, DM(CHG, "k"), MNRF, BD(CHG, Mm), IDXp))
    dmC, bdC = c.st("simpld", [c3], "A. k e. %s %s = ( %s ` k )" % (Mm, DM(CHG, "k"), MNRF)), c.st("simprd", [c3], "%s = %s" % (BD(CHG, Mm), IDXp))
    # the recursor type and its body after the parameters
    rtg = c.st("syl2anc", [sD, sE, p.st("kmrtrg", [], "( ( D e. _V /\\ E e. _om ) -> %s = %s )" % (RT, RTG2))], "%s = %s" % (RT, RTG2))
    gtr = c.st("eqcomd", [rtg], "%s = %s" % (RTG2, RT))
    rK = c.st("simpld", [l1], "%s e. KEx" % RTG2)
    bp = c.st("simprd", [l2], "%s = %s" % (BD(RTG2, Pp), MOTH))
    rt1m = c.st("eqtrd", [c.st("fveq1d", [c.st("fveq2d", [rtg], "( KBd ` %s ) = ( KBd ` %s )" % (RT, RTG2))], "%s = %s" % (RT1, BD(RTG2, Pp))), bp], "%s = %s" % (RT1, MOTH))
    y0, _ = rw(p, c, c.st("simpld", [l2], Y0g), Y0g, gtr, RTG2, RT)
    # the counts
    qe = rsp_at(p, c, "e", "E", NF, lambda e: "%s = (/)" % Qe(e), g(VNI), eN)
    MQ0 = "( %s +o suc (/) )" % Mm
    mq0, _ = eq_sub(p, c, qe, Qq, "(/)", MQ)
    mqs = c.st("syl2anc", [sM, z0, p.st("nnasuc", [], "( ( %s e. _om /\\ (/) e. _om ) -> %s = suc ( %s +o (/) ) )" % (Mm, MQ0, Mm))], "%s = suc ( %s +o (/) )" % (MQ0, Mm))
    ms0 = c.st("suceqd", [c.st("syl", [sM, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (Mm, Mm, Mm))], "( %s +o (/) ) = %s" % (Mm, Mm))], "suc ( %s +o (/) ) = suc %s" % (Mm, Mm))
    mqe = c.st("3eqtrd", [mq0, mqs, ms0], "%s = suc %s" % (MQ, Mm))
    nq1 = c.st("oveq2d", [mqe], "%s = ( %s +o suc %s )" % (NQ, NF, Mm))
    nq2 = c.st("syl2anc", [sN, sM, p.st("nnasuc", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o suc %s ) = %s )" % (NF, Mm, NF, Mm, NS))], "( %s +o suc %s ) = %s" % (NF, Mm, NS))
    nqe = c.st("eqtrd", [nq1, nq2], "%s = %s" % (NQ, NS))
    nfm = nacl(sN, NF, sM, Mm)
    z6 = c.st("oveq2d", [nqe], Z6p)
    # Y1, Z1p
    rtK = c.st("eqeltrd", [rtg, rK], "%s e. KEx" % RT)
    kpR = c.st("simprd", [l1], KPS(RTG2, NRm))
    kpR1, _ = rw(p, c, kpR, KPS(RTG2, NRm), z6, NRm, PNS)
    kpR2, _ = rw(p, c, kpR1, KPS(RTG2, PNS), gtr, RTG2, RT)
    y1 = c.st("jca", [rtK, kpR2], Y1)
    kpMs, _ = rw(p, c, kpM, KPS(MOTH, NQ), nqe, NQ, NS)
    t1m = c.st("eqcomd", [rt1m], "%s = %s" % (MOTH, RT1))
    r1K = c.st("eqeltrd", [rt1m, mK], "%s e. KEx" % RT1)
    kp1, _ = rw(p, c, kpMs, KPS(MOTH, NS), t1m, MOTH, RT1)
    z1 = c.st("jca", [r1K, kp1], Z1p)
    # Z2p: the motive types
    vz = p.st("ax-mp", [p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("pwidg", [], "( _om e. _V -> _om e. ~P _om )")], "_om e. ~P _om"),
                        p.st("kulvz", [], "( _om e. ~P _om -> <. (/) , (/) >. e. ( KLv ` _om ) )")], "<. (/) , (/) >. e. ( KLv ` _om )")
    v4 = p.st("mp2an", [p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("pwidg", [], "( _om e. _V -> _om e. ~P _om )")], "_om e. ~P _om"), p.st("peano1", [], "(/) e. _om"),
                        p.st("kulvp", [], "( ( _om e. ~P _om /\\ (/) e. _om ) -> <. 4o , (/) >. e. ( KLv ` _om ) )")], "<. 4o , (/) >. e. ( KLv ` _om )")
    VLs = SVL[len("<. 1o , "):-3]
    svK = p.st("ax-mp", [p.st("ifcli", [vz, v4], "%s e. ( KLv ` _om )" % VLs), p.st("kexso", [], "( %s e. ( KLv ` _om ) -> %s e. KEx )" % (VLs, SVL))], "%s e. KEx" % SVL)

    def pmot(ct):
        ch = [c.H, ct.H]
        L = lambda lab, st: up(p, lab, st, ch)
        tN = ct.get("t e. %s" % NF)
        tO = ct.st("syl2anc", [tN, L(sN, om(NF)), p.st("elnn", [], "( ( t e. %s /\\ %s e. _om ) -> t e. _om )" % (NF, NF))], "t e. _om")
        pO = L(sP, om(Pp))
        d1 = ct.st("fveq2d", [ct.st("fveq2d", [ct.st("fveq1d", [ct.st("fveq2d", [L(rt1m, "%s = %s" % (RT1, MOTH))], "( KBd ` %s ) = ( KBd ` %s )" % (RT1, MOTH))], "%s = %s" % (BD(RT1, "t"), BD(MOTH, "t")))],
                                                "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(RT1, "t"), BD(MOTH, "t")))], "%s = %s" % (DM(RT1, "t"), DM(MOTH, "t")))
        d2 = rsp_at(p, ct, "k", "t", NF, lambda k: "%s = ( %s ` %s )" % (DM(MOTH, k), MTF, k), L(dmM, "A. k e. %s %s = ( %s ` k )" % (NF, DM(MOTH, "k"), MTF)), tN)
        d3 = ct.st("syl", [tO, p.st("fvmpt", [p.st("!cong", [], "( c' = t -> %s = %s )" % (MTk("c'"), MTk("t"))), p.st("eqid", [], "%s = %s" % (MTF, MTF)), p.st("fvex", [], "%s e. _V" % MTk("t"))],
                                    "( t e. _om -> ( %s ` t ) = %s )" % (MTF, MTk("t")))], "( %s ` t ) = %s" % (MTF, MTk("t")))
        qt = rsp_at(p, ct, "e", "t", NF, lambda e: "%s = (/)" % Qe(e), L(g(VNI), VNI), tN)
        d5, M2 = eq_sub(p, ct, qt, Qe("t"), "(/)", MTk("t"))
        IC = ICz("t")
        QT = "( (/) +o t )"
        KK = KB(KB(IC, Pp, QT), "(/)", "(/)")
        assert KK in M2, M2
        b1 = kba0v(p, ct, KB(IC, Pp, QT), "(/)", L(z0, "(/) e. _om"))
        d6, M3 = eq_sub(p, ct, b1, KK, KB(IC, Pp, QT), M2)
        assert M3.count(QT) == 1, M3
        b2 = ct.st("syl", [tO, p.st("nna0r", [], "( t e. _om -> %s = t )" % QT)], "%s = t" % QT)
        d6b, M4 = eq_sub(p, ct, b2, QT, "t", M3)
        IA = "( ( KInsL ` %s ) ` %s )" % (Ae("t"), USp)
        LM0 = "( ( KLift ` %s ) ` <. t , (/) >. )" % BD(IA, Pp)
        assert M4 == "( ( KRc ` %s ) ` <. (/) , %s >. )" % (LM0, MOTp("t")), M4
        fb = rsp_at(p, ct, "e", "t", NF, lambda e: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Ae(e), Qe(e), KPS(Ae(e), "( %s +o %s )" % (Pp, Qe(e)))), L(g(FORM), FORM), tN)
        aK = ct.st("simp1d", [fb], "%s e. KEx" % Ae("t"))
        kpa = ct.st("simp3d", [fb], KPS(Ae("t"), "( %s +o %s )" % (Pp, Qe("t"))))
        kpa1, _ = rw(p, ct, kpa, KPS(Ae("t"), "( %s +o %s )" % (Pp, Qe("t"))), qt, Qe("t"), "(/)")
        p0 = ct.st("syl", [pO, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (Pp, Pp, Pp))], "( %s +o (/) ) = %s" % (Pp, Pp))
        kpa2, _ = rw(p, ct, kpa1, KPS(Ae("t"), "( %s +o (/) )" % Pp), p0, "( %s +o (/) )" % Pp, Pp)
        A3 = "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Ae("t"), Pp, KPS(Ae("t"), Pp))
        a3 = ct.st("3jca", [aK, pO, kpa2], A3)
        BA = BD(Ae("t"), Pp)
        baK = ct.st("syl", [a3, p.st("kbdex", [], "( %s -> %s e. KEx )" % (A3, BA))], "%s e. KEx" % BA)
        IBA = "( ( KInsL ` %s ) ` %s )" % (BA, USp)
        bie = ct.st("syl2anc", [a3, L(us, "%s e. %s" % (USp, KLO)), p.st("kbdinsl", [], "( ( %s /\\ %s e. %s ) -> %s = %s )" % (A3, USp, KLO, BD(IA, Pp), IBA))], "%s = %s" % (BD(IA, Pp), IBA))
        ibK = ct.st("syl2anc", [baK, L(us, "%s e. %s" % (USp, KLO)), p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (BA, USp, KLO, IBA))], "%s e. KEx" % IBA)
        b0K = ct.st("eqeltrd", [bie, ibK], "%s e. KEx" % BD(IA, Pp))
        lK = ct.st("syl3anc", [b0K, tO, L(z0, "(/) e. _om"), p.st("kliftex", [], "( ( %s e. KEx /\\ t e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (BD(IA, Pp), LM0))], "%s e. KEx" % LM0)
        inm = rsp_at(p, ct, "e", "t", NF, lambda e: "%s e. _om" % Ie(e), L(g(INM), INM), tN)
        icK = ct.st("syl2anc", [inm, L(us, "%s e. %s" % (USp, KLO)), p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Ie("t"), USp, KLO, IC))], "%s e. KEx" % IC)
        KBt = KB(IC, Pp, "t")
        kbK = ct.st("syl3anc", [icK, pO, tO, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ t e. _om ) -> %s e. KEx )" % (IC, Pp, KBt))], "%s e. KEx" % KBt)
        BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (KBt, SVL, KBt, SVL, MOTp("t"))
        mtK = ct.st("simp3d", [ct.st("syl2anc", [kbK, ct.st("a1i", [svK], "%s e. KEx" % SVL), p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (KBt, SVL, BIN))], BIN)], "%s e. KEx" % MOTp("t"))
        mL = ct.st("sseldd", [ct.st("a1i", [p.st("kexss", [], "KEx C_ LW")], "KEx C_ LW"), mtK], "%s e. LW" % MOTp("t"))
        d7 = ct.st("syl2anc", [mL, lK, p.st("krc0", [], "( ( %s e. LW /\\ %s e. KEx ) -> %s = %s )" % (MOTp("t"), LM0, M4, MOTp("t")))], "%s = %s" % (M4, MOTp("t")))
        e1 = ct.st("3eqtrd", [d1, d2, d3], "%s = %s" % (DM(RT1, "t"), MTk("t")))
        e2 = ct.st("3eqtrd", [d5, d6, d6b], "%s = %s" % (MTk("t"), M4))
        return ct.st("3eqtrd", [e1, e2, d7], "%s = %s" % (DM(RT1, "t"), MOTp("t")))
    z2 = ral_intro(p, c, "t", "t", NF, lambda t: "%s = %s" % (DM(RT1, t), MOTp(t)), pmot)
    # the minor premises and beyond: BD ( RT1 , NF +o k ) = BD ( CHG , k )
    mqO = c.st("eqeltrd", [mqe, c.st("syl", [sM, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Mm, Mm))], "suc %s e. _om" % Mm)], "%s e. _om" % MQ)
    ssn = c.st("syl2anc", [sN, mqO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (NF, MQ, NF, NQ))], "%s C_ %s" % (NF, NQ))
    kpN = c.st("mpd", [kpM, c.st("syl", [ssn, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (NF, NQ, KPS(MOTH, NQ), KPS(MOTH, NF)))], "( %s -> %s )" % (KPS(MOTH, NQ), KPS(MOTH, NF)))], KPS(MOTH, NF))

    def bdcmp(cc, ch, kl, k):
        """( cc.H -> BD ( RT1 , NF +o k ) = BD ( CHG , k ) ) from kl : ( cc.H -> k e. _om )"""
        L = lambda lab, st: up(p, lab, st, ch)
        NK = "( %s +o %s )" % (NF, k)
        e1 = cc.st("syl2anc", [cc.st("jca", [L(mK, "%s e. KEx" % MOTH), L(kpN, KPS(MOTH, NF))], "( %s e. KEx /\\ %s )" % (MOTH, KPS(MOTH, NF))), cc.st("jca", [L(sN, om(NF)), kl], "( %s e. _om /\\ %s e. _om )" % (NF, k)),
                               p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s = %s )" % (MOTH, KPS(MOTH, NF), NF, k, BD(BD(MOTH, NF), k), BD(MOTH, NK)))],
                       "%s = %s" % (BD(BD(MOTH, NF), k), BD(MOTH, NK)))
        e2 = cc.st("fveq1d", [cc.st("fveq2d", [L(bdM, "%s = %s" % (BD(MOTH, NF), CHG))], "( KBd ` %s ) = ( KBd ` %s )" % (BD(MOTH, NF), CHG))], "%s = %s" % (BD(BD(MOTH, NF), k), BD(CHG, k)))
        e3 = cc.st("fveq1d", [cc.st("fveq2d", [L(rt1m, "%s = %s" % (RT1, MOTH))], "( KBd ` %s ) = ( KBd ` %s )" % (RT1, MOTH))], "%s = %s" % (BD(RT1, NK), BD(MOTH, NK)))
        return cc.st("3eqtr2d", [e3, e1, e2], "%s = %s" % (BD(RT1, NK), BD(CHG, k)))

    def dm_of(cc, lab, X, Y):
        """( cc.H -> X = Y ) for KBd terms gives the equality of their first binder types"""
        return cc.st("fveq2d", [cc.st("fveq2d", [lab], "( 2nd ` %s ) = ( 2nd ` %s )" % (X, Y))], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` ( 2nd ` %s ) )" % (X, Y))

    def pmin(cj):
        ch = [c.H, cj.H]
        jM = cj.get("j e. %s" % Mm)
        jO = cj.st("syl2anc", [jM, up(p, sM, om(Mm), ch), p.st("elnn", [], "( ( j e. %s /\\ %s e. _om ) -> j e. _om )" % (Mm, Mm))], "j e. _om")
        e = dm_of(cj, bdcmp(cj, ch, jO, "j"), BD(RT1, "( %s +o j )" % NF), BD(CHG, "j"))
        f = rsp_at(p, cj, "k", "j", Mm, lambda k: "%s = ( %s ` %s )" % (DM(CHG, k), MNRF, k), up(p, dmC, "A. k e. %s %s = ( %s ` k )" % (Mm, DM(CHG, "k"), MNRF), ch), jM)
        return cj.st("eqtrd", [e, f], "%s = ( %s ` j )" % (DM(RT1, "( %s +o j )" % NF), MNRF))
    z3 = ral_intro(p, c, "j", "j", Mm, lambda j: "%s = ( %s ` j )" % (DM(RT1, "( %s +o %s )" % (NF, j)), MNRF), pmin)
    # the major premise: BD ( RT1 , NF +o m ) = PMB with no indices
    bm = c.st("eqtrd", [bdcmp(c, [c.H], sM, Mm), bdC], "%s = %s" % (BD(RT1, NFM), IDXp))
    O1, O2, O3, O4, O5 = kmidx_out()
    KO = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5)
    ki = c.st("syl", [g(tstr(KMIDX_H)), p.st("kmidx", [], "( %s -> %s )" % (tstr(KMIDX_H), KO))], KO)
    o4 = c.st("simpld", [c.st("simprd", [ki], "( %s /\\ %s )" % (O4, O5))], O4)
    idK = c.st("simp1d", [o4], "%s e. KEx" % IDXp)
    bI = c.st("simprd", [c.st("simp3d", [o4], O4[O4.index("( A. k e. "):-2])], "%s = %s" % (BD(IDXp, Qq), PMB))
    fq = c.st("fveq2d", [qe], "%s = %s" % (BD(IDXp, Qq), BD(IDXp, "(/)")))
    k0 = c.st("syl", [idK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (IDXp, BD(IDXp, "(/)"), IDXp))], "%s = %s" % (BD(IDXp, "(/)"), IDXp))
    ip = c.st("eqtr3d", [k0, c.st("eqtr3d", [fq, bI], "%s = %s" % (BD(IDXp, "(/)"), PMB))], "%s = %s" % (IDXp, PMB))
    p2, PB = eq_sub(p, c, qe, Qq, "(/)", PMB)
    IC = ICz("E")
    QNM0 = "( ( (/) +o %s ) +o %s )" % (NF, Mm)
    HDM0 = "( ( suc (/) +o %s ) +o %s )" % (Mm, MOFF("E"))
    BOD0 = "<. 3o , <. %s , <. (/) , (/) >. >. >." % KB("<. (/) , %s >." % HDM0, "(/)", "1o")
    assert PB == "<. 5o , <. %s , %s >. >." % (KB(KB(IC, Pp, QNM0), "(/)", "(/)"), BOD0), PB
    b2 = kba0v(p, c, KB(IC, Pp, QNM0), "(/)", z0)
    p3, PC = eq_sub(p, c, b2, KB(KB(IC, Pp, QNM0), "(/)", "(/)"), KB(IC, Pp, QNM0), PB)
    n0 = c.st("syl", [sN, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (NF, NF, NF))], "( (/) +o %s ) = %s" % (NF, NF))
    assert PC.count("( (/) +o %s )" % NF) == 1, PC
    p3b, PC2 = eq_sub(p, c, n0, "( (/) +o %s )" % NF, NF, PC)
    HB0 = "<. (/) , %s >." % HDM0
    hb0 = c.st("syl", [one, p.st("kba0", [p.st("opex", [], "%s e. _V" % HB0)], "( 1o e. _om -> %s = %s )" % (KB(HB0, "(/)", "1o"), HB0))], "%s = %s" % (KB(HB0, "(/)", "1o"), HB0))
    p4, PD = eq_sub(p, c, hb0, KB(HB0, "(/)", "1o"), HB0, PC2)
    p5, PE = eq_sub(p, c, c.st("a1i", [p.st("eqcomi", [p.st("df-1o", [], "1o = suc (/)")], "suc (/) = 1o")], "suc (/) = 1o"), "suc (/)", "1o", PD)
    PMBp = "<. 5o , <. %s , %s >. >." % (MAJp, BODz)
    assert PE == PMBp, PE
    ipz = c.st("eqtrd", [ip, c.st("eqtrd", [c.st("3eqtrd", [p2, p3, p3b], "%s = %s" % (PMB, PC2)), c.st("eqtrd", [p4, p5], "%s = %s" % (PC2, PMBp))], "%s = %s" % (PMB, PMBp))], "%s = %s" % (IDXp, PMBp))
    bm2 = c.st("eqtrd", [bm, ipz], "%s = %s" % (BD(RT1, NFM), PMBp))
    o2 = p.st("op2nd", [p.st("elexi", [p.st("5onn", [], "5o e. _om")], "5o e. _V"), p.st("opex", [], "<. %s , %s >. e. _V" % (MAJp, BODz))], "( 2nd ` %s ) = <. %s , %s >." % (PMBp, MAJp, BODz))
    o1 = p.st("op1st", [p.st("fvex", [], "%s e. _V" % MAJp), p.st("opex", [], "%s e. _V" % BODz)], "( 1st ` <. %s , %s >. ) = %s" % (MAJp, BODz, MAJp))
    dz = p.st("eqtri", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , %s >. )" % (PMBp, MAJp, BODz)), o1], "( 1st ` ( 2nd ` %s ) ) = %s" % (PMBp, MAJp))
    z4 = c.st("eqtrd", [dm_of(c, bm2, BD(RT1, NFM), PMBp), c.st("a1i", [dz], "( 1st ` ( 2nd ` %s ) ) = %s" % (PMBp, MAJp))], Z4p)
    # the body
    kpF = c.st("mpd", [kpMs, c.st("a1i", [p.st("ax-mp", [p.st("sssucid", [], "%s C_ %s" % (NFM, NS)), p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (NFM, NS, KPS(MOTH, NS), KPS(MOTH, NFM)))], "( %s -> %s )" % (KPS(MOTH, NS), KPS(MOTH, NFM)))], "( %s -> %s )" % (KPS(MOTH, NS), KPS(MOTH, NFM)))], KPS(MOTH, NFM))
    N1 = "( %s +o 1o )" % NFM
    e1 = c.st("syl2anc", [c.st("jca", [mK, kpF], "( %s e. KEx /\\ %s )" % (MOTH, KPS(MOTH, NFM))), c.st("jca", [nfm, one], "( %s e. _om /\\ 1o e. _om )" % NFM),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ 1o e. _om ) ) -> %s = %s )" % (MOTH, KPS(MOTH, NFM), NFM, BD(BD(MOTH, NFM), "1o"), BD(MOTH, N1)))],
                  "%s = %s" % (BD(BD(MOTH, NFM), "1o"), BD(MOTH, N1)))
    n1 = c.st("syl", [c.st("syl", [nfm, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (NFM, NFM))], "%s e. On" % NFM), p.st("oa1suc", [], "( %s e. On -> %s = %s )" % (NFM, N1, NS))], "%s = %s" % (N1, NS))
    e2 = c.st("eqtrd", [e1, c.st("fveq2d", [n1], "%s = %s" % (BD(MOTH, N1), BD(MOTH, NS)))], "%s = %s" % (BD(BD(MOTH, NFM), "1o"), BD(MOTH, NS)))
    bmm = c.st("eqtr3d", [c.st("fveq1d", [c.st("fveq2d", [rt1m], "( KBd ` %s ) = ( KBd ` %s )" % (RT1, MOTH))], "%s = %s" % (BD(RT1, NFM), BD(MOTH, NFM))), bm2], "%s = %s" % (BD(MOTH, NFM), PMBp))
    e3 = c.st("fveq1d", [c.st("fveq2d", [bmm], "( KBd ` %s ) = ( KBd ` %s )" % (BD(MOTH, NFM), PMBp))], "%s = %s" % (BD(BD(MOTH, NFM), "1o"), BD(PMBp, "1o")))
    hdO = nacl(nacl(one, "1o", sM, Mm), "( 1o +o %s )" % Mm, sO, MOFF("E"))
    BIN = lambda a_, b_: "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a_, b_, a_, b_, a_, b_)
    hK = c.st("syl", [hdO, p.st("kexbv", [], "( %s e. _om -> <. (/) , %s >. e. KEx )" % (HDz, HDz))], "<. (/) , %s >. e. KEx" % HDz)
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> <. (/) , (/) >. e. KEx )")], "<. (/) , (/) >. e. KEx")], "<. (/) , (/) >. e. KEx")
    bzK = c.st("simp1d", [c.st("syl2anc", [hK, b0K, p.st("kexbin", [], "( ( <. (/) , %s >. e. KEx /\\ <. (/) , (/) >. e. KEx ) -> %s )" % (HDz, BIN("<. (/) , %s >." % HDz, "<. (/) , (/) >.")))],
                                         BIN("<. (/) , %s >." % HDz, "<. (/) , (/) >."))], "%s e. KEx" % BODz)
    s1 = p.st("fveq2i", [p.st("df-1o", [], "1o = suc (/)")], "%s = %s" % (BD(PMBp, "1o"), BD(PMBp, "suc (/)")))
    s2 = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kbdsuc", [p.st("fvex", [], "%s e. _V" % MAJp), p.st("opex", [], "%s e. _V" % BODz)], "( (/) e. _om -> %s = %s )" % (BD(PMBp, "suc (/)"), BD(BODz, "(/)")))],
              "%s = %s" % (BD(PMBp, "suc (/)"), BD(BODz, "(/)")))
    s3 = c.st("syl", [bzK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (BODz, BD(BODz, "(/)"), BODz))], "%s = %s" % (BD(BODz, "(/)"), BODz))
    s4 = c.st("eqtrd", [c.st("a1i", [p.st("eqtri", [s1, s2], "%s = %s" % (BD(PMBp, "1o"), BD(BODz, "(/)")))], "%s = %s" % (BD(PMBp, "1o"), BD(BODz, "(/)"))), s3], "%s = %s" % (BD(PMBp, "1o"), BODz))
    rns = c.st("fveq1d", [c.st("fveq2d", [rt1m], "( KBd ` %s ) = ( KBd ` %s )" % (RT1, MOTH))], "%s = %s" % (BD(RT1, NS), BD(MOTH, NS)))
    z5 = c.st("eqtrd", [rns, c.st("eqtr3d", [e2, c.st("eqtrd", [e3, s4], "%s = %s" % (BD(BD(MOTH, NFM), "1o"), BODz))], "%s = %s" % (BD(MOTH, NS), BODz))], Z5p)
    c.st("3jca", [c.st("3jca", [y0, y1, z1], "( %s /\\ %s /\\ %s )" % (Y0, Y1, Z1p)), c.st("jca", [z2, z3], "( %s /\\ %s )" % (Z2p, Z3p)), c.st("3jca", [z4, z5, z6], "( %s /\\ %s /\\ %s )" % (Z4p, Z5p, Z6p))], KMRTZP_C)
    p.done()


if __name__ == "__main__":
    gen_kmrtzp()
    open("k105a.msrc", "w").write("\n".join(kh.L) + "\n")
