#!/usr/bin/env python3
"""Step 4c, M4 (k43, first part): a valuation reached through the binders of
a mutual block's recursor type with motive types ` ( H ` e ) ` and minor
premises ` ( G ` k ) ` (the shape ` RTGm ` of ` kmrtgsh ` ), taken apart
( kmvgd1 - kmvgd4 , the analogues of k27g's kvgd1 - kvgd4 ): the indices and
the major premise after the minor premises, the motives and the minor
premises after the parameters, the parameters ( kmvgd1 ); the parameters and
indices of former ` E ` ( kmvgd2 , with the hypothesis ` PARU ` that the
parameter binders of ` E ` 's type are those of former ` (/) ` 's); each
motive and each minor premise in its binder type at the values bound
before it ( kmvgd3 ); the major premise in its type and the value of the
body, the motive of ` E ` at the indices and the major premise
( kmvgd4 ).  Writes k43a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, W, KI, KPS, rw, up
from k13c import AW, ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, PARt, exl, pi_parts
from k16c import XTl, KIl
from k16d import kparxt2_inst, kxtdm_inst, kps_le_n, xtshr_g, kxtpt_inst, kiba_inst, kawext_inst, fvmpt_at, elnn_l
from k41h import Pp, NF, Mm, USp
from k41e import KMIDX_H, kmidx_out, IDXp, Qq, As, A1p, KBA, LA, NFM, PMB, MAJs, BODYs, BAQ, HDM, NN
from k41f import RTGm, MOTH, CHG, NRm, NQ, MQ, A1z, HM, GM, KMRTGSH_H, KMRTGSH_C, R1, R2, R3, R4
from karith import Arith

X1 = "( u' e. _om |-> ( z' ` ( 1o +o u' ) ) )"
HH = "( t' e. _om |-> ( %s ` ( %s +o t' ) ) )" % (X1, Qq)
GGp = PARt(HH, NFM)
MNF = "( %s +o %s )" % (Mm, NF)
ZZ = "( q' e. _om |-> ( %s ` if ( q' e. %s , q' , ( %s +o q' ) ) ) )" % (X1, Qq, MNF)
N1 = "( %s +o ( %s +o %s ) )" % (Pp, NFM, Qq)
N2 = "( %s +o %s )" % (Pp, NFM)
SGp = "( j' e. _om |-> ( ( KEv ` ( %s ` j' ) ) ` S ) )" % USp
SGj = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` S ) )" % USp
ZX = "z' e. %s" % XTl(RTGm, NRm, R0, "S", "U")
VRDm_H = (KMRTGSH_H, ("S e. %s" % D1, "U e. %s" % D3), ZX)
KLO = "( ( KLv ` _om ) ^m _om )"
KE = lambda e: "( KSb ` <. %s , suc %s >. )" % (NF, e)
KJ = lambda j: "( KSb ` <. %s , suc %s >. )" % (Mm, j)
MOf = lambda e: "( %s ` ( %s +o %s ) )" % (HH, Mm, KE(e))
MINa = lambda j: "( %s ` %s )" % (HH, KJ(j))
SHW = lambda o: "( w e. _om |-> ( %s ` ( suc %s +o w ) ) )" % (HH, o)
X0 = "( z' ` (/) )"


def mfacts(p, c):
    """labels of kmidx and kmrtgsh in a context containing KMRTGSH_H"""
    g = c.get
    O1, O2, O3, O4, O5 = kmidx_out()
    KO = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5)
    ki = c.st("syl", [g(tstr(KMIDX_H)), p.st("kmidx", [], "( %s -> %s )" % (tstr(KMIDX_H), KO))], KO)
    o123, o45 = c.st("simpld", [ki], "( %s /\\ %s /\\ %s )" % (O1, O2, O3)), c.st("simprd", [ki], "( %s /\\ %s )" % (O4, O5))
    o1, o2, o3 = c.st("simp1d", [o123], O1), c.st("simp2d", [o123], O2), c.st("simp3d", [o123], O3)
    o4 = c.st("simpld", [o45], O4)
    kr = c.st("syl", [g(tstr(KMRTGSH_H)), p.st("kmrtgsh", [], "( %s -> %s )" % (tstr(KMRTGSH_H), KMRTGSH_C))], KMRTGSH_C)
    r1, r2 = c.st("simp1d", [kr], R1), c.st("simp2d", [kr], R2)
    r34 = c.st("simp3d", [kr], "( %s /\\ %s )" % (R3, R4))
    r3, r4 = c.st("simpld", [r34], R3), c.st("simprd", [r34], R4)
    f = dict(rtK=c.st("simpld", [r1], "%s e. KEx" % RTGm), kpRT=c.st("simprd", [r1], KPS(RTGm, NRm)),
             dmR=c.st("simpld", [r2], "A. k e. %s %s = %s" % (Pp, DM(RTGm, "k"), DM(A1z, "k"))), bdR=c.st("simprd", [r2], "%s = %s" % (BD(RTGm, Pp), MOTH)),
             mK=c.st("simp1d", [r3], "%s e. KEx" % MOTH), kpM=c.st("simp2d", [r3], KPS(MOTH, NQ)),
             chK=c.st("simp1d", [r4], "%s e. KEx" % CHG))
    r33 = c.st("simp3d", [r3], "( A. k e. %s %s = %s /\\ %s = %s )" % (NF, DM(MOTH, "k"), HM("k"), BD(MOTH, NF), CHG))
    f.update(dmM=c.st("simpld", [r33], "A. k e. %s %s = %s" % (NF, DM(MOTH, "k"), HM("k"))), bdM=c.st("simprd", [r33], "%s = %s" % (BD(MOTH, NF), CHG)))
    r43 = c.st("simp3d", [r4], "( A. k e. %s %s = %s /\\ %s = %s )" % (Mm, DM(CHG, "k"), GM("k"), BD(CHG, Mm), IDXp))
    f.update(dmC=c.st("simpld", [r43], "A. k e. %s %s = %s" % (Mm, DM(CHG, "k"), GM("k"))), bdC=c.st("simprd", [r43], "%s = %s" % (BD(CHG, Mm), IDXp)))
    f["a1K"], f["kpA1"] = c.st("simp1d", [o1], "%s e. KEx" % A1p), c.st("simp2d", [o1], KPS(A1p, NN))
    f["kbaK"], f["kpKBA"], f["kpA1P"] = c.st("simp1d", [o2], "%s e. KEx" % KBA), c.st("simp2d", [o2], KPS(KBA, Qq)), c.st("simp3d", [o2], KPS(A1p, Pp))
    f["laK"], f["kpLA"] = c.st("simp1d", [o3], "%s e. KEx" % LA), c.st("simp2d", [o3], KPS(LA, Qq))
    f["idK"], f["kpID"] = c.st("simp1d", [o4], "%s e. KEx" % IDXp), c.st("simp2d", [o4], KPS(IDXp, Qq))
    o43 = c.st("simp3d", [o4], "( A. k e. %s %s = %s /\\ %s = %s )" % (Qq, DM(IDXp, "k"), DM(LA, "k"), BD(IDXp, Qq), PMB))
    f["dmID"], f["bdID"] = c.st("simpld", [o43], "A. k e. %s %s = %s" % (Qq, DM(IDXp, "k"), DM(LA, "k"))), c.st("simprd", [o43], "%s = %s" % (BD(IDXp, Qq), PMB))
    return f


def arith(p, c):
    g = c.get
    return Arith(p, c, {Pp: g("%s e. _om" % Pp), Qq: g("%s e. _om" % Qq), Mm: g("%s e. _om" % Mm), NF: g("%s e. _om" % NF)})


def kbdcmp_inst(p, c, E, El, N, Nl, K, Kl, kps):
    """( H -> BD ( BD ( E , N ) , K ) = BD ( E , ( N +o K ) ) )"""
    st = "%s = %s" % (BD(BD(E, N), K), BD(E, "( %s +o %s )" % (N, K)))
    return c.st("syl2anc", [c.st("jca", [El, kps], "( %s e. KEx /\\ %s )" % (E, KPS(E, N))), c.st("jca", [Nl, Kl], "( %s e. _om /\\ %s e. _om )" % (N, K)),
                            p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (E, KPS(E, N), N, K, st))], st)


def bd_rt(p, c, f, A):
    """( H -> BD ( RTGm , N2 ) = IDXp ) and KPS ( MOTH , NF ) , KPS ( RTGm , N2 )"""
    kpn2 = kps_le_n(p, c, RTGm, N2, NRm, None, None, A.le(N2, NRm), f["kpRT"])
    kpP = kps_le_n(p, c, RTGm, Pp, NRm, None, None, A.le(Pp, NRm), f["kpRT"])
    bc = kbdcmp_inst(p, c, RTGm, f["rtK"], Pp, A.mem(Pp), NFM, A.mem(NFM), kpP)
    bc2 = c.st("eqtr3d", [bc, c.st("fveq1d", [c.st("fveq2d", [f["bdR"]], "( KBd ` %s ) = ( KBd ` %s )" % (BD(RTGm, Pp), MOTH))], "%s = %s" % (BD(BD(RTGm, Pp), NFM), BD(MOTH, NFM)))],
               "%s = %s" % (BD(RTGm, N2), BD(MOTH, NFM)))
    kpMN = kps_le_n(p, c, MOTH, NF, NQ, None, None, A.le(NF, NQ), f["kpM"])
    bm = kbdcmp_inst(p, c, MOTH, f["mK"], NF, A.mem(NF), Mm, A.mem(Mm), kpMN)
    bm2 = c.st("eqtr3d", [bm, c.st("fveq1d", [c.st("fveq2d", [f["bdM"]], "( KBd ` %s ) = ( KBd ` %s )" % (BD(MOTH, NF), CHG))], "%s = %s" % (BD(BD(MOTH, NF), Mm), BD(CHG, Mm)))],
               "%s = %s" % (BD(MOTH, NFM), BD(CHG, Mm)))
    bdN2 = c.st("eqtrd", [c.st("eqtrd", [bc2, bm2], "%s = %s" % (BD(RTGm, N2), BD(CHG, Mm))), f["bdC"]], "%s = %s" % (BD(RTGm, N2), IDXp))
    return dict(kpn2=kpn2, kpP=kpP, kpMN=kpMN, bdN2=bdN2)


D1Ca = "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (X1, XTl(LA, Qq, HH, "S", "U"), HH, XTl(MOTH, NFM, GGp, "S", "U"), GGp, XTl(A1z, Pp, R0, "S", "U"))
D1Cb = "( %s e. %s /\\ %s e. %s /\\ %s )" % (HH, D2, GGp, D2, KPS(MOTH, NFM))
D1C = "( %s /\\ %s )" % (D1Ca, D1Cb)


def gen_kmvgd1():
    p = P("kmvgd1", "A valuation reached through the binders of a mutual block's recursor type, taken apart: the indices and the major premise "
          "after the minor premises, the motives and the minor premises after the parameters, and the parameters.")
    c = Ctx(p, VRDm_H)
    g = c.get
    f = mfacts(p, c)
    A = arith(p, c)
    sP, sQ, sU, xX = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("U e. %s" % D3), g(ZX)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    one, n1, n2, nfm = A.mem("1o"), A.mem(N1), A.mem(N2), A.mem(NFM)
    nr1 = A.eq(NRm, "( %s +o 1o )" % N1)
    x1, _ = rw(p, c, xX, ZX, nr1, NRm, "( %s +o 1o )" % N1)
    kp1, _ = rw(p, c, f["kpRT"], KPS(RTGm, NRm), nr1, NRm, "( %s +o 1o )" % N1)
    X1w = PARt("z'", "1o")
    p1, _ = kparxt2_inst(p, c, RTGm, f["rtK"], N1, n1, "1o", one, kp1, R0, r0, "z'", x1)
    cb1 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = u' -> ( z' ` ( 1o +o w ) ) = ( z' ` ( 1o +o u' ) ) )")], "%s = %s" % (X1w, X1))], "%s = %s" % (X1w, X1))
    p1b, _ = rw(p, c, p1, "%s e. %s" % (X1w, XTl(RTGm, N1, R0, "S", "U")), cb1, X1w, X1)
    n12 = A.eq(N1, "( %s +o %s )" % (N2, Qq))
    p1c, _ = rw(p, c, p1b, "%s e. %s" % (X1, XTl(RTGm, N1, R0, "S", "U")), n12, N1, "( %s +o %s )" % (N2, Qq))
    kpn1 = kps_le_n(p, c, RTGm, N1, "( %s +o 1o )" % N1, None, None, A.le(N1, "( %s +o 1o )" % N1), kp1)
    kpn1b, _ = rw(p, c, kpn1, KPS(RTGm, N1), n12, N1, "( %s +o %s )" % (N2, Qq))
    HHw = PARt(X1, Qq)
    p2, x1i = kparxt2_inst(p, c, RTGm, f["rtK"], N2, n2, Qq, sQ, kpn1b, R0, r0, X1, p1c)
    cb2 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = t' -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o t' ) ) )" % (X1, Qq, X1, Qq))], "%s = %s" % (HHw, HH))], "%s = %s" % (HHw, HH))
    p2b, _ = rw(p, c, p2, "%s e. %s" % (HHw, XTl(RTGm, N2, R0, "S", "U")), cb2, HHw, HH)
    x1j, _ = rw(p, c, x1i, "%s e. %s" % (X1, XTl(BD(RTGm, N2), Qq, HHw, "S", "U")), cb2, HHw, HH)
    b = bd_rt(p, c, f, A)
    p3, hhi = kparxt2_inst(p, c, RTGm, f["rtK"], Pp, sP, NFM, nfm, b["kpn2"], R0, r0, HH, p2b)
    hhi2, _ = rw(p, c, hhi, "%s e. %s" % (HH, XTl(BD(RTGm, Pp), NFM, GGp, "S", "U")), f["bdR"], BD(RTGm, Pp), MOTH)
    eqA = kxtdm_inst(p, c, RTGm, f["rtK"], A1z, g("%s e. KEx" % A1z), Pp, sP, b["kpP"], g(KPS(A1z, Pp)), f["dmR"], R0, r0)
    p4 = c.st("eleqtrd", [p3, eqA], "%s e. %s" % (GGp, XTl(A1z, Pp, R0, "S", "U")))
    x1k, _ = rw(p, c, x1j, "%s e. %s" % (X1, XTl(BD(RTGm, N2), Qq, HH, "S", "U")), b["bdN2"], BD(RTGm, N2), IDXp)
    hD = c.st("simpld", [xtshr_g(p, c, RTGm, f["rtK"], N2, n2, b["kpn2"], R0, r0, HH, p2b, "S", g("S e. %s" % D1), "U", sU)], "%s e. %s" % (HH, D2))
    eqL = kxtdm_inst(p, c, IDXp, f["idK"], LA, f["laK"], Qq, sQ, f["kpID"], f["kpLA"], f["dmID"], HH, hD)
    p6 = c.st("eleqtrd", [x1k, eqL], "%s e. %s" % (X1, XTl(LA, Qq, HH, "S", "U")))
    gD = c.st("syl2anc", [hD, nfm, p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (HH, D2, NFM, GGp, D2))], "%s e. %s" % (GGp, D2))
    kpb = c.st("syl2anc", [c.st("jca", [f["rtK"], b["kpn2"]], "( %s e. KEx /\\ %s )" % (RTGm, KPS(RTGm, N2))), c.st("jca", [sP, nfm], "( %s e. _om /\\ %s e. _om )" % (Pp, NFM)),
                           p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (RTGm, KPS(RTGm, N2), Pp, NFM, KPS(BD(RTGm, Pp), NFM)))], KPS(BD(RTGm, Pp), NFM))
    kpM2, _ = rw(p, c, kpb, KPS(BD(RTGm, Pp), NFM), f["bdR"], BD(RTGm, Pp), MOTH)
    c.st("jca", [c.st("3jca", [p6, hhi2, p4], D1Ca), c.st("3jca", [hD, gD, kpM2], D1Cb)], D1C)
    p.done()


def d1_at(p, c):
    k = c.st("syl", [c.get(tstr(VRDm_H)), p.st("kmvgd1", [], "( %s -> %s )" % (tstr(VRDm_H), D1C))], D1C)
    a, b = c.st("simpld", [k], D1Ca), c.st("simprd", [k], D1Cb)
    return dict(x1L=c.st("simp1d", [a], "%s e. %s" % (X1, XTl(LA, Qq, HH, "S", "U"))), hhM=c.st("simp2d", [a], "%s e. %s" % (HH, XTl(MOTH, NFM, GGp, "S", "U"))),
                gA=c.st("simp3d", [a], "%s e. %s" % (GGp, XTl(A1z, Pp, R0, "S", "U"))), hD=c.st("simp1d", [b], "%s e. %s" % (HH, D2)), gD=c.st("simp2d", [b], "%s e. %s" % (GGp, D2)),
                kpMN=c.st("simp3d", [b], KPS(MOTH, NFM)))


PARU = "A. k e. %s %s = %s" % (Pp, DM(A1z, "k"), DM(A1p, "k"))
VRD2_H = (VRDm_H, PARU)
D2C = "( %s e. %s /\\ %s e. %s )" % (ZZ, XTl(KBA, Qq, GGp, "S", "U"), ZZ, XTl(As, NN, R0, SGp, "U"))


def gen_kmvgd2():
    p = P("kmvgd2", "The parameters and the indices of former ` E ` read off a valuation reached through the binders of a mutual block's recursor type.")
    c = Ctx(p, VRD2_H)
    g = c.get
    f = mfacts(p, c)
    A = arith(p, c)
    d = d1_at(p, c)
    sS, sP, sQ, sU = g("S e. %s" % D1), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("U e. %s" % D3)
    nfm = A.mem(NFM)
    MAPx = "( v e. _om |-> ( %s ` if ( v e. %s , v , ( %s +o v ) ) ) )" % (X1, Qq, NFM)
    LFH = "( ( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s e. _om /\\ %s ) ) /\\ %s e. %s )" % (D1, HH, D2, D3, KBA, NFM, Qq, KPS(KBA, Qq), X1, XTl(LA, Qq, HH, "S", "U"))
    l1 = c.st("3jca", [c.st("3jca", [sS, d["hD"], sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, HH, D2, D3)), f["kbaK"], nfm], "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ %s e. _om )" % (D1, HH, D2, D3, KBA, NFM))
    l2 = c.st("jca", [sQ, f["kpKBA"]], "( %s e. _om /\\ %s )" % (Qq, KPS(KBA, Qq)))
    lfh = c.st("jca", [c.st("jca", [l1, l2], LFH[2:LFH.rindex(" /\\ %s e. " % X1)]), d["x1L"]], LFH)
    z0 = c.st("syl", [lfh, p.st("kxtliftf", [], "( %s -> %s e. %s )" % (LFH, MAPx, XTl(KBA, Qq, GGp, "S", "U")))], "%s e. %s" % (MAPx, XTl(KBA, Qq, GGp, "S", "U")))
    MAPm = MAPx.replace("( %s +o v )" % NFM, "( %s +o v )" % MNF)
    e1 = c.st("syl", [A.eq(NFM, MNF), p.st("!cong", [], "( %s = %s -> %s = %s )" % (NFM, MNF, MAPx, MAPm))], "%s = %s" % (MAPx, MAPm))
    cb = p.st("cbvmptv", [p.st("!cong", [], "( v = q' -> ( %s ` if ( v e. %s , v , ( %s +o v ) ) ) = ( %s ` if ( q' e. %s , q' , ( %s +o q' ) ) ) )" % (X1, Qq, MNF, X1, Qq, MNF))], "%s = %s" % (MAPm, ZZ))
    ez = c.st("eqtrd", [e1, c.st("a1i", [cb], "%s = %s" % (MAPm, ZZ))], "%s = %s" % (MAPx, ZZ))
    z1, _ = rw(p, c, z0, "%s e. %s" % (MAPx, XTl(KBA, Qq, GGp, "S", "U")), ez, MAPx, ZZ)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    eqP = kxtdm_inst(p, c, A1z, g("%s e. KEx" % A1z), A1p, f["a1K"], Pp, sP, g(KPS(A1z, Pp)), f["kpA1P"], g(PARU), R0, r0)
    gA1 = c.st("eleqtrd", [d["gA"], eqP], "%s e. %s" % (GGp, XTl(A1p, Pp, R0, "S", "U")))
    JH = "( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ ( %s e. %s /\\ %s e. %s ) )" % (
        D1, R0, D2, D3, A1p, KPS(A1p, Pp), Pp, Qq, GGp, XTl(A1p, Pp, R0, "S", "U"), ZZ, XTl(KBA, Qq, GGp, "S", "U"))
    jh = c.st("jca", [c.st("jca", [c.st("3jca", [sS, r0, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)),
                                    c.st("3jca", [f["a1K"], f["kpA1P"], c.st("jca", [sP, sQ], "( %s e. _om /\\ %s e. _om )" % (Pp, Qq))], "( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) )" % (A1p, KPS(A1p, Pp), Pp, Qq))],
                             "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (D1, R0, D2, D3, A1p, KPS(A1p, Pp), Pp, Qq)),
                      c.st("jca", [gA1, z1], "( %s e. %s /\\ %s e. %s )" % (GGp, XTl(A1p, Pp, R0, "S", "U"), ZZ, XTl(KBA, Qq, GGp, "S", "U")))], JH)
    assert KBA == BD(A1p, Pp)
    zA1 = c.st("syl", [jh, p.st("kxtjoin", [], "( %s -> %s e. %s )" % (JH, ZZ, XTl(A1p, NN, R0, "S", "U")))], "%s e. %s" % (ZZ, XTl(A1p, NN, R0, "S", "U")))
    nn = A.mem(NN)
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    INH = "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s )" % (D1, R0, D2, D3, As, NN, KPS(As, NN), USp, KLO)
    inh = c.st("3jca", [c.st("3jca", [sS, r0, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)),
                        c.st("3jca", [g("%s e. KEx" % As), nn, g(KPS(As, NN))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, NN, KPS(As, NN))), us], INH)
    xi = c.st("syl", [inh, p.st("kxtinsl", [], "( %s -> %s = %s )" % (INH, XTl(A1p, NN, R0, "S", "U"), XTl(As, NN, R0, SGj, "U")))], "%s = %s" % (XTl(A1p, NN, R0, "S", "U"), XTl(As, NN, R0, SGj, "U")))
    ej = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> ( ( KEv ` ( %s ` j ) ) ` S ) = ( ( KEv ` ( %s ` j' ) ) ` S ) )" % (USp, USp))], "%s = %s" % (SGj, SGp))
    xj = c.st("a1i", [p.st("ax-mp", [ej, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SGj, SGp, XTl(As, NN, R0, SGj, "U"), XTl(As, NN, R0, SGp, "U")))], "%s = %s" % (XTl(As, NN, R0, SGj, "U"), XTl(As, NN, R0, SGp, "U")))],
              "%s = %s" % (XTl(As, NN, R0, SGj, "U"), XTl(As, NN, R0, SGp, "U")))
    xi2 = c.st("eqtrd", [xi, xj], "%s = %s" % (XTl(A1p, NN, R0, "S", "U"), XTl(As, NN, R0, SGp, "U")))
    c.st("jca", [z1, c.st("eleqtrd", [zA1, xi2], "%s e. %s" % (ZZ, XTl(As, NN, R0, SGp, "U")))], D2C)
    p.done()


MOC = lambda e: "%s e. ( %s i^i LW )" % (MOf(e), KIl(HM(e), SHW("( %s +o %s )" % (Mm, KE(e))), "S", "U"))
JC = lambda j: "%s e. ( %s i^i LW )" % (MINa(j), KIl(GM(j), SHW(KJ(j)), "S", "U"))
D3C = "( A. e e. %s %s /\\ A. j e. %s %s )" % (NF, MOC("e"), Mm, JC("j"))


def gen_kmvgd3():
    p = P("kmvgd3", "The motives and the minor premises of a valuation reached through the binders of a mutual block's recursor type, "
          "each in its binder type at the values bound before it.")
    c = Ctx(p, VRDm_H)
    g = c.get
    f = mfacts(p, c)
    A = arith(p, c)
    d = d1_at(p, c)
    nfm, sN, sM = A.mem(NFM), g("%s e. _om" % NF), g("%s e. _om" % Mm)
    kpMN = kps_le_n(p, c, MOTH, NF, NQ, None, None, A.le(NF, NQ), f["kpM"])
    # the parameters' valuation with the bound variable c ( kxtpt binds w )
    GGc = "( c e. _om |-> ( %s ` ( %s +o c ) ) )" % (HH, NFM)
    eqc = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = c -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o c ) ) )" % (HH, NFM, HH, NFM))], "%s = %s" % (GGp, GGc))], "%s = %s" % (GGp, GGc))
    hhMc, _ = rw(p, c, d["hhM"], "%s e. %s" % (HH, XTl(MOTH, NFM, GGp, "S", "U")), eqc, GGp, GGc)
    gDc = c.st("eqeltrrd", [eqc, d["gD"]], "%s e. %s" % (GGc, D2))

    def pe(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        eN = c2.get("a e. %s" % NF)
        sbe = c2.st("syl2anc", [L(sN, "%s e. _om" % NF), eN, p.st("ksbreg", [], "( ( %s e. _om /\\ a e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = a ) )" % (NF, NF, KE("a"), NF, NF, KE("a")))],
                    "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = a )" % (KE("a"), NF, NF, KE("a")))
        keO = elnn_l(p, c2, KE("a"), c2.st("simpld", [sbe], "%s e. %s" % (KE("a"), NF)), NF, L(sN, "%s e. _om" % NF))
        aO = elnn_l(p, c2, "a", eN, NF, L(sN, "%s e. _om" % NF))
        inv = c2.st("syl2anc", [L(sN, "%s e. _om" % NF), eN, p.st("ksbinvg", [], "( ( %s e. _om /\\ a e. %s ) -> ( suc a +o %s ) = %s )" % (NF, NF, KE("a"), NF))], "( suc a +o %s ) = %s" % (KE("a"), NF))
        A2 = Arith(p, c2, {Mm: L(sM, "%s e. _om" % Mm), KE("a"): keO, "a": aO, NF: L(sN, "%s e. _om" % NF)})
        O = "( %s +o %s )" % (Mm, KE("a"))
        SA = "( suc a +o %s )" % KE("a")
        e1 = A2.eq("( %s +o suc a )" % O, "( %s +o %s )" % (SA, Mm))
        eq = c2.st("eqtrd", [e1, c2.st("oveq1d", [inv], "( %s +o %s ) = %s" % (SA, Mm, NFM))], "( %s +o suc a ) = %s" % (O, NFM))
        mo = kxtpt_inst(p, c2, MOTH, L(f["mK"], "%s e. KEx" % MOTH), NFM, L(nfm, "%s e. _om" % NFM), L(d["kpMN"], KPS(MOTH, NFM)), GGc, L(gDc, "%s e. %s" % (GGc, D2)),
                        HH, L(hhMc, "%s e. %s" % (HH, XTl(MOTH, NFM, GGc, "S", "U"))), O, A2.mem(O), "a", aO, eq)
        dm = rsp_at(p, c2, "k", "a", NF, lambda k: "%s = %s" % (DM(MOTH, k), HM(k)), L(f["dmM"], "A. k e. %s %s = %s" % (NF, DM(MOTH, "k"), HM("k"))), eN)
        r, _ = rw(p, c2, mo, "%s e. ( %s i^i LW )" % (MOf("a"), KIl(DM(MOTH, "a"), SHW(O), "S", "U")), dm, DM(MOTH, "a"), HM("a"))
        return r
    ale = ral_intro(p, c, "e", "a", NF, MOC, pe)

    def pj(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        jM = c2.get("a e. %s" % Mm)
        sbj = c2.st("syl2anc", [L(sM, "%s e. _om" % Mm), jM, p.st("ksbreg", [], "( ( %s e. _om /\\ a e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = a ) )" % (Mm, Mm, KJ("a"), Mm, Mm, KJ("a")))],
                    "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = a )" % (KJ("a"), Mm, Mm, KJ("a")))
        kjO = elnn_l(p, c2, KJ("a"), c2.st("simpld", [sbj], "%s e. %s" % (KJ("a"), Mm)), Mm, L(sM, "%s e. _om" % Mm))
        aO = elnn_l(p, c2, "a", jM, Mm, L(sM, "%s e. _om" % Mm))
        inv = c2.st("syl2anc", [L(sM, "%s e. _om" % Mm), jM, p.st("ksbinvg", [], "( ( %s e. _om /\\ a e. %s ) -> ( suc a +o %s ) = %s )" % (Mm, Mm, KJ("a"), Mm))], "( suc a +o %s ) = %s" % (KJ("a"), Mm))
        A2 = Arith(p, c2, {Mm: L(sM, "%s e. _om" % Mm), KJ("a"): kjO, "a": aO, NF: L(sN, "%s e. _om" % NF)})
        K = "( %s +o a )" % NF
        SA = "( suc a +o %s )" % KJ("a")
        e1 = A2.eq("( %s +o suc %s )" % (KJ("a"), K), "( %s +o %s )" % (NF, SA))
        eq = c2.st("eqtrd", [e1, c2.st("oveq2d", [inv], "( %s +o %s ) = %s" % (NF, SA, NFM))], "( %s +o suc %s ) = %s" % (KJ("a"), K, NFM))
        mn = kxtpt_inst(p, c2, MOTH, L(f["mK"], "%s e. KEx" % MOTH), NFM, L(nfm, "%s e. _om" % NFM), L(d["kpMN"], KPS(MOTH, NFM)), GGc, L(gDc, "%s e. %s" % (GGc, D2)),
                        HH, L(hhMc, "%s e. %s" % (HH, XTl(MOTH, NFM, GGc, "S", "U"))), KJ("a"), kjO, K, A2.mem(K), eq)
        bc = kbdcmp_inst(p, c2, MOTH, L(f["mK"], "%s e. KEx" % MOTH), NF, L(sN, "%s e. _om" % NF), "a", aO, L(kpMN, KPS(MOTH, NF)))
        bc2 = c2.st("eqtr3d", [bc, c2.st("fveq1d", [c2.st("fveq2d", [L(f["bdM"], "%s = %s" % (BD(MOTH, NF), CHG))], "( KBd ` %s ) = ( KBd ` %s )" % (BD(MOTH, NF), CHG))], "%s = %s" % (BD(BD(MOTH, NF), "a"), BD(CHG, "a")))],
                    "%s = %s" % (BD(MOTH, K), BD(CHG, "a")))
        dmq = c2.st("fveq2d", [c2.st("fveq2d", [bc2], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(MOTH, K), BD(CHG, "a")))], "%s = %s" % (DM(MOTH, K), DM(CHG, "a")))
        dmc = rsp_at(p, c2, "k", "a", Mm, lambda k: "%s = %s" % (DM(CHG, k), GM(k)), L(f["dmC"], "A. k e. %s %s = %s" % (Mm, DM(CHG, "k"), GM("k"))), jM)
        r, _ = rw(p, c2, mn, "%s e. ( %s i^i LW )" % (MINa("a"), KIl(DM(MOTH, K), SHW(KJ("a")), "S", "U")), c2.st("eqtrd", [dmq, dmc], "%s = %s" % (DM(MOTH, K), GM("a"))), DM(MOTH, K), GM("a"))
        return r
    alj = ral_intro(p, c, "j", "a", Mm, JC, pj)
    c.st("jca", [ale, alj], D3C)
    p.done()


D4C = "( %s e. ( %s i^i LW ) /\\ %s = ( %s \" { %s } ) )" % (X0, KIl(MAJs, X1, "S", "U"), KIl(BD(RTGm, NRm), "z'", "S", "U"), AW(MOf("E"), Qq, ZZ), X0)


def gen_kmvgd4():
    p = P("kmvgd4", "The major premise of a valuation reached through the binders of a mutual block's recursor type, in its binder type, "
          "and the value of the recursor type's body there: the motive of former ` E ` at the indices and the major premise.")
    c = Ctx(p, VRD2_H)
    g = c.get
    f = mfacts(p, c)
    A = arith(p, c)
    b = bd_rt(p, c, f, A)
    sS, sQ, sU, xX = g("S e. %s" % D1), g("%s e. _om" % Qq), g("U e. %s" % D3), g(ZX)
    A.labs[KE("E")] = g("%s e. _om" % KE("E"))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    z0, one, n1, nrom = A.mem("(/)"), A.mem("1o"), A.mem(N1), A.mem(NRm)
    e0 = A.eq("( (/) +o suc %s )" % N1, NRm)
    mj1 = kxtpt_inst(p, c, RTGm, f["rtK"], NRm, nrom, f["kpRT"], R0, r0, "z'", xX, "(/)", z0, N1, n1, e0)
    Xs = "( w e. _om |-> ( z' ` ( suc (/) +o w ) ) )"
    Xo = "( w e. _om |-> ( z' ` ( 1o +o w ) ) )"
    xq1 = c.st("a1i", [p.st("mpteq2i", [p.st("fveq2i", [p.st("oveq1i", [p.st("eqcomi", [p.st("df-1o", [], "1o = suc (/)")], "suc (/) = 1o")], "( suc (/) +o w ) = ( 1o +o w )")],
                                                         "( z' ` ( suc (/) +o w ) ) = ( z' ` ( 1o +o w ) )")], "%s = %s" % (Xs, Xo))], "%s = %s" % (Xs, Xo))
    xq2 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = u' -> ( z' ` ( 1o +o w ) ) = ( z' ` ( 1o +o u' ) ) )")], "%s = %s" % (Xo, X1))], "%s = %s" % (Xo, X1))
    xq = c.st("eqtrd", [xq1, xq2], "%s = %s" % (Xs, X1))
    mj2, _ = rw(p, c, mj1, "%s e. ( %s i^i LW )" % (X0, KIl(DM(RTGm, N1), Xs, "S", "U")), xq, Xs, X1)
    # BD ( RTGm , N1 ) = PMB
    NQ2 = "( %s +o %s )" % (N2, Qq)
    kpn2 = b["kpn2"]
    bc = kbdcmp_inst(p, c, RTGm, f["rtK"], N2, A.mem(N2), Qq, sQ, kpn2)
    bc1 = c.st("eqtr4d", [c.st("fveq2d", [A.eq(N1, NQ2)], "%s = %s" % (BD(RTGm, N1), BD(RTGm, NQ2))), bc], "%s = %s" % (BD(RTGm, N1), BD(BD(RTGm, N2), Qq)))
    bc2 = c.st("eqtrd", [c.st("eqtrd", [bc1, c.st("fveq1d", [c.st("fveq2d", [b["bdN2"]], "( KBd ` %s ) = ( KBd ` %s )" % (BD(RTGm, N2), IDXp))], "%s = %s" % (BD(BD(RTGm, N2), Qq), BD(IDXp, Qq)))],
                                        "%s = %s" % (BD(RTGm, N1), BD(IDXp, Qq))), f["bdID"]], "%s = %s" % (BD(RTGm, N1), PMB))
    o1m, o23m = pi_parts(p, c, PMB, MAJs, BODYs)
    dmm = c.st("eqtrd", [c.st("fveq2d", [c.st("fveq2d", [bc2], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(RTGm, N1), PMB))], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(RTGm, N1), PMB)),
                         c.st("a1i", [o23m], "( 1st ` ( 2nd ` %s ) ) = %s" % (PMB, MAJs))], "%s = %s" % (DM(RTGm, N1), MAJs))
    mj3, _ = rw(p, c, mj2, "%s e. ( %s i^i LW )" % (X0, KIl(DM(RTGm, N1), X1, "S", "U")), dmm, DM(RTGm, N1), MAJs)
    # BD ( RTGm , NRm ) = BODYs
    N11 = "( %s +o 1o )" % N1
    kpn1 = kps_le_n(p, c, RTGm, N1, NRm, None, None, A.le(N1, NRm), f["kpRT"])
    bn = kbdcmp_inst(p, c, RTGm, f["rtK"], N1, n1, "1o", one, kpn1)
    bn1 = c.st("eqtr4d", [c.st("fveq2d", [A.eq(NRm, N11)], "%s = %s" % (BD(RTGm, NRm), BD(RTGm, N11))), bn], "%s = %s" % (BD(RTGm, NRm), BD(BD(RTGm, N1), "1o")))
    bn2 = c.st("fveq1d", [c.st("fveq2d", [bc2], "( KBd ` %s ) = ( KBd ` %s )" % (BD(RTGm, N1), PMB))], "%s = %s" % (BD(BD(RTGm, N1), "1o"), BD(PMB, "1o")))
    b1s = p.st("eqtri", [p.st("fveq2i", [p.st("df-1o", [], "1o = suc (/)")], "%s = %s" % (BD(PMB, "1o"), BD(PMB, "suc (/)"))),
                         p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kbdsuc", [exl(p, MAJs), exl(p, BODYs)], "( (/) e. _om -> %s = %s )" % (BD(PMB, "suc (/)"), BD(BODYs, "(/)")))],
                              "%s = %s" % (BD(PMB, "suc (/)"), BD(BODYs, "(/)")))], "%s = %s" % (BD(PMB, "1o"), BD(BODYs, "(/)")))
    hO = A.mem(HDM)
    hK = c.st("syl", [hO, p.st("kexbv", [], "( %s e. _om -> <. (/) , %s >. e. KEx )" % (HDM, HDM))], "<. (/) , %s >. e. KEx" % HDM)
    baK = c.st("syl3anc", [hK, sQ, one, p.st("kbaex", [], "( ( <. (/) , %s >. e. KEx /\\ %s e. _om /\\ 1o e. _om ) -> %s e. KEx )" % (HDM, Qq, BAQ))], "%s e. KEx" % BAQ)
    b0K = c.st("syl", [z0, p.st("kexbv", [], "( (/) e. _om -> <. (/) , (/) >. e. KEx )")], "<. (/) , (/) >. e. KEx")
    BIN = "( %s e. KEx /\\ <. 4o , <. %s , <. (/) , (/) >. >. >. e. KEx /\\ <. 5o , <. %s , <. (/) , (/) >. >. >. e. KEx )" % (BODYs, BAQ, BAQ)
    boK = c.st("simp1d", [c.st("syl2anc", [baK, b0K, p.st("kexbin", [], "( ( %s e. KEx /\\ <. (/) , (/) >. e. KEx ) -> %s )" % (BAQ, BIN))], BIN)], "%s e. KEx" % BODYs)
    bdNR = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [bn1, bn2], "%s = %s" % (BD(RTGm, NRm), BD(PMB, "1o"))), c.st("a1i", [b1s], "%s = %s" % (BD(PMB, "1o"), BD(BODYs, "(/)")))],
                                         "%s = %s" % (BD(RTGm, NRm), BD(BODYs, "(/)"))),
                          c.st("syl", [boK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (BODYs, BD(BODYs, "(/)"), BODYs))], "%s = %s" % (BD(BODYs, "(/)"), BODYs))], "%s = %s" % (BD(RTGm, NRm), BODYs))
    # the body's value
    xD = c.st("simpld", [xtshr_g(p, c, RTGm, f["rtK"], NRm, nrom, f["kpRT"], R0, r0, "z'", xX, "S", sS, "U", sU)], "z' e. %s" % D2)
    WX = W("S", "z'", "U")
    SXU = "( S e. %s /\\ z' e. %s /\\ U e. %s )" % (D1, D2, D3)
    sxu = c.st("3jca", [sS, xD, sU], SXU)
    v1 = c.st("syl", [sxu, p.st("kiat", [exl(p, BAQ), p.st("opex", [], "<. (/) , (/) >. e. _V")], "( %s -> %s = ( %s \" { %s } ) )" % (SXU, KI(BODYs, WX), KI(BAQ, WX), KI("<. (/) , (/) >.", WX)))],
              "%s = ( %s \" { %s } )" % (KI(BODYs, WX), KI(BAQ, WX), KI("<. (/) , (/) >.", WX)))
    v2 = c.st("syl", [sxu, p.st("kibt", [p.st("0ex", [], "(/) e. _V")], "( %s -> %s = %s )" % (SXU, KI("<. (/) , (/) >.", WX), X0))], "%s = %s" % (KI("<. (/) , (/) >.", WX), X0))
    v3 = kiba_inst(p, c, "<. (/) , %s >." % HDM, p.st("opex", [], "<. (/) , %s >. e. _V" % HDM), Qq, sQ, "1o", one, "z'", xD)
    v4 = c.st("syl", [sxu, p.st("kibt", [p.st("ovex", [], "%s e. _V" % HDM)], "( %s -> %s = ( z' ` %s ) )" % (SXU, KI("<. (/) , %s >." % HDM, WX), HDM))], "%s = ( z' ` %s )" % (KI("<. (/) , %s >." % HDM, WX), HDM))
    # z' ` HDM is the motive of E
    MOE = MOf("E")
    ME = "( %s +o %s )" % (Mm, KE("E"))
    m1 = fvmpt_at(p, c, "t'", HH, lambda x: "( %s ` ( %s +o %s ) )" % (X1, Qq, x), ME, A.mem(ME), p.st("fvex", [], "( %s ` ( %s +o %s ) ) e. _V" % (X1, Qq, ME)))
    QME = "( %s +o %s )" % (Qq, ME)
    m2 = fvmpt_at(p, c, "u'", X1, lambda x: "( z' ` ( 1o +o %s ) )" % x, QME, A.mem(QME), p.st("fvex", [], "( z' ` ( 1o +o %s ) ) e. _V" % QME))
    mo = c.st("eqtrd", [c.st("eqtrd", [m1, m2], "%s = ( z' ` ( 1o +o %s ) )" % (MOE, QME)), c.st("fveq2d", [A.eq("( 1o +o %s )" % QME, HDM)], "( z' ` ( 1o +o %s ) ) = ( z' ` %s )" % (QME, HDM))],
               "%s = ( z' ` %s )" % (MOE, HDM))
    hv = c.st("eqtr4d", [v4, mo], "%s = %s" % (KI("<. (/) , %s >." % HDM, WX), MOE))
    v5 = c.st("eqtrd", [v3, c.st("syl", [hv, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KI("<. (/) , %s >." % HDM, WX), MOE, AW(KI("<. (/) , %s >." % HDM, WX), Qq, Xo), AW(MOE, Qq, Xo)))],
                                  "%s = %s" % (AW(KI("<. (/) , %s >." % HDM, WX), Qq, Xo), AW(MOE, Qq, Xo)))], "%s = %s" % (KI(BAQ, WX), AW(MOE, Qq, Xo)))
    v6 = c.st("eqtrd", [v5, c.st("syl", [xq2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (Xo, X1, AW(MOE, Qq, Xo), AW(MOE, Qq, X1)))], "%s = %s" % (AW(MOE, Qq, Xo), AW(MOE, Qq, X1)))],
               "%s = %s" % (KI(BAQ, WX), AW(MOE, Qq, X1)))
    # X1 and ZZ agree below Q
    x1D0 = c.st("syl2anc", [xD, one, p.st("kshncl", [], "( ( z' e. %s /\\ 1o e. _om ) -> %s e. %s )" % (D2, Xo, D2))], "%s e. %s" % (Xo, D2))
    x1D = c.st("eqeltrrd", [xq2, x1D0], "%s e. %s" % (X1, D2))
    z2 = c.st("syl", [c.get(tstr(VRD2_H)), p.st("kmvgd2", [], "( %s -> %s )" % (tstr(VRD2_H), D2C))], D2C)
    zK = c.st("simpld", [z2], "%s e. %s" % (ZZ, XTl(KBA, Qq, GGp, "S", "U")))
    d = d1_at(p, c)
    zD = c.st("simpld", [xtshr_g(p, c, KBA, f["kbaK"], Qq, sQ, f["kpKBA"], GGp, d["gD"], ZZ, zK, "S", sS, "U", sU)], "%s e. %s" % (ZZ, D2))
    IFq = lambda x: "( %s ` if ( %s e. %s , %s , ( %s +o %s ) ) )" % (X1, x, Qq, x, MNF, x)

    def pq(c2):
        bQ = c2.get("b e. %s" % Qq)
        bo = elnn_l(p, c2, "b", bQ, Qq, c2.get("%s e. _om" % Qq))
        r1 = fvmpt_at(p, c2, "q'", ZZ, IFq, "b", bo, p.st("fvex", [], "%s e. _V" % IFq("b")))
        r2 = c2.st("fveq2d", [c2.st("iftrued", [bQ], "if ( b e. %s , b , ( %s +o b ) ) = b" % (Qq, MNF))], "%s = ( %s ` b )" % (IFq("b"), X1))
        return c2.st("eqcomd", [c2.st("eqtrd", [r1, r2], "( %s ` b ) = ( %s ` b )" % (ZZ, X1))], "( %s ` b ) = ( %s ` b )" % (X1, ZZ))
    aq = ral_intro(p, c, "o", "b", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (X1, o, ZZ, o), pq)
    awz = kawext_inst(p, c, Qq, sQ, ZZ, zD, MOE, c.st("a1i", [p.st("fvex", [], "%s e. _V" % MOE)], "%s e. _V" % MOE), X1, x1D, aq)
    bv = c.st("fveq1d", [c.st("fveq2d", [bdNR], "( KI ` %s ) = ( KI ` %s )" % (BD(RTGm, NRm), BODYs))], "%s = %s" % (KIl(BD(RTGm, NRm), "z'", "S", "U"), KI(BODYs, WX)))
    bv2 = c.st("eqtrd", [bv, v1], "%s = ( %s \" { %s } )" % (KIl(BD(RTGm, NRm), "z'", "S", "U"), KI(BAQ, WX), KI("<. (/) , (/) >.", WX)))
    bv3 = c.st("eqtrd", [bv2, c.st("imaeq12d", [c.st("eqtrd", [v6, awz], "%s = %s" % (KI(BAQ, WX), AW(MOE, Qq, ZZ))), c.st("sneqd", [v2], "{ %s } = { %s }" % (KI("<. (/) , (/) >.", WX), X0))],
                                               "( %s \" { %s } ) = ( %s \" { %s } )" % (KI(BAQ, WX), KI("<. (/) , (/) >.", WX), AW(MOE, Qq, ZZ), X0))],
               "%s = ( %s \" { %s } )" % (KIl(BD(RTGm, NRm), "z'", "S", "U"), AW(MOE, Qq, ZZ), X0))
    c.st("jca", [mj3, bv3], D4C)
    p.done()


if __name__ == "__main__":
    gen_kmvgd1()
    gen_kmvgd2()
    gen_kmvgd3()
    gen_kmvgd4()
    open("k43a.msrc", "w").write("\n".join(kh.L) + "\n")
