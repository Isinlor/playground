#!/usr/bin/env python3
"""Step 4c, M5 (k49, second part), ported from k34e: at a field valuation
at ` U ` and its blanking at ` KMut ` , the recursive fields of constructor
` J ` of a mutual block have rebased branch valuations, equal branch tuple
sets and equal codomain index values ( kmrecz : the hypotheses ` HB1p ` ,
` HBRp ` , ` HCODp ` of the mutual ` kmchcb ` at a parameter valuation
` Z ` ), the codomain's index count being that of the field's target
former; the result type's index arguments do not depend on the recursive
fields ( kmsrx , the hypothesis ` SRXa ` ); ` kmrpss ` : the recursive
positions are fields.  Writes k49b.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import up, KI, W, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k16a import DM as DMe
from k19a import NM, PM
from k24a import KXT
from k40a import DM, MZR as ZR
import k40c
from k40c import G3R
from k15d import KIg
from k34a import BLg, R1H, KBLIV_H, KBLIV, bl_d2
from k34b import RB, KXTRB_H, KXTRB, KCURB_H, KCURB, AGB, AGB2
from k34c import KRBBL_H, KRBBL, R1O, KRBID_H, KRBID, KRBD2_H, KRBD2
from k14b import bd_pi
from k24n import xtsh2
from k41h import Pp, Mm, NF
from k42h import NMS, dmK, NYK, BK, SPKb, Qk, NNk, ICk, TGk, TGF, FORM
from k45d import BDF
from k42c import BL, RPJ, UTt, fJ, BJ
from k42d import XTh, XTy, RBy, KIAk, HB1p, HCODp, SPKp
from k42l import HBRp, HBRb
import k42m
from k45b import pick
from k48b import cbv_all
from k49a import AGRU, NIY, muut, kut_agr
del kh.L[:]

assert all(BL(h, k) == BLg(h, k, RPJ) for (h, k) in (("h", "k"), ("r", "k")))
DMo = lambda k, o: DMe(dmK(k), o)
NMRBJ = "A. i e. %s A. o e. %s %s" % (RPJ, NYK("i"), NM(DMo("i", "o"), "Y"))
R1BJ = "A. i e. %s A. o e. %s %s" % (RPJ, NYK("i"), tsub(R1O, {"E": DMo("i", "o"), "O": "o", "N": "i", "P": RPJ}))
R1CJ = "A. i e. %s A. x e. %s %s" % (RPJ, Qk("i"), tsub(R1O, {"E": "( %s KAg x )" % BK("i"), "O": NYK("i"), "N": "i", "P": RPJ}))
NY, RP = k40c.NY, k40c.RP
assert DM("D", "J", "k") == k40c.DM("D", "J", "k")


def mspk_parts(k, Y):
    """the four parts of SPKb ( k ) with the names Y"""
    BKs, NNs = BK(k), NNk(k)
    A_ = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NNs, BKs)
    B_ = "( %s KSp %s ) = %s" % (BKs, NNs, ICk(k))
    C_ = "A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( ( %s +o %s ) +o w ) >." % (Pp, BKs, Qk(k), NYK(k), k)
    D_ = "A. o e. %s %s" % (NNs, NM("( %s KAg o )" % BKs, Y))
    assert "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (A_, B_, C_, D_) == tsub(SPKb(k), {"Y": Y})
    return BKs, (A_, B_, C_, D_)


def q_at(p, c, k, kR, tgfl, forml):
    """( H -> Q ( TGk ( k ) ) e. _om ) from k e. RPJ , TGF and FORM"""
    tg = rsp_at(p, c, "k", k, RPJ, lambda kk: "%s e. %s" % (TGk(kk), NF), tgfl, kR)
    fo = rsp_at(p, c, "e", TGk(k), NF, BDF, forml, tg)
    return c.st("simp2d", [fo], "%s e. _om" % Qk(k))


KRPSS = "%s C_ %s" % (RPJ, fJ)


def gen_kmrpss():
    p = P("kmrpss", "The recursive positions of a constructor of a mutual block are among its fields.")
    c = Ctx(p, ("D e. _V", "J e. _V"))
    v = c.st("syl", [c.st("jca", [c.get("D e. _V"), c.get("J e. _V")], "( D e. _V /\\ J e. _V )"), p.st("kmrpval", [], "( ( D e. _V /\\ J e. _V ) -> %s = { k e. %s | -. %s } )" % (RPJ, fJ, NM(DM("D", "J", "k"), "( _om \\ %s )" % NMS)))],
             "%s = { k e. %s | -. %s }" % (RPJ, fJ, NM(DM("D", "J", "k"), "( _om \\ %s )" % NMS)))
    RAB = "{ k e. %s | -. %s }" % (fJ, NM(DM("D", "J", "k"), "( _om \\ %s )" % NMS))
    c.st("eqsstrd", [v, c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (RAB, fJ))], "%s C_ %s" % (RAB, fJ))], KRPSS)
    p.done()


# ------------------------------------------------------------------ krecz
KMRECZ_H = ((("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3), (("D e. _V", "J e. %s" % Mm, "Z e. %s" % D2), ("%s e. KEx" % BJ, "%s e. _om" % fJ, KPS(BJ, fJ)), "%s e. %s" % (UTt, D3))),
           (("Y e. %s" % PM, AGRU, NIY), (G3R, SPKp, ("%s e. _om" % Pp, FORM, TGF)), (NMRBJ, R1BJ, R1CJ)))
KMRECZ = "( %s /\\ %s /\\ %s )" % (HB1p, HBRp, HCODp)


def kinmo_at(p, cx, A_, Al, nml, yl, sS, R, Rl, T1, t1l, T2, t2l, agl):
    """( cx.H -> KI(A, <S,<R,T1>>) = KI(A, <S,<R,T2>>) )"""
    AG = "A. o e. Y ( %s ` o ) = ( %s ` o )" % (T1, T2)
    HK = "( ( %s e. KEx /\\ Y e. %s /\\ %s ) /\\ ( S e. %s /\\ %s e. %s ) /\\ ( ( %s e. %s /\\ %s e. %s ) /\\ %s ) )" % (A_, PM, NM(A_, "Y"), D1, R, D2, T1, D3, T2, D3, AG)
    hk = cx.st("3jca", [cx.st("3jca", [Al, yl, nml], "( %s e. KEx /\\ Y e. %s /\\ %s )" % (A_, PM, NM(A_, "Y"))), cx.st("jca", [sS, Rl], "( S e. %s /\\ %s e. %s )" % (D1, R, D2)),
                        cx.st("jca", [cx.st("jca", [t1l, t2l], "( %s e. %s /\\ %s e. %s )" % (T1, D3, T2, D3)), agl], "( ( %s e. %s /\\ %s e. %s ) /\\ %s )" % (T1, D3, T2, D3, AG))], HK)
    return cx.st("syl", [hk, p.st("kinmo", [], "( %s -> %s = %s )" % (HK, KI(A_, W("S", R, T1)), KI(A_, W("S", R, T2))))], "%s = %s" % (KI(A_, W("S", R, T1)), KI(A_, W("S", R, T2))))


def kps_le(p, cx, E, M, N, kpsl, Nl, Ml_in_or_sub, mode):
    """( cx.H -> KPS(E, M) ) from KPS(E, N) and M C_ N (mode 'ss') or ( suc O C_ N ) given"""
    return cx.st("mpd", [kpsl, cx.st("syl", [Ml_in_or_sub, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (M, N, KPS(E, N), KPS(E, M)))], "( %s -> %s )" % (KPS(E, N), KPS(E, M)))], KPS(E, M))


def suc_ss(p, cx, o, ol_in, N, Nl):
    """( cx.H -> suc o C_ N ) from o e. N and N e. _om"""
    return cx.st("sylc", [cx.st("syl", [Nl, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (N, N))], "Ord %s" % N), ol_in, p.st("ordsucss", [], "( Ord %s -> ( %s e. %s -> suc %s C_ %s ) )" % (N, o, N, o, N))], "suc %s C_ %s" % (o, N))


def gen_kmrecz():
    p = P("kmrecz", "At a field valuation at ` U ` and its blanking at ` KMut ` , for a constructor of a mutual block, the recursive fields have rebased branch valuations, equal branch tuple sets and equal codomain index values, when their binder domains and index arguments mention only old names and are lifts over the earlier recursive positions.")
    c = Ctx(p, KMRECZ_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(KMRECZ.split()) | {"a", "b", "k", "q", "t", "v", "w", "r", "u", "x", "z", "y", "g", "o", "e", "j", "h", "i"}
    KV, HV, YV, XV, OV, QV, AO = pick(toks, 7)
    sS, sT, sU, sD, sZ, bK, fO, kpb, ut = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("Z e. %s" % D2), g("%s e. KEx" % BJ), g("%s e. _om" % fJ), g(KPS(BJ, fJ)), g("%s e. %s" % (UTt, D3))
    yl, agl, nil, jM = g("Y e. %s" % PM), g(AGRU), g(NIY), g("J e. %s" % Mm)
    AG2 = "A. o e. Y ( U ` o ) = ( %s ` o )" % UTt
    AGT = "A. o e. Y ( T ` o ) = ( %s ` o )" % UTt
    ag2 = muut(p, c, sT, sD, yl, agl, nil, AO)
    agT = cbv_all(p, c, kut_agr(p, c, sD, sT, yl, nil), "Y", lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UTt, o), "w", "o")
    rps = c.st("syl2anc", [sD, c.st("elexd", [jM], "J e. _V"), p.st("kmrpss", [], "( ( D e. _V /\\ J e. _V ) -> %s )" % KRPSS)], KRPSS)
    RFb = lambda k: "( %s e. KEx /\\ %s e. _om /\\ A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o )" % (dmK(k), NYK(k), NYK(k), dmK(k))
    g3j = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s ( %s e. KEx /\\ %s e. _om /\\ A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o )" % (RP("D", o), DM("D", o, "k"), NY(DM("D", o, "k")), NY(DM("D", o, "k")), DM("D", o, "k")), g(G3R), jM)

    def kicong(cx, eq, X, Y, A_, t):
        o1 = cx.st("opeq1d", [eq], "<. %s , %s >. = <. %s , %s >." % (X, t, Y, t))
        o2 = cx.st("opeq2d", [o1], "<. S , <. %s , %s >. >. = <. S , <. %s , %s >. >." % (X, t, Y, t))
        return cx.st("fveq2d", [o2], "%s = %s" % (KI(A_, W("S", X, t)), KI(A_, W("S", Y, t))))

    def facts(c2, c3):
        ch = [c.H, c2.H, c3.H]
        L = lambda lab, st: up(p, lab, st, ch)
        F = {}
        kR = up(p, c2.get("%s e. %s" % (KV, RPJ)), "%s e. %s" % (KV, RPJ), [c2.H, c3.H])
        kF = c3.st("sseldd", [L(rps, KRPSS), kR], "%s e. %s" % (KV, fJ))
        kO = c3.st("syl2anc", [kF, L(fO, "%s e. _om" % fJ), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KV, fJ, fJ, KV))], "%s e. _om" % KV)
        kss = c3.st("syl2anc", [c3.st("syl", [L(fO, "%s e. _om" % fJ), p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ), kF,
                                p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (fJ, KV, fJ, KV, fJ))], "%s C_ %s" % (KV, fJ))
        kpbk = kps_le(p, c3, BJ, KV, fJ, L(kpb, KPS(BJ, fJ)), None, kss, "ss")
        hX = c3.get("%s e. %s" % (HV, XTh(KV, "U")))
        hsh = xtsh2(p, c3, BJ, L(bK, "%s e. KEx" % BJ), "Z", L(sZ, "Z e. %s" % D2), KV, kO, kpbk, "U", L(sU, "U e. %s" % D3), HV, hX)
        hD = c3.st("simpld", [hsh], "%s e. %s" % (HV, D2))
        rf = rsp_at(p, c3, "k", KV, RPJ, RFb, L(g3j, "A. k e. %s %s" % (RPJ, RFb("k"))), kR)
        dk, ny = dmK(KV), NYK(KV)
        dkK, nyo = c3.st("simp1d", [rf], "%s e. KEx" % dk), c3.st("simp2d", [rf], "%s e. _om" % ny)
        kpj = c3.st("simp3d", [rf], "A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o" % (ny, dk))
        kpd = c3.st("sylib", [kpj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (dk, dk))],
                                                  "( A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> %s )" % (ny, dk, KPS(dk, ny)))], KPS(dk, ny))
        BLH = BL(HV, KV)
        blD = bl_d2(p, c3, HV, hD, KV, RPJ)
        nmrb = rsp_at(p, c3, "i", KV, RPJ, lambda i: "A. o e. %s %s" % (NYK(i), NM(DMo(i, "o"), "Y")), L(g(NMRBJ), NMRBJ), kR)
        R1Bk = lambda i: "A. o e. %s %s" % (NYK(i), tsub(R1O, {"E": DMo(i, "o"), "O": "o", "N": i, "P": RPJ}))
        r1b = rsp_at(p, c3, "i", KV, RPJ, R1Bk, L(g(R1BJ), R1BJ), kR)
        R1Ck = lambda i: "A. x e. %s %s" % (Qk(i), tsub(R1O, {"E": "( %s KAg x )" % BK(i), "O": NYK(i), "N": i, "P": RPJ}))
        r1c = rsp_at(p, c3, "i", KV, RPJ, R1Ck, L(g(R1CJ), R1CJ), kR)
        BKs, (A_, B_, C_, D_) = mspk_parts(KV, "Y")
        assert BKs == BK(KV)
        spk = rsp_at(p, c3, "k", KV, RPJ, SPKb, L(g(SPKp), SPKp), kR)
        spn = c3.st("simpld", [c3.st("simpld", [spk], "( %s /\\ %s )" % (A_, B_))], A_)
        nma = c3.st("simprd", [c3.st("simprd", [spk], "( %s /\\ %s )" % (C_, D_))], D_)
        bkK = c3.st("syl3anc", [dkK, nyo, kpd, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (dk, ny, KPS(dk, ny), BKs))], "%s e. KEx" % BKs)
        Qq, NN = Qk(KV), NNk(KV)
        sQ = q_at(p, c3, KV, kR, L(g(TGF), TGF), L(g(FORM), FORM))
        nn = c3.st("syl2anc", [L(g("%s e. _om" % Pp), "%s e. _om" % Pp), sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
        kx = c3.st("syl3anc", [bkK, nn, spn, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (BKs, NN, A_, BKs, NN, NN, BKs))],
                   "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (BKs, NN, NN, BKs))
        agK = c3.st("simprd", [kx], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, BKs))
        qnn = c3.st("syl2anc", [sQ, L(g("%s e. _om" % Pp), "%s e. _om" % Pp), p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))
        F.update(ch=ch, L=L, kO=kO, hD=hD, dk=dk, ny=ny, dkK=dkK, nyo=nyo, kpd=kpd, BLH=BLH, blD=blD, nmrb=nmrb, r1b=r1b, r1c=r1c, R1Bk=R1Bk, R1Ck=R1Ck, BKs=BKs, D_=D_, nma=nma, agK=agK, qnn=qnn)
        return F

    def per_kh(hname, BODY, prove_body):
        def pk(c2):
            def ph(c3):
                return prove_body(c3, facts(c2, c3))
            return ral_intro(p, c2, hname, HV, XTh(KV, "U"), lambda h: BODY(KV, h), ph)
        return ral_intro(p, c, "k", KV, RPJ, lambda k: "A. %s e. %s %s" % (hname, XTh(k, "U"), BODY(k, hname)), pk)

    def ag_both(c3, F):
        ch, L = F["ch"], F["L"]
        dk, ny, dkK, BLH = F["dk"], F["ny"], F["dkK"], F["BLH"]
        mK = {"E": dk, "N": ny, "R": HV, "T": "U", "Q": BLH, "V": UTt}

        def onebody(cx, chx, q, qX, base, bl, tq, tql, forward):
            """the per (o, q) equality; base is the base of q (HV or BLH)"""
            Lx = lambda lab, st: up(p, lab, st, chx)
            oN = cx.get("%s e. %s" % (OV, ny))
            nyl = up(p, F["nyo"], "%s e. _om" % ny, chx[2:])
            oo = cx.st("syl2anc", [oN, nyl, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (OV, ny, ny, OV))], "%s e. _om" % OV)
            ss = suc_ss(p, cx, OV, oN, ny, nyl)
            kpsS = kps_le(p, cx, dk, "suc %s" % OV, ny, up(p, F["kpd"], KPS(dk, ny), chx[2:]), None, ss, "ss")
            dkl = up(p, dkK, "%s e. KEx" % dk, chx[2:])
            bp = bd_pi(p, cx, dk, dkl, OV, oo, kpsS)
            DMO = DMe(dk, OV)
            assert bp["A"] == DMO
            qsh = xtsh2(p, cx, dk, dkl, base, bl, OV, oo, bp["kps"], tq, tql, q, qX)
            qD = cx.st("simpld", [qsh], "%s e. %s" % (q, D2))
            qS = cx.st("simprd", [qsh], "A. t e. _om ( %s ` ( %s +o t ) ) = ( %s ` t )" % (q, OV, base))
            nm = rsp_at(p, cx, "o", OV, ny, lambda o: NM(DMo(KV, o), "Y"), up(p, F["nmrb"], "A. o e. %s %s" % (ny, NM(DMo(KV, "o"), "Y")), chx[2:]), oN)
            r1 = rsp_at(p, cx, "o", OV, ny, lambda o: tsub(R1O, {"E": DMo(KV, o), "O": o, "N": KV, "P": RPJ}), up(p, F["r1b"], F["R1Bk"](KV), chx[2:]), oN)
            R1I = tsub(R1O, {"E": DMO, "O": OV, "N": KV, "P": RPJ})
            ri = kasm.apply(p, cx, "krbid", tinst(KRBID_H, {"G": q, "O": OV, "H": base}), tsub(KRBID, {"G": q, "O": OV, "H": base}),
                            {"%s e. %s" % (q, D2): qD, "%s e. _om" % OV: oo, "A. t e. _om ( %s ` ( %s +o t ) ) = ( %s ` t )" % (q, OV, base): qS})
            hl, bll = up(p, F["hD"], "%s e. %s" % (HV, D2), chx[2:]), up(p, F["blD"], "%s e. %s" % (BLH, D2), chx[2:])
            kol = up(p, F["kO"], "%s e. _om" % KV, chx[2:])
            utl, sUl, sSl = Lx(ut, "%s e. %s" % (UTt, D3)), Lx(sU, "U e. %s" % D3), Lx(sS, "S e. %s" % D1)
            mb = {"E": DMO, "O": OV, "N": KV, "P": RPJ, "G": q, "H": HV, "T": UTt}
            bb = kasm.apply(p, cx, "krbbl", tinst(KRBBL_H, mb), tsub(KRBBL, mb),
                            {"%s e. KEx" % DMO: bp["aK"], "%s e. _om" % OV: oo, "%s e. _om" % KV: kol, "S e. %s" % D1: sSl, "%s e. %s" % (UTt, D3): utl, "%s e. %s" % (q, D2): qD, "%s e. %s" % (HV, D2): hl, R1I: r1})
            v_bl = KI(DMO, W("S", RB(q, OV, BLH), UTt))
            v_h = KI(DMO, W("S", RB(q, OV, HV), UTt))
            if forward:
                e1 = kinmo_at(p, cx, DMO, bp["aK"], nm, Lx(yl, "Y e. %s" % PM), sSl, q, qD, "U", sUl, UTt, utl, Lx(ag2, AG2))
                e2 = cx.st("eqcomd", [kicong(cx, ri, RB(q, OV, HV), q, DMO, UTt)], "%s = %s" % (KI(DMO, W("S", q, UTt)), v_h))
                return cx.st("eqtr4d", [cx.st("eqtrd", [e1, e2], "%s = %s" % (KI(DMO, W("S", q, "U")), v_h)), bb], "%s = %s" % (KI(DMO, W("S", q, "U")), v_bl))
            f1 = cx.st("eqcomd", [kicong(cx, ri, RB(q, OV, BLH), q, DMO, UTt)], "%s = %s" % (KI(DMO, W("S", q, UTt)), v_bl))
            f2 = cx.st("eqtrd", [f1, bb], "%s = %s" % (KI(DMO, W("S", q, UTt)), v_h))
            rd = kasm.apply(p, cx, "krbd2", tinst(KRBD2_H, {"G": q, "H": HV, "O": OV}), tsub(KRBD2, {"G": q, "H": HV, "O": OV}), {"%s e. %s" % (q, D2): qD, "%s e. %s" % (HV, D2): hl, "%s e. _om" % OV: oo})
            f3 = kinmo_at(p, cx, DMO, bp["aK"], nm, Lx(yl, "Y e. %s" % PM), sSl, RB(q, OV, HV), rd, "U", sUl, UTt, utl, Lx(ag2, AG2))
            return cx.st("eqtr4d", [f2, f3], "%s = %s" % (KI(DMO, W("S", q, UTt)), KI(DMO, W("S", RB(q, OV, HV), "U"))))

        def mk(base, bl_key, tq, tql_f, forward):
            def po(c4):
                def pq(c5):
                    chx = ch + [c4.H, c5.H]
                    qX = c5.get("%s e. %s" % (QV, KXT(dk, OV, "S", base, tq)))
                    blab = up(p, F[bl_key], "%s e. %s" % (base, D2), [c3.H, c4.H, c5.H])
                    return onebody(c5, chx, QV, qX, base, blab, tq, tql_f(chx), forward)
                tgt = (lambda q: "%s = %s" % (KI(DMe(dk, OV), W("S", q, "U")), KI(DMe(dk, OV), W("S", RB(q, OV, BLH), UTt)))) if forward else \
                      (lambda q: "%s = %s" % (KI(DMe(dk, OV), W("S", q, UTt)), KI(DMe(dk, OV), W("S", RB(q, OV, HV), "U"))))
                return ral_intro(p, c4, "q", QV, KXT(dk, OV, "S", base, tq), tgt, pq)
            if forward:
                body = lambda o: "A. q e. %s %s = %s" % (KXT(dk, o, "S", HV, "U"), KI(DMe(dk, o), W("S", "q", "U")), KI(DMe(dk, o), W("S", RB("q", o, BLH), UTt)))
            else:
                body = lambda o: "A. q e. %s %s = %s" % (KXT(dk, o, "S", BLH, UTt), KI(DMe(dk, o), W("S", "q", UTt)), KI(DMe(dk, o), W("S", RB("q", o, HV), "U")))
            return ral_intro(p, c3, "o", OV, ny, body, po)
        a1 = mk(HV, "hD", "U", lambda chx: up(p, sU, "U e. %s" % D3, chx), True)
        a2 = mk(BLH, "blD", UTt, lambda chx: up(p, ut, "%s e. %s" % (UTt, D3), chx), False)
        assert tsub(AGB, mK) == "A. o e. %s A. q e. %s %s = %s" % (ny, KXT(dk, "o", "S", HV, "U"), KI(DMe(dk, "o"), W("S", "q", "U")), KI(DMe(dk, "o"), W("S", RB("q", "o", BLH), UTt)))
        assert tsub(AGB2, mK) == "A. o e. %s A. q e. %s %s = %s" % (ny, KXT(dk, "o", "S", BLH, UTt), KI(DMe(dk, "o"), W("S", "q", UTt)), KI(DMe(dk, "o"), W("S", RB("q", "o", HV), "U")))
        return mK, a1, a2

    def base_f(c3, F, mK):
        L = F["L"]
        return {"S e. %s" % D1: L(sS, "S e. %s" % D1), "%s e. %s" % (HV, D2): F["hD"], "U e. %s" % D3: L(sU, "U e. %s" % D3), "%s e. %s" % (F["BLH"], D2): F["blD"],
                "%s e. %s" % (UTt, D3): L(ut, "%s e. %s" % (UTt, D3)), "%s e. KEx" % F["dk"]: F["dkK"], "%s e. _om" % F["ny"]: F["nyo"], KPS(F["dk"], F["ny"]): F["kpd"]}

    BODY1 = lambda k, h: "A. y' e. %s %s e. %s" % (XTy(k, h), RBy(k, "y'", h), KXT(dmK(k), NYK(k), "S", BL(h, k), UTt))

    def pb1(c3, F):
        mK, a1, a2 = ag_both(c3, F)
        fx = base_f(c3, F, mK)
        fx[tsub(AGB, mK)] = a1
        xr = kasm.apply(p, c3, "kxtrb", tinst(KXTRB_H, mK), tsub(KXTRB, mK), fx)
        Bb = lambda y: "%s e. %s" % (RB(y, F["ny"], F["BLH"]), KXT(F["dk"], F["ny"], "S", F["BLH"], UTt))
        cb = p.st("cbvralvw", [p.st("!cong", [], "( y = y' -> ( %s <-> %s ) )" % (Bb("y"), Bb("y'")))], "( %s <-> A. y' e. %s %s )" % (tsub(KXTRB, mK), XTy(KV, HV), Bb("y'")))
        return c3.st("sylib", [xr, cb], BODY1(KV, HV))
    hb1 = per_kh("h", BODY1, pb1)
    assert HB1p == "A. k e. %s A. h e. %s %s" % (RPJ, XTh("k", "U"), BODY1("k", "h"))

    BODYR = lambda k, r: HBRb(k, r)

    def pbr(c3, F):
        mK, a1, a2 = ag_both(c3, F)
        fx = base_f(c3, F, mK)
        fx[tsub(AGB, mK)] = a1
        fx[tsub(AGB2, mK)] = a2
        r = kasm.apply(p, c3, "kcurb", tinst(KCURB_H, mK), tsub(KCURB, mK), fx)
        assert tsub(KCURB, mK) == BODYR(KV, HV)
        return r
    hbr = per_kh("r", BODYR, pbr)
    assert HBRp == "A. k e. %s A. r e. %s %s" % (RPJ, XTh("k", "U"), BODYR("k", "r"))

    BODYC = lambda k, h: "A. y' e. %s A. x e. %s %s = %s" % (XTy(k, h), Qk(k), KIAk(k, "x", "y'", "T"), KIAk(k, "x", RBy(k, "y'", h), UTt))

    def pcod(c3, F):
        ch, L = F["ch"], F["L"]
        dk, ny, BLH, BKs = F["dk"], F["ny"], F["BLH"], F["BKs"]

        def py(c4):
            def px(c5):
                chx = ch + [c4.H, c5.H]
                Lx = lambda lab, st: up(p, lab, st, chx)
                Lf = lambda lab, st: up(p, lab, st, [c3.H, c4.H, c5.H])
                yX = up(p, c4.get("%s e. %s" % (YV, XTy(KV, HV))), "%s e. %s" % (YV, XTy(KV, HV)), [c4.H, c5.H])
                Qq, NN = Qk(KV), NNk(KV)
                xQ = c5.get("%s e. %s" % (XV, Qq))
                ysh = xtsh2(p, c5, dk, Lf(F["dkK"], "%s e. KEx" % dk), HV, Lf(F["hD"], "%s e. %s" % (HV, D2)), ny, Lf(F["nyo"], "%s e. _om" % ny), Lf(F["kpd"], KPS(dk, ny)), "U", Lx(sU, "U e. %s" % D3), YV, yX)
                yD = c5.st("simpld", [ysh], "%s e. %s" % (YV, D2))
                yS = c5.st("simprd", [ysh], "A. t e. _om ( %s ` ( %s +o t ) ) = ( %s ` t )" % (YV, ny, HV))
                xN = c5.st("sseldd", [Lf(F["qnn"], "%s C_ %s" % (Qq, NN)), xQ], "%s e. %s" % (XV, NN))
                ARG = "( %s KAg %s )" % (BKs, XV)
                aK = rsp_at(p, c5, "o", XV, NN, lambda o: "( %s KAg %s ) e. KEx" % (BKs, o), Lf(F["agK"], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, BKs)), xN)
                nm = rsp_at(p, c5, "o", XV, NN, lambda o: NM("( %s KAg %s )" % (BKs, o), "Y"), Lf(F["nma"], F["D_"]), xN)
                r1 = rsp_at(p, c5, "x", XV, Qq, lambda x: tsub(R1O, {"E": "( %s KAg %s )" % (BKs, x), "O": ny, "N": KV, "P": RPJ}), Lf(F["r1c"], F["R1Ck"](KV)), xQ)
                R1I = tsub(R1O, {"E": ARG, "O": ny, "N": KV, "P": RPJ})
                ri = kasm.apply(p, c5, "krbid", tinst(KRBID_H, {"G": YV, "O": ny, "H": HV}), tsub(KRBID, {"G": YV, "O": ny, "H": HV}), {"%s e. %s" % (YV, D2): yD, "%s e. _om" % ny: Lf(F["nyo"], "%s e. _om" % ny), "A. t e. _om ( %s ` ( %s +o t ) ) = ( %s ` t )" % (YV, ny, HV): yS})
                g1 = c5.st("eqcomd", [kicong(c5, ri, RB(YV, ny, HV), YV, ARG, "T")], "%s = %s" % (KI(ARG, W("S", YV, "T")), KI(ARG, W("S", RB(YV, ny, HV), "T"))))
                mb = {"E": ARG, "O": ny, "N": KV, "P": RPJ, "G": YV, "H": HV, "T": "T"}
                bb = kasm.apply(p, c5, "krbbl", tinst(KRBBL_H, mb), tsub(KRBBL, mb),
                                {"%s e. KEx" % ARG: aK, "%s e. _om" % ny: Lf(F["nyo"], "%s e. _om" % ny), "%s e. _om" % KV: Lf(F["kO"], "%s e. _om" % KV), "S e. %s" % D1: Lx(sS, "S e. %s" % D1),
                                 "T e. %s" % D3: Lx(sT, "T e. %s" % D3), "%s e. %s" % (YV, D2): yD, "%s e. %s" % (HV, D2): Lf(F["hD"], "%s e. %s" % (HV, D2)), R1I: r1})
                g2 = c5.st("eqtr4d", [g1, bb], "%s = %s" % (KI(ARG, W("S", YV, "T")), KI(ARG, W("S", RB(YV, ny, BLH), "T"))))
                rd = kasm.apply(p, c5, "krbd2", tinst(KRBD2_H, {"G": YV, "H": BLH, "O": ny}), tsub(KRBD2, {"G": YV, "H": BLH, "O": ny}),
                                {"%s e. %s" % (YV, D2): yD, "%s e. %s" % (BLH, D2): Lf(F["blD"], "%s e. %s" % (BLH, D2)), "%s e. _om" % ny: Lf(F["nyo"], "%s e. _om" % ny)})
                g3 = kinmo_at(p, c5, ARG, aK, nm, Lx(yl, "Y e. %s" % PM), Lx(sS, "S e. %s" % D1), RB(YV, ny, BLH), rd, "T", Lx(sT, "T e. %s" % D3), UTt, Lx(ut, "%s e. %s" % (UTt, D3)), Lx(agT, AGT))
                return c5.st("eqtrd", [g2, g3], "%s = %s" % (KIAk(KV, XV, YV, "T"), KIAk(KV, XV, RBy(KV, YV, HV), UTt)))
            return ral_intro(p, c4, "x", XV, Qk(KV), lambda x: "%s = %s" % (KIAk(KV, x, YV, "T"), KIAk(KV, x, RBy(KV, YV, HV), UTt)), px)
        return ral_intro(p, c3, "y'", YV, XTy(KV, HV), lambda y: "A. x e. %s %s = %s" % (Qk(KV), KIAk(KV, "x", y, "T"), KIAk(KV, "x", RBy(KV, y, HV), UTt)), py)
    hcod = per_kh("h", BODYC, pcod)
    assert HCODp == "A. k e. %s A. h e. %s %s" % (RPJ, XTh("k", "U"), BODYC("k", "h"))
    c.st("3jca", [hb1, hbr, hcod], KMRECZ)
    p.done()



# ------------------------------------------------------------------ ksrx
from k15b import R0
Bj, PF, CJ, XTC, SRXb, SRXa, SPJ, Qq, NN = k42m.Bj, k42m.PF, k42m.CJ, k42m.XTC, k42m.SRXb, k42m.SRXa, k42m.SPJ, k42m.Qq, k42m.NN
R1DJ = "A. i e. %s %s" % (Qq, R1H("( %s KAg i )" % Bj, fJ, RPJ))
SPNJ = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, Bj)
KMSRX_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3), (("%s e. KEx" % CJ, "%s e. _om" % PF, KPS(CJ, PF)), ("%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. _om" % fJ)), (SPNJ, R1DJ))


def gen_kmsrx():
    p = P("kmsrx", "The index arguments of the result type of a constructor of a mutual block do not depend on the recursive fields, when they are lifts over each recursive position.")
    c = Ctx(p, KMSRX_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(SRXa.split()) | {"a", "b", "k", "q", "t", "v", "w", "r", "u", "x", "z", "y", "g", "o", "e", "j", "h", "i"}
    XV, IV = pick(toks, 2)
    sS, sT, sU, cK, pfo, kpc = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("%s e. KEx" % CJ), g("%s e. _om" % PF), g(KPS(CJ, PF))
    sP, sQ, fO = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % fJ)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    bK = c.st("syl3anc", [cK, pfo, kpc, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CJ, PF, KPS(CJ, PF), Bj))], "%s e. KEx" % Bj)
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    kx = c.st("syl3anc", [bK, nn, g(SPNJ), p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (Bj, NN, SPNJ, Bj, NN, NN, Bj))],
              "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (Bj, NN, NN, Bj))
    agK = c.st("simprd", [kx], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, Bj))
    qnn = c.st("syl2anc", [sQ, sP, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))

    def px(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        xX = c2.get("%s e. %s" % (XV, XTC))
        xsh = xtsh2(p, c2, CJ, L2(cK, "%s e. KEx" % CJ), R0, L2(r0, "%s e. %s" % (R0, D2)), PF, L2(pfo, "%s e. _om" % PF), L2(kpc, KPS(CJ, PF)), "U", L2(sU, "U e. %s" % D3), XV, xX)
        xD = c2.st("simpld", [xsh], "%s e. %s" % (XV, D2))

        def pi(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, st: up(p, lab, st, ch3)
            iQ = c3.get("%s e. %s" % (IV, Qq))
            iN = c3.st("sseldd", [L3(qnn, "%s C_ %s" % (Qq, NN)), iQ], "%s e. %s" % (IV, NN))
            ARG = "( %s KAg %s )" % (Bj, IV)
            aK = rsp_at(p, c3, "o", IV, NN, lambda o: "( %s KAg %s ) e. KEx" % (Bj, o), L3(agK, "A. o e. %s ( %s KAg o ) e. KEx" % (NN, Bj)), iN)
            r1 = rsp_at(p, c3, "i", IV, Qq, lambda i: R1H("( %s KAg %s )" % (Bj, i), fJ, RPJ), L3(g(R1DJ), R1DJ), iQ)
            mb = {"E": ARG, "N": fJ, "P": RPJ, "G": XV, "T": "T"}
            bl = kasm.apply(p, c3, "kbliv", tinst(KBLIV_H, mb), tsub(KBLIV, mb),
                            {"%s e. KEx" % ARG: aK, "%s e. _om" % fJ: L3(fO, "%s e. _om" % fJ), "S e. %s" % D1: L3(sS, "S e. %s" % D1), "%s e. %s" % (XV, D2): up(p, xD, "%s e. %s" % (XV, D2), [c2.H, c3.H]),
                             "T e. %s" % D3: L3(sT, "T e. %s" % D3), R1H(ARG, fJ, RPJ): r1})
            assert BLg(XV, fJ, RPJ) == ZR("D", "J", XV)
            return c3.st("eqcomd", [bl], "%s = %s" % (KIg(ARG, XV, "T"), KIg(ARG, ZR("D", "J", XV), "T")))
        return ral_intro(p, c2, "i", IV, Qq, lambda i: "%s = %s" % (KIg("( %s KAg %s )" % (Bj, i), XV, "T"), KIg("( %s KAg %s )" % (Bj, i), ZR("D", "J", XV), "T")), pi)
    ral_intro(p, c, "x", XV, XTC, SRXb, px)
    p.done()


if __name__ == "__main__":
    gen_kmrpss()
    gen_kmrecz()
    gen_kmsrx()
    open("k49b.msrc", "w").write("\n".join(kh.L) + "\n")
