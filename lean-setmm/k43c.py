#!/usr/bin/env python3
"""Step 4c, M4 (k43, third part): the value of a constant of a mutual block
applied to the parameters and further arguments ( kmvapp , 4a's kvapp at the
mutual block's universe levels); at a valuation reached through the binders
of the recursor type of former ` E ` : the type former's value and its body,
and the indices in the index telescope at the constant values ` T `
( kmvrbfi ); the major premise in the body of former ` E ` 's value at the
indices ( kmvrbx0 ); with small elimination, the motive of ` E ` applied to
the indices and the major premise lies in ` 1o ` ( kmvrbimx , from k16d's
kvrpt_imx; the motive's type lives over the ` E ` motives bound before it,
so the indices are first carried into its lifted index telescope with
` kxtliftb ` ).  Writes k43c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, FD, W, KI, KPS, up, rw
from k13c import AW, ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, LIFT, RC, PARt, exl
from k16c import XTl, KIl
import k16d
from k16d import nnacl_l, xtshr_g, fvmpt_at, elnn_l, conj_build_l, CUl, ral2_inst
from k40a import MFI, MVI, mpr
from k40f import KFIBFD_H
from k40b import UTD3
from k40c import G3, G3R
from k41h import Pp, NF, Mm, USp
from k41e import KMIDX_H, kmidx_out, As, Qq, Is, NN, KBA, LA, LM, ICs, KB, QNM, MAJs, QE, MAJ2s, VLs, SVL, MTp, NFM
from k41g import MTF, MTk
from k42h import AGR, UIV
import k43a
import k43b
from k43b import (KMVRBPT_H, ctx_facts, g3_from_gc, GC, NMA, SG, PR, PZ, ZZ, X1, HH, X0, GGp, MOE, IMG, TB, CYf, CYZ, COw)
from karith import Arith

Dq = mpr("D")
LG = Dq["LG"]
assert VLs == "if ( %s = (/) , <. (/) , (/) >. , <. 4o , (/) >. )" % LG
MNF = "( %s +o %s )" % (Mm, NF)
KE = k43a.KE("E")

# ------------------------------------------------------------------ kmvapp: k16d's kvapp at the mutual block's levels
_src = open(k16d.__file__).read()
_A = _src[_src.index("SGp = "):_src.index("def kawext_inst(")]
_B = _src[_src.index('NPN = "( P +o N )"'):_src.index("# ------------------------------------------------------------------ kspsuc2")]
_A = _A.replace('p.st("kexus"', 'p.st("kmexus"')
assert _A.count('p.st("kmexus"') == 2 and _B.count('P("kvapp", ') == 1
_B = _B.replace('P("kvapp", "The value of a constant applied', 'P("kmvapp", "The value of a constant of a mutual block applied')
_NS = dict(k16d.__dict__)
_NS["USp"] = USp
exec(compile(_A + _B, "k16d-kvapp", "exec"), _NS)
assert _NS["UL"] == "( ( KLv ` _om ) ^m _om )"
KMVAPP_H = _NS["KVAPP_H"]
gen_kmvapp = _NS["gen_kvapp"]
assert "kmvapp" in _B

FIB = MFI("D", SG, "T", "E")
FVz = lambda z: "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PR, CYf(z), CYf(z))
assert FIB == "( z e. %s |-> %s )" % (D2, FVz("z"))
IFIb = FVz(ZZ)
CUSb = CUl(As, NN, FIB, R0, SG, "T")
VALm = "( ( U ` %s ) ` %s ) = %s" % (Is, SG, CUSb)
ZT = "%s e. %s" % (ZZ, XTl(As, NN, R0, SG, "T"))
FIC = "( %s e. %s /\\ %s /\\ %s )" % (FIB, FD, VALm, ZT)
X0C = "%s e. ( %s i^i LW )" % (X0, IFIb)
KO = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % kmidx_out()


def kmidx_facts(p, c):
    O1, O2, O3, O4, O5 = kmidx_out()
    ki = kasm.apply(p, c, "kmidx", KMIDX_H, KO, {})
    o123, o45 = c.st("simpld", [ki], "( %s /\\ %s /\\ %s )" % (O1, O2, O3)), c.st("simprd", [ki], "( %s /\\ %s )" % (O4, O5))
    o2, o3, o5 = c.st("simp2d", [o123], O2), c.st("simp3d", [o123], O3), c.st("simprd", [o45], O5)
    return dict(kbaK=c.st("simp1d", [o2], "%s e. KEx" % KBA), kpKBA=c.st("simp2d", [o2], KPS(KBA, Qq)),
                laK=c.st("simp1d", [o3], "%s e. KEx" % LA), kpLA=c.st("simp2d", [o3], KPS(LA, Qq)),
                pi2K=c.st("simp3d", [o5], "<. 5o , <. %s , %s >. >. e. KEx" % (MAJ2s, SVL)))


def kmvapp_at(p, c, R, Rl, K, Kl, a1l, a2l, OUTt, lab):
    """( c.H -> KIl(OUTt, R, s, U) = ( FIB ` ZZ ) ) ; lab: the labels of kmvrbfi's conjuncts and the context's"""
    g = c.get
    Ht = (("s e. %s" % D1, "U e. %s" % D3, "T e. %s" % D3),
          (VALm, ("%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. KEx" % As), (KPS(As, NN), "%s e. %s" % (FIB, FD), ZT)),
          (("%s e. %s" % (R, D2), "%s e. _om" % K), ("A. o e. %s ( %s ` o ) = ( %s ` o )" % (Qq, R, ZZ), "A. o e. %s ( %s ` ( %s +o o ) ) = ( %s ` ( %s +o o ) )" % (Pp, R, K, ZZ, Qq))))
    hl = conj_build_l(p, c, Ht, [g("s e. %s" % D1), g("U e. %s" % D3), g("T e. %s" % D3), lab["vm"], g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. KEx" % As), g(KPS(As, NN)), lab["fiD"], lab["zT"], Rl, Kl, a1l, a2l])
    return c.st("syl", [hl, p.st("kmvapp", [], "( %s -> %s = ( %s ` %s ) )" % (tstr(Ht), KIl(OUTt, R, "s", "U"), FIB, ZZ))], "%s = ( %s ` %s )" % (KIl(OUTt, R, "s", "U"), FIB, ZZ))


def fi_facts(p, c):
    fi = kasm.apply(p, c, "kmvrbfi", KMVRBPT_H, FIC, {})
    return dict(fiD=c.st("simp1d", [fi], "%s e. %s" % (FIB, FD)), vm=c.st("simp2d", [fi], VALm), zT=c.st("simp3d", [fi], ZT))


def gen_kmvrbfi():
    p = P("kmvrbfi", "At a valuation reached through the binders of the recursor type of former ` E ` of a mutual block: the body of "
          "the type former's value is a function to ` LW ` , the type former's value at the levels, and the indices with the "
          "parameters reached through the index telescope at the constant values ` T ` .")
    c = Ctx(p, KMVRBPT_H)
    g = c.get
    f = ctx_facts(p, c)
    sgd, sT, sU, sD = f["sgd"], g("T e. %s" % D3), f["sU"], g("D e. _V")
    g3 = g3_from_gc(p, c, g(GC))
    KFH = tinst(KFIBFD_H, {"S": SG})
    fiD = kasm.apply(p, c, "kmfibfd", KFH, "%s e. %s" % (FIB, FD), {"%s e. %s" % (SG, D1): sgd, G3: g3})
    eN = g("E e. %s" % NF)
    ui = rsp_at(p, c, "e", "E", NF, lambda e: "( U ` ( 1st ` ( ( 1st ` D ) ` %s ) ) ) = ( KMvi ` <. D , <. T , %s >. >. )" % (e, e), g(UIV), eN)
    assert UIV == "A. e e. %s ( U ` ( 1st ` ( ( 1st ` D ) ` e ) ) ) = ( KMvi ` <. D , <. T , e >. >. )" % NF and Is == "( 1st ` ( ( 1st ` D ) ` E ) )"
    VIE = MVI("D", "T", "E")
    vi1 = c.st("fveq1d", [ui], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (Is, SG, VIE, SG))
    vi2 = kasm.apply(p, c, "kmvibs", ("%s e. %s" % (SG, D1), "D e. _V", ("T e. _V", "E e. _V")), "( %s ` %s ) = %s" % (VIE, SG, CUSb),
                     {"%s e. %s" % (SG, D1): sgd, "T e. _V": c.st("elexd", [sT], "T e. _V"), "E e. _V": c.st("elexd", [g("E e. _om")], "E e. _V")})
    vm = c.st("eqtrd", [vi1, vi2], VALm)
    r0, nn = f["r0"], f["nn"]
    sA, kpA = g("%s e. KEx" % As), g(KPS(As, NN))
    NMH = "( ( ( %s e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) )" % (SG, D1, R0, D2, D3, D3, As, NN, KPS(As, NN), AGR, NMA)
    nmh = c.st("jca", [c.st("jca", [c.st("jca", [sgd, r0], "( %s e. %s /\\ %s e. %s )" % (SG, D1, R0, D2)), c.st("jca", [sT, sU], "( T e. %s /\\ U e. %s )" % (D3, D3))], "( ( %s e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (SG, D1, R0, D2, D3, D3)),
                       c.st("jca", [c.st("3jca", [sA, nn, kpA], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, NN, KPS(As, NN))), c.st("3jca", [g("Y e. ~P _om"), g(AGR), g(NMA)], "( Y e. ~P _om /\\ %s /\\ %s )" % (AGR, NMA))],
                             "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) )" % (As, NN, KPS(As, NN), AGR, NMA))], NMH)
    xnm = c.st("syl", [nmh, p.st("kxtnm", [], "( %s -> %s = %s )" % (NMH, XTl(As, NN, R0, SG, "T"), XTl(As, NN, R0, SG, "U")))], "%s = %s" % (XTl(As, NN, R0, SG, "T"), XTl(As, NN, R0, SG, "U")))
    zT = c.st("eleqtrrd", [f["zA"], xnm], ZT)
    c.st("3jca", [fiD, vm, zT], FIC)
    p.done()


IFq = lambda x: "( %s ` if ( %s e. %s , %s , ( %s +o %s ) ) )" % (X1, x, Qq, x, MNF, x)


def zz_at_par(p, c2, A, c_):
    """( c2.H -> ( ZZ ` ( Qq +o c_ ) ) = ( X1 ` ( MNF +o ( Qq +o c_ ) ) ) ) ; A: Arith with Qq, Mm, NF, c_"""
    QC = "( %s +o %s )" % (Qq, c_)
    qb = A.mem(QC)
    q1 = fvmpt_at(p, c2, "q'", ZZ, IFq, QC, qb, p.st("fvex", [], "%s e. _V" % IFq(QC)))
    sQ2 = A.labs[Qq]
    nq = c2.st("mpbid", [A.le(Qq, QC),
                         c2.st("syl2anc", [c2.st("syl", [sQ2, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Qq, Qq))], "%s e. On" % Qq), c2.st("syl", [qb, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (QC, QC))], "%s e. On" % QC),
                                           p.st("ontri1", [], "( ( %s e. On /\\ %s e. On ) -> ( %s C_ %s <-> -. %s e. %s ) )" % (Qq, QC, Qq, QC, QC, Qq))], "( %s C_ %s <-> -. %s e. %s )" % (Qq, QC, QC, Qq))],
               "-. %s e. %s" % (QC, Qq))
    MQC = "( %s +o %s )" % (MNF, QC)
    q2 = c2.st("fveq2d", [c2.st("iffalsed", [nq], "if ( %s e. %s , %s , %s ) = %s" % (QC, Qq, QC, MQC, MQC))], "%s = ( %s ` %s )" % (IFq(QC), X1, MQC))
    return c2.st("eqtrd", [q1, q2], "( %s ` %s ) = ( %s ` %s )" % (ZZ, QC, X1, MQC))


def gen_kmvrbx0():
    p = P("kmvrbx0", "At a valuation reached through the binders of the recursor type of former ` E ` of a mutual block, the major "
          "premise lies in the body of the type former's value at the indices and the parameters.")
    c = Ctx(p, KMVRBPT_H)
    g = c.get
    f = ctx_facts(p, c)
    mf = kmidx_facts(p, c)
    fl = fi_facts(p, c)
    sQ, sM, sN, sS, sU = f["sQ"], f["sM"], f["sN"], f["sS"], f["sU"]
    x1D = c.st("simpld", [xtshr_g(p, c, LA, mf["laK"], Qq, sQ, mf["kpLA"], HH, f["hD"], X1, f["x1L"], "s", sS, "U", sU)], "%s e. %s" % (X1, D2))
    A0 = Arith(p, c, {Qq: sQ, Mm: sM, NF: sN})
    qnm = A0.mem(QNM)

    def pq(c2):
        bQ = c2.get("c e. %s" % Qq)
        bo = elnn_l(p, c2, "c", bQ, Qq, up(p, sQ, "%s e. _om" % Qq, [c.H, c2.H]))
        q1 = fvmpt_at(p, c2, "q'", ZZ, IFq, "c", bo, p.st("fvex", [], "%s e. _V" % IFq("c")))
        q2 = c2.st("fveq2d", [c2.st("iftrued", [bQ], "if ( c e. %s , c , ( %s +o c ) ) = c" % (Qq, MNF))], "%s = ( %s ` c )" % (IFq("c"), X1))
        return c2.st("eqcomd", [c2.st("eqtrd", [q1, q2], "( %s ` c ) = ( %s ` c )" % (ZZ, X1))], "( %s ` c ) = ( %s ` c )" % (X1, ZZ))
    aq = ral_intro(p, c, "o", "c", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (X1, o, ZZ, o), pq)

    def pp_(c2):
        ch = [c.H, c2.H]
        bP = c2.get("c e. %s" % Pp)
        bo = elnn_l(p, c2, "c", bP, Pp, up(p, g("%s e. _om" % Pp), "%s e. _om" % Pp, ch))
        A = Arith(p, c2, {Qq: up(p, sQ, "%s e. _om" % Qq, ch), Mm: up(p, sM, "%s e. _om" % Mm, ch), NF: up(p, sN, "%s e. _om" % NF, ch), "c": bo})
        zq = zz_at_par(p, c2, A, "c")
        MQC = "( %s +o ( %s +o c ) )" % (MNF, Qq)
        l1 = c2.st("fveq2d", [A.eq("( %s +o c )" % QNM, MQC)], "( %s ` ( %s +o c ) ) = ( %s ` %s )" % (X1, QNM, X1, MQC))
        return c2.st("eqtr4d", [l1, zq], "( %s ` ( %s +o c ) ) = ( %s ` ( %s +o c ) )" % (X1, QNM, ZZ, Qq))
    ap = ral_intro(p, c, "o", "c", Pp, lambda o: "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (X1, QNM, o, ZZ, Qq, o), pp_)
    mjv = kmvapp_at(p, c, X1, x1D, QNM, qnm, aq, ap, MAJs, fl)
    fiz = fvmpt_at(p, c, "z", FIB, FVz, ZZ, f["zD"],
                   p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % CYZ), p.st("rabex", [p.st("fvex", [], "%s e. _V" % COw)], "%s e. _V" % CYZ)], "%s e. _V" % IFIb), dom=D2)
    d4 = kasm.apply(p, c, "kmvgd4", k43b.VRDb_H, TB(k43a.D4C), {})
    x0m = c.st("simpld", [d4], "%s e. ( %s i^i LW )" % (X0, KIl(MAJs, X1, "s", "U")))
    x0I = c.st("eleqtrd", [c.st("elin1d", [x0m], "%s e. %s" % (X0, KIl(MAJs, X1, "s", "U"))), c.st("eqtrd", [mjv, fiz], "%s = %s" % (KIl(MAJs, X1, "s", "U"), IFIb))], "%s e. %s" % (X0, IFIb))
    c.st("elind", [x0I, c.st("elin2d", [x0m], "%s e. LW" % X0)], X0C)
    p.done()


# ------------------------------------------------------------------ kmvrbimx
SHEy = "( y0 e. _om |-> ( %s ` ( suc ( %s +o %s ) +o y0 ) ) )" % (HH, Mm, KE)
SHEw = TB(k43a.SHW("( %s +o %s )" % (Mm, KE)))
assert SHEw == "( w e. _om |-> ( %s ` ( suc ( %s +o %s ) +o w ) ) )" % (HH, Mm, KE)
PI2 = "<. 5o , <. %s , %s >. >." % (MAJ2s, SVL)
assert MTp == RC(LM, Qq, PI2) and MTk("E") == MTp
MAPq = lambda q: "( v e. _om |-> ( %s ` if ( v e. %s , v , ( E +o v ) ) ) )" % (q, Qq)
XTL = XTl(LM, Qq, SHEy, "s", "U")
IMX = IMG(X0)
KIMX_H = (KMVRBPT_H, "%s = (/)" % LG)


def gen_kmvrbimx():
    p = P("kmvrbimx", "At a valuation reached through the binders of the recursor type of former ` E ` of a mutual block with small "
          "elimination, the motive of ` E ` applied to the indices and the major premise lies in ` 1o ` .")
    c = Ctx(p, KIMX_H)
    g = c.get
    assert "q0" not in c.H.split()
    f = ctx_facts(p, c)
    mf = kmidx_facts(p, c)
    fl = fi_facts(p, c)
    sQ, sM, sN, sS, sU, sP = f["sQ"], f["sM"], f["sN"], f["sS"], f["sU"], f["sP"]
    eN, sE = g("E e. %s" % NF), g("E e. _om")
    x0 = kasm.apply(p, c, "kmvrbx0", KMVRBPT_H, X0C, {})
    fiz = fvmpt_at(p, c, "z", FIB, FVz, ZZ, f["zD"],
                   p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % CYZ), p.st("rabex", [p.st("fvex", [], "%s e. _V" % COw)], "%s e. _V" % CYZ)], "%s e. _V" % IFIb), dom=D2)
    # the lifted index telescope of E's motive type
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    O3m = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LM, KPS(LM, Qq), Qq, DM(LM, "k"), LIFT(DM(KBA, "k"), "E", "( (/) +o k )"), BD(LM, Qq), LIFT(BD(KBA, Qq), "E", "( (/) +o %s )" % Qq))
    o3m = c.st("syl2anc", [c.st("3jca", [mf["kbaK"], sQ, mf["kpKBA"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (KBA, Qq, KPS(KBA, Qq))), c.st("jca", [sE, z0], "( E e. _om /\\ (/) e. _om )"),
                           p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( E e. _om /\\ (/) e. _om ) ) -> %s )" % (KBA, Qq, KPS(KBA, Qq), O3m))], O3m)
    lmK, kpLM = c.st("simp1d", [o3m], "%s e. KEx" % LM), c.st("simp2d", [o3m], KPS(LM, Qq))
    # the motive of E in its type, at the valuation SHEy
    MOCE = TB(k43a.MOC("E"))
    moc = rsp_at(p, c, "e", "E", NF, lambda e: TB(k43a.MOC(e)), f["alle"], eN)
    keN = c.st("syl2anc", [sN, eN, p.st("ksbreg", [], "( ( %s e. _om /\\ E e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = E ) )" % (NF, NF, KE, NF, NF, KE))], "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = E )" % (KE, NF, NF, KE))
    keO = elnn_l(p, c, KE, c.st("simpld", [keN], "%s e. %s" % (KE, NF)), NF, sN)
    mtv = fvmpt_at(p, c, "c'", MTF, MTk, "E", sE, p.st("fvex", [], "%s e. _V" % MTp))
    m1, M1 = rw(p, c, moc, MOCE, mtv, "( %s ` E )" % MTF, MTp)
    shq = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = y0 -> ( %s ` ( suc ( %s +o %s ) +o w ) ) = ( %s ` ( suc ( %s +o %s ) +o y0 ) ) )" % (HH, Mm, KE, HH, Mm, KE))], "%s = %s" % (SHEw, SHEy))], "%s = %s" % (SHEw, SHEy))
    m2, M2 = rw(p, c, m1, M1, shq, SHEw, SHEy)
    assert M2 == "%s e. ( %s i^i LW )" % (MOE, KIl(MTp, SHEy, "s", "U")), M2[:300]
    A0 = Arith(p, c, {Qq: sQ, Mm: sM, NF: sN, KE: keO, "E": sE})
    smk = A0.mem("suc ( %s +o %s )" % (Mm, KE))
    sheD = c.st("syl2anc", [f["hD"], smk, p.st("kshncl", [], "( ( %s e. %s /\\ suc ( %s +o %s ) e. _om ) -> %s e. %s )" % (HH, D2, Mm, KE, SHEy.replace("y0", "w"), D2))], "%s e. %s" % (SHEy.replace("y0", "w"), D2))
    sheD2 = c.st("eqeltrrd", [shq, sheD], "%s e. %s" % (SHEy, D2))
    # PARt ( SHEy , E ) = GGp , proved in a context free of w
    cw = Ctx(p, ("%s e. _om" % NF, "%s e. _om" % Mm, "E e. %s" % NF))
    cw2 = Ctx(p, (cw.t, "w e. _om"))
    wN, wM, wE, ww = cw2.get("%s e. _om" % NF), cw2.get("%s e. _om" % Mm), cw2.get("E e. %s" % NF), cw2.get("w e. _om")
    wke = cw2.st("syl2anc", [wN, wE, p.st("ksbreg", [], "( ( %s e. _om /\\ E e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = E ) )" % (NF, NF, KE, NF, NF, KE))], "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = E )" % (KE, NF, NF, KE))
    wkO = elnn_l(p, cw2, KE, cw2.st("simpld", [wke], "%s e. %s" % (KE, NF)), NF, wN)
    wEo = elnn_l(p, cw2, "E", wE, NF, wN)
    Aw = Arith(p, cw2, {Mm: wM, NF: wN, KE: wkO, "E": wEo, "w": ww})
    EW = "( E +o w )"
    s1 = fvmpt_at(p, cw2, "y0", SHEy, lambda x: "( %s ` ( suc ( %s +o %s ) +o %s ) )" % (HH, Mm, KE, x), EW, Aw.mem(EW), p.st("fvex", [], "( %s ` ( suc ( %s +o %s ) +o %s ) ) e. _V" % (HH, Mm, KE, EW)))
    inv = cw2.st("syl2anc", [wN, wE, p.st("ksbinvg", [], "( ( %s e. _om /\\ E e. %s ) -> ( suc E +o %s ) = %s )" % (NF, NF, KE, NF))], "( suc E +o %s ) = %s" % (KE, NF))
    LHSA = "( suc ( %s +o %s ) +o %s )" % (Mm, KE, EW)
    MID = "( %s +o ( ( suc E +o %s ) +o w ) )" % (Mm, KE)
    a1 = Aw.eq(LHSA, MID)
    a2, _ = rw(p, cw2, a1, "%s = %s" % (LHSA, MID), inv, "( suc E +o %s )" % KE, NF)
    a3 = cw2.st("eqtrd", [a2, Aw.eq("( %s +o ( %s +o w ) )" % (Mm, NF), "( %s +o w )" % NFM)], "%s = ( %s +o w )" % (LHSA, NFM))
    s2 = cw2.st("eqtrd", [s1, cw2.st("fveq2d", [a3], "( %s ` %s ) = ( %s ` ( %s +o w ) )" % (HH, LHSA, HH, NFM))], "( %s ` %s ) = ( %s ` ( %s +o w ) )" % (SHEy, EW, HH, NFM))
    PSE = PARt(SHEy, "E")
    assert GGp == PARt(HH, NFM)
    pse = p.st("mpteq2dva", [s2], "( %s -> %s = %s )" % (cw.H, PSE, GGp))
    pse2 = c.st("syl", [c.st("3jca", [sN, sM, eN], cw.H), pse], "%s = %s" % (PSE, GGp))
    zK2 = c.st("eleqtrrd", [f["zK"], c.st("syl", [pse2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (PSE, GGp, XTl(KBA, Qq, PSE, "s", "U"), XTl(KBA, Qq, GGp, "s", "U")))],
                                          "%s = %s" % (XTl(KBA, Qq, PSE, "s", "U"), XTl(KBA, Qq, GGp, "s", "U")))], "%s e. %s" % (ZZ, XTl(KBA, Qq, PSE, "s", "U")))
    LBH = "( ( ( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ E e. _om ) /\\ ( %s e. _om /\\ %s ) ) /\\ %s e. %s )" % (D1, SHEy, D2, D3, KBA, Qq, KPS(KBA, Qq), ZZ, XTl(KBA, Qq, PSE, "s", "U"))
    EXq = lambda q: "E. %s e. %s %s = %s" % (q, XTL, MAPq(q), ZZ)
    assert LM == LIFT(KBA, "E", "(/)")
    lbh = c.st("jca", [c.st("jca", [c.st("3jca", [c.st("3jca", [sS, sheD2, sU], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, SHEy, D2, D3)), mf["kbaK"], sE], "( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ E e. _om )" % (D1, SHEy, D2, D3, KBA)),
                                    c.st("jca", [sQ, mf["kpKBA"]], "( %s e. _om /\\ %s )" % (Qq, KPS(KBA, Qq)))],
                              "( ( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ E e. _om ) /\\ ( %s e. _om /\\ %s ) )" % (D1, SHEy, D2, D3, KBA, Qq, KPS(KBA, Qq))), zK2], LBH)
    lb = c.st("syl", [lbh, p.st("kxtliftb", [], "( %s -> %s )" % (LBH, EXq("q")))], EXq("q"))
    lb2 = c.st("sylib", [lb, p.st("cbvrexvw", [p.st("!cong", [], "( q = q0 -> ( %s = %s <-> %s = %s ) )" % (MAPq("q"), ZZ, MAPq("q0"), ZZ))], "( %s <-> %s )" % (EXq("q"), EXq("q0")))], EXq("q0"))
    # at a witness q0
    c5 = Ctx(p, (c.t, "q0 e. %s" % XTL))
    c6 = Ctx(p, (c5.t, "%s = %s" % (MAPq("q0"), ZZ)))
    ch6 = [c.H, c5.H, c6.H]
    L6 = lambda lab, st: up(p, lab, st, ch6)
    qX = up(p, c5.get("q0 e. %s" % XTL), "q0 e. %s" % XTL, [c5.H, c6.H])
    mq = c6.get("%s = %s" % (MAPq("q0"), ZZ))
    sQ6, sP6, sM6, sN6, sE6 = L6(sQ, "%s e. _om" % Qq), L6(sP, "%s e. _om" % Pp), L6(sM, "%s e. _om" % Mm), L6(sN, "%s e. _om" % NF), L6(sE, "E e. _om")
    sS6, sU6 = L6(sS, "s e. %s" % D1), L6(sU, "U e. %s" % D3)
    qsh = xtshr_g(p, c6, LM, L6(lmK, "%s e. KEx" % LM), Qq, sQ6, L6(kpLM, KPS(LM, Qq)), SHEy, L6(sheD2, "%s e. %s" % (SHEy, D2)), "q0", qX, "s", sS6, "U", sU6)
    qD = c6.st("simpld", [qsh], "q0 e. %s" % D2)
    qal = c6.st("simprd", [qsh], "A. v e. _om ( q0 ` ( %s +o v ) ) = ( %s ` v )" % (Qq, SHEy))

    def pqa(c7):
        ch = ch6 + [c7.H]
        oQ = c7.get("d e. %s" % Qq)
        oO = elnn_l(p, c7, "d", oQ, Qq, up(p, sQ6, "%s e. _om" % Qq, [c6.H, c7.H]))
        IFv = lambda x: "( q0 ` if ( %s e. %s , %s , ( E +o %s ) ) )" % (x, Qq, x, x)
        m1_ = fvmpt_at(p, c7, "v", MAPq("q0"), IFv, "d", oO, p.st("fvex", [], "%s e. _V" % IFv("d")))
        m2_ = c7.st("fveq2d", [c7.st("iftrued", [oQ], "if ( d e. %s , d , ( E +o d ) ) = d" % Qq)], "%s = ( q0 ` d )" % IFv("d"))
        m3_ = c7.st("fveq1d", [up(p, mq, "%s = %s" % (MAPq("q0"), ZZ), [c6.H, c7.H])], "( %s ` d ) = ( %s ` d )" % (MAPq("q0"), ZZ))
        return c7.st("eqtr3d", [c7.st("eqtrd", [m1_, m2_], "( %s ` d ) = ( q0 ` d )" % MAPq("q0")), m3_], "( q0 ` d ) = ( %s ` d )" % ZZ)
    agq = ral_intro(p, c6, "o", "d", Qq, lambda o: "( q0 ` %s ) = ( %s ` %s )" % (o, ZZ, o), pqa)
    moV = c6.st("a1i", [p.st("fvex", [], "%s e. _V" % MOE)], "%s e. _V" % MOE)
    from k42l import kawext
    kx = kawext(p, c6, Qq, sQ6, ZZ, L6(f["zD"], "%s e. %s" % (ZZ, D2)), MOE, moV, "q0", qD, agq)
    # the motive applied to q0
    piL = c6.st("sselid", [p.st("kexss", [], "KEx C_ LW"), L6(mf["pi2K"], "%s e. KEx" % PI2)], "%s e. LW" % PI2)
    RCb = lambda e, r: "( %s -> A. q e. %s A. z e. %s %s e. %s )" % (KPS(e, Qq), XTl(e, Qq, r, "s", "U"), KIl(RC(e, Qq, PI2), r, "s", "U"), AW("z", Qq, "q"), KIl(PI2, "q", "s", "U"))
    RCc = "( ( s e. %s /\\ U e. %s ) /\\ %s e. LW )" % (D1, D3, PI2)
    rc1 = ral2_inst(p, c6, "krcapp", Qq, sQ6, RCc, c6.st("jca", [c6.st("jca", [sS6, sU6], "( s e. %s /\\ U e. %s )" % (D1, D3)), piL], RCc), "KEx", D2, RCb, LM, L6(lmK, "%s e. KEx" % LM), SHEy, L6(sheD2, "%s e. %s" % (SHEy, D2)))
    rc2 = c6.st("mpd", [L6(kpLM, KPS(LM, Qq)), rc1], "A. q e. %s A. z e. %s %s e. %s" % (XTL, KIl(MTp, SHEy, "s", "U"), AW("z", Qq, "q"), KIl(PI2, "q", "s", "U")))
    rc3 = rsp_at(p, c6, "q", "q0", XTL, lambda q: "A. z e. %s %s e. %s" % (KIl(MTp, SHEy, "s", "U"), AW("z", Qq, q), KIl(PI2, q, "s", "U")), rc2, qX)
    rc4 = rsp_at(p, c6, "z", MOE, KIl(MTp, SHEy, "s", "U"), lambda z: "%s e. %s" % (AW(z, Qq, "q0"), KIl(PI2, "q0", "s", "U")), rc3, c6.st("elin1d", [L6(m2, M2)], "%s e. %s" % (MOE, KIl(MTp, SHEy, "s", "U"))))
    rc5 = c6.st("eqeltrrd", [kx, rc4], "%s e. %s" % (AW(MOE, Qq, ZZ), KIl(PI2, "q0", "s", "U")))
    WQ = W("s", "q0", "U")
    SQU = "( s e. %s /\\ q0 e. %s /\\ U e. %s )" % (D1, D2, D3)
    squ = c6.st("3jca", [sS6, qD, sU6], SQU)
    PIv = "PiL y e. ( %s i^i LW ) %s" % (KI(MAJ2s, WQ), KIl(SVL, "( q0 KCons y )", "s", "U"))
    assert KI(PI2, WQ) == KIl(PI2, "q0", "s", "U")
    kf = c6.st("syl", [squ, p.st("kift", [exl(p, MAJ2s), exl(p, SVL)], "( %s -> %s = %s )" % (SQU, KI(PI2, WQ), PIv))], "%s = %s" % (KI(PI2, WQ), PIv))
    rc6 = c6.st("eleqtrd", [rc5, kf], "%s e. %s" % (AW(MOE, Qq, ZZ), PIv))
    # the major premise's type at q0: kmvapp
    hzq = up(p, hz_par(p, c), "A. o e. %s ( %s ` ( %s +o o ) ) = ( %s ` ( %s +o o ) )" % (Pp, HH, MNF, ZZ, Qq), ch6)

    def pqp(c7):
        ch = ch6 + [c7.H]
        bP = c7.get("c e. %s" % Pp)
        bo = elnn_l(p, c7, "c", bP, Pp, up(p, sP6, "%s e. _om" % Pp, [c6.H, c7.H]))
        A = Arith(p, c7, {Qq: up(p, sQ6, "%s e. _om" % Qq, [c6.H, c7.H]), Mm: up(p, sM6, "%s e. _om" % Mm, [c6.H, c7.H]), NF: up(p, sN6, "%s e. _om" % NF, [c6.H, c7.H]),
                          KE: up(p, keO, "%s e. _om" % KE, ch), "E": up(p, sE6, "E e. _om", [c6.H, c7.H]), "c": bo})
        ec = A.mem("( E +o c )")
        t1 = c7.st("fveq2d", [A.eq("( %s +o c )" % QE, "( %s +o ( E +o c ) )" % Qq)], "( q0 ` ( %s +o c ) ) = ( q0 ` ( %s +o ( E +o c ) ) )" % (QE, Qq))
        t2 = rsp_at(p, c7, "v", "( E +o c )", "_om", lambda v: "( q0 ` ( %s +o %s ) ) = ( %s ` %s )" % (Qq, v, SHEy, v), up(p, qal, "A. v e. _om ( q0 ` ( %s +o v ) ) = ( %s ` v )" % (Qq, SHEy), [c6.H, c7.H]), ec)
        t3 = fvmpt_at(p, c7, "y0", SHEy, lambda x: "( %s ` ( suc ( %s +o %s ) +o %s ) )" % (HH, Mm, KE, x), "( E +o c )", ec, p.st("fvex", [], "( %s ` ( suc ( %s +o %s ) +o ( E +o c ) ) ) e. _V" % (HH, Mm, KE)))
        inv = c7.st("syl2anc", [up(p, sN, "%s e. _om" % NF, ch), up(p, eN, "E e. %s" % NF, ch), p.st("ksbinvg", [], "( ( %s e. _om /\\ E e. %s ) -> ( suc E +o %s ) = %s )" % (NF, NF, KE, NF))], "( suc E +o %s ) = %s" % (KE, NF))
        LH = "( suc ( %s +o %s ) +o ( E +o c ) )" % (Mm, KE)
        MID = "( %s +o ( ( suc E +o %s ) +o c ) )" % (Mm, KE)
        b1, _ = rw(p, c7, A.eq(LH, MID), "%s = %s" % (LH, MID), inv, "( suc E +o %s )" % KE, NF)
        b2 = c7.st("eqtrd", [b1, A.eq("( %s +o ( %s +o c ) )" % (Mm, NF), "( %s +o c )" % MNF)], "%s = ( %s +o c )" % (LH, MNF))
        t4 = c7.st("fveq2d", [b2], "( %s ` %s ) = ( %s ` ( %s +o c ) )" % (HH, LH, HH, MNF))
        t5 = rsp_at(p, c7, "o", "c", Pp, lambda o: "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (HH, MNF, o, ZZ, Qq, o), up(p, hzq, "A. o e. %s ( %s ` ( %s +o o ) ) = ( %s ` ( %s +o o ) )" % (Pp, HH, MNF, ZZ, Qq), [c6.H, c7.H]), bP)
        e1 = c7.st("eqtrd", [t1, t2], "( q0 ` ( %s +o c ) ) = ( %s ` ( E +o c ) )" % (QE, SHEy))
        e2 = c7.st("eqtrd", [e1, t3], "( q0 ` ( %s +o c ) ) = ( %s ` %s )" % (QE, HH, LH))
        e3 = c7.st("eqtrd", [e2, t4], "( q0 ` ( %s +o c ) ) = ( %s ` ( %s +o c ) )" % (QE, HH, MNF))
        return c7.st("eqtrd", [e3, t5], "( q0 ` ( %s +o c ) ) = ( %s ` ( %s +o c ) )" % (QE, ZZ, Qq))
    apq = ral_intro(p, c6, "o", "c", Pp, lambda o: "( q0 ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (QE, o, ZZ, Qq, o), pqp)
    A6 = Arith(p, c6, {Qq: sQ6, "E": sE6})
    lab6 = dict((k_, L6(v_, s_)) for k_, v_, s_ in (("vm", fl["vm"], VALm), ("fiD", fl["fiD"], "%s e. %s" % (FIB, FD)), ("zT", fl["zT"], ZT)))
    mj2 = kmvapp_at(p, c6, "q0", qD, QE, A6.mem(QE), agq, apq, MAJ2s, lab6)
    assert KIl(MAJ2s, "q0", "s", "U") == KI(MAJ2s, WQ)
    x0q = c6.st("eleqtrrd", [c6.st("elin1d", [L6(x0, X0C)], "%s e. %s" % (X0, IFIb)), c6.st("eqtrd", [mj2, L6(fiz, "( %s ` %s ) = %s" % (FIB, ZZ, IFIb))], "%s = %s" % (KI(MAJ2s, WQ), IFIb))],
                    "%s e. %s" % (X0, KI(MAJ2s, WQ)))
    x0L = c6.st("elin2d", [L6(x0, X0C)], "%s e. LW" % X0)
    x0m2 = c6.st("elind", [x0q, x0L], "%s e. ( %s i^i LW )" % (X0, KI(MAJ2s, WQ)))
    SVq = lambda y: KIl(SVL, "( q0 KCons %s )" % y, "s", "U")
    pa = c6.st("syl2anc", [rc6, x0m2, p.st("pilapp", [p.st("!cong", [], "( y = %s -> %s = %s )" % (X0, SVq("y"), SVq(X0)))],
                                           "( ( %s e. %s /\\ %s e. ( %s i^i LW ) ) -> %s e. %s )" % (AW(MOE, Qq, ZZ), PIv, X0, KI(MAJ2s, WQ), IMX, SVq(X0)))], "%s e. %s" % (IMX, SVq(X0)))
    qc = c6.st("syl2anc", [qD, x0L, p.st("kconscl", [], "( ( q0 e. %s /\\ %s e. LW ) -> ( q0 KCons %s ) e. %s )" % (D2, X0, X0, D2))], "( q0 KCons %s ) e. %s" % (X0, D2))
    SCU = "( s e. %s /\\ ( q0 KCons %s ) e. %s /\\ U e. %s )" % (D1, X0, D2, D3)
    vlv = p.st("ifex", [p.st("opex", [], "<. (/) , (/) >. e. _V"), p.st("opex", [], "<. 4o , (/) >. e. _V")], "%s e. _V" % VLs)
    assert SVL == "<. 1o , %s >." % VLs
    ks = c6.st("syl", [c6.st("3jca", [sS6, qc, sU6], SCU), p.st("kist", [vlv], "( %s -> %s = ( LSort ` ( ( KEv ` %s ) ` s ) ) )" % (SCU, SVq(X0), VLs))], "%s = ( LSort ` ( ( KEv ` %s ) ` s ) )" % (SVq(X0), VLs))
    v0 = c6.st("iftrued", [L6(g("%s = (/)" % LG), "%s = (/)" % LG)], "%s = <. (/) , (/) >." % VLs)
    ev = c6.st("eqtrd", [c6.st("fveq1d", [c6.st("fveq2d", [v0], "( KEv ` %s ) = ( KEv ` <. (/) , (/) >. )" % VLs)], "( ( KEv ` %s ) ` s ) = ( ( KEv ` <. (/) , (/) >. ) ` s )" % VLs),
                         c6.st("syl", [sS6, p.st("kev0v", [], "( s e. %s -> ( ( KEv ` <. (/) , (/) >. ) ` s ) = (/) )" % D1)], "( ( KEv ` <. (/) , (/) >. ) ` s ) = (/)")], "( ( KEv ` %s ) ` s ) = (/)" % VLs)
    ls = c6.st("eqtrd", [c6.st("eqtrd", [ks, c6.st("fveq2d", [ev], "( LSort ` ( ( KEv ` %s ) ` s ) ) = ( LSort ` (/) )" % VLs)], "%s = ( LSort ` (/) )" % SVq(X0)),
                         c6.st("a1i", [p.st("lsort0", [], "( LSort ` (/) ) = 2o")], "( LSort ` (/) ) = 2o")], "%s = 2o" % SVq(X0))
    i2o = c6.st("eleqtrd", [pa, ls], "%s e. 2o" % IMX)
    ion = c6.st("syl2anc", [c6.st("a1i", [p.st("2on", [], "2o e. On")], "2o e. On"), i2o, p.st("onelon", [], "( ( 2o e. On /\\ %s e. 2o ) -> %s e. On )" % (IMX, IMX))], "%s e. On" % IMX)
    i1s = c6.st("eleqtrd", [i2o, c6.st("a1i", [p.st("df-2o", [], "2o = suc 1o")], "2o = suc 1o")], "%s e. suc 1o" % IMX)
    i1 = c6.st("mpbird", [i1s, c6.st("syl2anc", [ion, c6.st("a1i", [p.st("1on", [], "1o e. On")], "1o e. On"), p.st("onsssuc", [], "( ( %s e. On /\\ 1o e. On ) -> ( %s C_ 1o <-> %s e. suc 1o ) )" % (IMX, IMX, IMX))],
                                         "( %s C_ 1o <-> %s e. suc 1o )" % (IMX, IMX))], "%s C_ 1o" % IMX)
    ex = p.st("ex", [i1], "( %s -> ( %s = %s -> %s C_ 1o ) )" % (c5.H, MAPq("q0"), ZZ, IMX))
    rl = p.st("rexlimdva", [ex], "( %s -> ( %s -> %s C_ 1o ) )" % (c.H, EXq("q0"), IMX))
    c.st("mpd", [lb2, rl], "%s C_ 1o" % IMX)
    p.done()


def hz_par(p, c):
    """( c.H -> A. o e. Pp ( HH ` ( MNF +o o ) ) = ( ZZ ` ( Qq +o o ) ) )"""
    g = c.get

    def pz(c2):
        ch = [c.H, c2.H]
        bP = c2.get("c e. %s" % Pp)
        bo = elnn_l(p, c2, "c", bP, Pp, up(p, g("%s e. _om" % Pp), "%s e. _om" % Pp, ch))
        A = Arith(p, c2, {Qq: up(p, g("%s e. _om" % Qq), "%s e. _om" % Qq, ch), Mm: up(p, g("%s e. _om" % Mm), "%s e. _om" % Mm, ch), NF: up(p, g("%s e. _om" % NF), "%s e. _om" % NF, ch), "c": bo})
        ML = "( %s +o c )" % MNF
        q1 = fvmpt_at(p, c2, "t'", HH, lambda x: "( %s ` ( %s +o %s ) )" % (X1, Qq, x), ML, A.mem(ML), p.st("fvex", [], "( %s ` ( %s +o %s ) ) e. _V" % (X1, Qq, ML)))
        q2 = c2.st("fveq2d", [A.eq("( %s +o %s )" % (Qq, ML), "( %s +o ( %s +o c ) )" % (MNF, Qq))], "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o ( %s +o c ) ) )" % (X1, Qq, ML, X1, MNF, Qq))
        zq = zz_at_par(p, c2, A, "c")
        return c2.st("eqtr4d", [c2.st("eqtrd", [q1, q2], "( %s ` %s ) = ( %s ` ( %s +o ( %s +o c ) ) )" % (HH, ML, X1, MNF, Qq)), zq], "( %s ` %s ) = ( %s ` ( %s +o c ) )" % (HH, ML, ZZ, Qq))
    return ral_intro(p, c, "o", "c", Pp, lambda o: "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (HH, MNF, o, ZZ, Qq, o), pz)


if __name__ == "__main__":
    gen_kmvapp()
    gen_kmvrbfi()
    gen_kmvrbx0()
    gen_kmvrbimx()
    open("k43c.msrc", "w").write("\n".join(kh.L) + "\n")
