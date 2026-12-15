#!/usr/bin/env python3
"""Step 4c, M5 (k44, fifth part): ` kmvrbap ` (k30e's ` kvrbap ` for a
mutual block): the value of the recursor of former ` E ` named ` R `
applied to ` ( P + n ) + M ` arguments read off a valuation ` W ` from
position ` K ` on, to the index arguments of a spine ` C ` and to a major
premise ` M ` , is the body of the recursor's value ( ` KMvrb ` ) at a
valuation ` Z ` reached through the recursor type's binders whose entries
are those arguments' values ( ` kmvrbval ` , ` kmrtrg ` ).  Used for the
left side of a rule and for the bodies of its induction hypotheses.
Writes k44e.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import D1, D2, D3, FD, KPS, rw, up
from k13c import AW, rsp_at, ral_intro
from k15b import R0
from k16a import RS, SPA
from k16b import US1, KLO
from k41h import Pp, NF, Mm
from k41e import Qq
from k41f import NRm as NR
from k16c import XTl, KIl
from k16d import CUl
from k16d import elnn_l, fvmpt_at
from k15d import fd_of
from k17c import us1_klo
import k42a
import k43d
from karith import Arith

RTG2 = k43d.RTG2
SPM = "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
RECt = lambda r: "<. 2o , <. %s , %s >. >." % (r, US1)
HD = lambda r, k: "( ( KBa ` <. %s , %s >. ) ` %s )" % (RECt(r), SPM, k)
APPt = "<. 3o , <. %s , M >. >." % RS("C", Qq, HD("R", "K"))
FRBx = k43d.FRBx
VRB = k42a.MVRB("D", "E", "T", "U")
VRBb = k42a.MVRBbody("D", "E", "T", "U")
KRT = "( D KMrt E )"
CUR = CUl(KRT, NR, FRBx, R0, "s", "U")
assert VRBb == "( s e. %s |-> %s )" % (D1, CUR)
CUR2 = CUl(RTG2, NR, FRBx, R0, "s", "U")
URb = "( U ` R ) = %s" % VRB
WG = lambda e: KIl(e, "W", "s", "U")
ZS = "( u e. _om |-> ( Z ` ( suc %s +o u ) ) )" % Qq
GW = "( w e. _om |-> ( W ` ( K +o w ) ) )"
YQ = "( v e. _om |-> ( Z ` suc v ) )"
IVt = "( w e. _om |-> if ( ( C KAg w ) e. KEx , %s , (/) ) )" % WG("( C KAg w )")
ZSH = "A. v e. %s ( Z ` ( suc %s +o v ) ) = ( W ` ( K +o v ) )" % (SPM, Qq)
ZIX = "A. o e. %s ( Z ` suc o ) = %s" % (Qq, WG("( C KAg o )"))
Z0 = "( Z ` (/) ) = %s" % WG("M")
XZ = "Z e. %s" % XTl(RTG2, NR, R0, "s", "U")
KVRBAP_H = ((("D e. _V", "T e. %s" % D3, "U e. %s" % D3), ("s e. %s" % D1, "R e. _om", URb), (("%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. _om" % Mm), ("%s e. _om" % NF, "E e. _om"))),
            (("C e. KEx", SPA("C", Qq), "M e. KEx"), ("K e. _om", "W e. %s" % D2), ("%s e. KEx" % RTG2, KPS(RTG2, NR), XZ)),
            (ZSH, ZIX, Z0))
KVRBAP_C = "%s = ( %s ` Z )" % (WG(APPt), FRBx)


def rsp_self(p, c, v, dom, body, lab_all, lab_in):
    rs = p.st("rsp", [], "( A. %s e. %s %s -> ( %s e. %s -> %s ) )" % (v, dom, body, v, dom, body))
    return c.st("mpd", [lab_in, c.st("syl", [lab_all, rs], "( %s e. %s -> %s )" % (v, dom, body))], body)


def kawext_at(p, c, N, Nl, Y, Yl, a, al, b, bl, prem, va="x", vb="z"):
    """k16d's kawext_inst with the bound variables va , vb (absent from a)"""
    assert va not in a.split() and vb not in a.split()
    EXB = lambda a_, b_: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> %s = %s )" % (N, b_, Y, AW(a_, N, b_), AW(a_, N, Y))
    kx = p.st("kawext", [], "( %s e. _om -> ( %s e. %s -> A. %s e. _V A. %s e. %s %s ) )" % (N, Y, D2, va, vb, D2, EXB(va, vb)))
    kx1 = c.st("sylc", [Nl, Yl, kx], "A. %s e. _V A. %s e. %s %s" % (va, vb, D2, EXB(va, vb)))
    kx2 = c.st("sylc", [c.st("jca", [al, bl], "( %s e. _V /\\ %s e. %s )" % (a, b, D2)), kx1,
                        p.st("rspc2v", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (va, a, EXB(va, vb), EXB(a, vb))), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (vb, b, EXB(a, vb), EXB(a, b)))],
                             "( ( %s e. _V /\\ %s e. %s ) -> ( A. %s e. _V A. %s e. %s %s -> %s ) )" % (a, b, D2, va, vb, D2, EXB(va, vb), EXB(a, b)))], EXB(a, b))
    return c.st("mpd", [prem, kx2], "%s = %s" % (AW(a, N, b), AW(a, N, Y)))


def kcuapp_at(p, c, E, El, N, Nl, F, Fl, R, Rl, kps, q, ql, s, sl, t, tl, ve="h", vr="r", vq="z"):
    """k16d's kcuapp_inst with the bound variables ve , vr , vq (absent from F)"""
    assert not ({ve, vr, vq} & set(F.split()))
    APB = lambda e, r: "( %s -> A. %s e. %s %s = ( %s ` %s ) )" % (KPS(e, N), vq, XTl(e, N, r, s, t), AW(CUl(e, N, F, r, s, t), N, vq), F, vq)
    kca = p.st("kcuapp", [], "( %s e. _om -> ( ( ( %s e. %s /\\ %s e. %s ) /\\ %s e. %s ) -> A. %s e. KEx A. %s e. %s %s ) )" % (N, s, D1, t, D3, F, FD, ve, vr, D2, APB(ve, vr)))
    kca1 = c.st("sylc", [Nl, c.st("jca", [c.st("jca", [sl, tl], "( %s e. %s /\\ %s e. %s )" % (s, D1, t, D3)), Fl], "( ( %s e. %s /\\ %s e. %s ) /\\ %s e. %s )" % (s, D1, t, D3, F, FD)), kca],
                    "A. %s e. KEx A. %s e. %s %s" % (ve, vr, D2, APB(ve, vr)))
    kca2 = c.st("sylc", [c.st("jca", [El, Rl], "( %s e. KEx /\\ %s e. %s )" % (E, R, D2)), kca1,
                         p.st("rspc2v", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (ve, E, APB(ve, vr), APB(E, vr))), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (vr, R, APB(E, vr), APB(E, R)))],
                              "( ( %s e. KEx /\\ %s e. %s ) -> ( A. %s e. KEx A. %s e. %s %s -> %s ) )" % (E, R, D2, ve, vr, D2, APB(ve, vr), APB(E, R)))], APB(E, R))
    al = c.st("mpd", [kps, kca2], "A. %s e. %s %s = ( %s ` %s )" % (vq, XTl(E, N, R, s, t), AW(CUl(E, N, F, R, s, t), N, vq), F, vq))
    return rsp_at(p, c, vq, q, XTl(E, N, R, s, t), lambda x: "%s = ( %s ` %s )" % (AW(CUl(E, N, F, R, s, t), N, x), F, x), al, ql)


def frb_fd(p, c):
    """( H -> FRBx e. FD )"""
    assert FRBx.startswith("( x' e. %s |-> if ( " % D2)
    IFG = FRBx[len("( x' e. %s |-> " % D2):-2]
    GG = IFG[len("if ( "):].split(" e. LW , ")[0]
    assert IFG == "if ( %s e. LW , %s , (/) )" % (GG, GG)
    cx = Ctx(p, (c.t, "x' e. %s" % D2))
    ca = Ctx(p, (cx.t, "%s e. LW" % GG))
    cb = Ctx(p, (cx.t, "-. %s e. LW" % GG))
    ifl = p.st("ifclda", [ca.get("%s e. LW" % GG), cb.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( %s -> %s e. LW )" % (cx.H, IFG))
    return fd_of(p, c, FRBx, "x'", IFG, ifl)


def gen_kmvrbap():
    p = P("kmvrbap", "The value of the recursor of former ` E ` of a mutual block applied to the parameters, the motives and the minor premises read off a valuation, to the index arguments of a spine and to a major premise is the body of the recursor's value at the valuation of the recursor type's binders made of those values.")
    c = Ctx(p, KVRBAP_H)
    g = c.get
    sD, sT, sU, sS, sR, ur = g("D e. _V"), g("T e. %s" % D3), g("U e. %s" % D3), g("s e. %s" % D1), g("R e. _om"), g(URb)
    sP, sQ, sM = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm)
    cK, spc, mK, kO, wD = g("C e. KEx"), g(SPA("C", Qq)), g("M e. KEx"), g("K e. _om"), g("W e. %s" % D2)
    rtK, kpRT, zX = g("%s e. KEx" % RTG2), g(KPS(RTG2, NR)), g(XZ)
    zsh, zix, z0 = g(ZSH), g(ZIX), g(Z0)
    sN, sE = g("%s e. _om" % NF), g("E e. _om")
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM, NF: sN})
    spm, sQ1, nr = A.mem(SPM), A.mem("suc %s" % Qq), A.mem(NR)
    SRU = "( s e. %s /\\ W e. %s /\\ U e. %s )" % (D1, D2, D3)
    sru = c.st("3jca", [sS, wD, sU], SRU)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    SH0 = "( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, RTG2, NR, KPS(RTG2, NR))
    sh0 = c.st("jca", [c.st("3jca", [sS, r0, sU], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [rtK, nr, kpRT], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (RTG2, NR, KPS(RTG2, NR)))], SH0)
    SHC = "( Z e. %s /\\ A. v e. _om ( Z ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NR, R0)
    zD = c.st("simpld", [c.st("syl2anc", [sh0, zX, p.st("kxtshr", [], "( ( %s /\\ %s ) -> %s )" % (SH0, XZ, SHC))], SHC)], "Z e. %s" % D2)
    # the recursor constant's value
    krt = c.st("syl2anc", [sD, sE, p.st("kmrtrg", [], "( ( D e. _V /\\ E e. _om ) -> %s = %s )" % (KRT, RTG2))], "%s = %s" % (KRT, RTG2))
    IFR = "if ( R e. _V , R , (/) )"
    LVn = lambda U_: "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` s ) )" % U_
    us1V = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % US1)
    KC0 = "( ( KI ` <. 2o , <. %s , %s >. >. ) ` <. s , <. W , U >. >. ) = ( ( U ` %s ) ` %s )" % (IFR, US1, IFR, LVn(US1))
    ki0 = c.st("syl", [sru, p.st("kict", [p.st("elimel", [p.st("0ex", [], "(/) e. _V")], "%s e. _V" % IFR), us1V], "( %s -> %s )" % (SRU, KC0))], KC0)
    rif = c.st("iftrued", [c.st("elexd", [sR], "R e. _V")], "%s = R" % IFR)
    ki1, _ = rw(p, c, ki0, KC0, rif, IFR, "R")
    U1o = "( i e. _om |-> <. 4o , i >. )"
    e1 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , i >. = <. 4o , i' >. )")], "%s = %s" % (U1o, US1))
    lv0 = c.st("syl", [sS, p.st("klvid", [], "( s e. %s -> %s = s )" % (D1, LVn(U1o)))], "%s = s" % LVn(U1o))
    lv, _ = rw(p, c, lv0, "%s = s" % LVn(U1o), c.st("a1i", [e1], "%s = %s" % (U1o, US1)), U1o, US1)
    ki2 = c.st("eqtrd", [ki1, c.st("fveq2d", [lv], "( ( U ` R ) ` %s ) = ( ( U ` R ) ` s )" % LVn(US1))], "%s = ( ( U ` R ) ` s )" % WG(RECt("R")))
    vrb = c.st("syl2anc", [c.st("jca", [sD, c.st("elexd", [sE], "E e. _V")], "( D e. _V /\\ E e. _V )"), c.st("jca", [c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sU], "U e. _V")], "( T e. _V /\\ U e. _V )"),
                           p.st("kmvrbval", [], "( ( ( D e. _V /\\ E e. _V ) /\\ ( T e. _V /\\ U e. _V ) ) -> %s = %s )" % (VRB, VRBb))], "%s = %s" % (VRB, VRBb))
    vr2 = c.st("syl2anc", [sS, c.st("a1i", [p.st("fvex", [], "%s e. _V" % CUR)], "%s e. _V" % CUR),
                           p.st("fvmpt2", [p.st("eqid", [], "%s = %s" % (VRBb, VRBb))], "( ( s e. %s /\\ %s e. _V ) -> ( %s ` s ) = %s )" % (D1, CUR, VRBb, CUR))], "( %s ` s ) = %s" % (VRBb, CUR))
    vr3 = c.st("syl", [krt, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KRT, RTG2, CUR, CUR2))], "%s = %s" % (CUR, CUR2))
    rv1 = c.st("eqtrd", [ki2, c.st("fveq1d", [ur], "( ( U ` R ) ` s ) = ( %s ` s )" % VRB)], "%s = ( %s ` s )" % (WG(RECt("R")), VRB))
    rv2 = c.st("eqtrd", [rv1, c.st("fveq1d", [vrb], "( %s ` s ) = ( %s ` s )" % (VRB, VRBb))], "%s = ( %s ` s )" % (WG(RECt("R")), VRBb))
    recv = c.st("eqtrd", [c.st("eqtrd", [rv2, vr2], "%s = %s" % (WG(RECt("R")), CUR)), vr3], "%s = %s" % (WG(RECt("R")), CUR2))
    # the head
    BOD = lambda i_, r_: "%s = %s" % (KIl("( ( KBa ` <. %s , %s >. ) ` %s )" % (RECt("R"), SPM, i_), r_, "s", "U"), AW(KIl(RECt("R"), r_, "s", "U"), SPM, "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (r_, i_)))
    kb = p.st("kiba", [p.st("opex", [], "%s e. _V" % RECt("R"))], "( %s e. _om -> ( ( s e. %s /\\ U e. %s ) -> A. i e. _om A. r e. %s %s ) )" % (SPM, D1, D3, D2, BOD("i", "r")))
    kb1 = c.st("sylc", [spm, c.st("jca", [sS, sU], "( s e. %s /\\ U e. %s )" % (D1, D3)), kb], "A. i e. _om A. r e. %s %s" % (D2, BOD("i", "r")))
    kb2 = c.st("sylc", [c.st("jca", [kO, wD], "( K e. _om /\\ W e. %s )" % D2), kb1,
                        p.st("rspc2v", [p.st("!cong", [], "( i = K -> ( %s <-> %s ) )" % (BOD("i", "r"), BOD("K", "r"))), p.st("!cong", [], "( r = W -> ( %s <-> %s ) )" % (BOD("K", "r"), BOD("K", "W")))],
                             "( ( K e. _om /\\ W e. %s ) -> ( A. i e. _om A. r e. %s %s -> %s ) )" % (D2, D2, BOD("i", "r"), BOD("K", "W")))], BOD("K", "W"))
    hrec = c.st("eqtrd", [kb2, c.st("fveq2d", [c.st("opeq1d", [recv], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (WG(RECt("R")), SPM, GW, CUR2, SPM, GW))], "%s = %s" % (AW(WG(RECt("R")), SPM, GW), AW(CUR2, SPM, GW)))],
                "%s = %s" % (WG(HD("R", "K")), AW(CUR2, SPM, GW)))
    # GW agrees with Z after the indices and the major premise
    zsl = c.st("syl2anc", [zD, sQ1, p.st("kshncl", [], "( ( Z e. %s /\\ suc %s e. _om ) -> %s e. %s )" % (D2, Qq, ZS, D2))], "%s e. %s" % (ZS, D2))

    def pgw(c2):
        ch = [c.H, c2.H]
        vl = c2.get("a e. %s" % SPM)
        vo = elnn_l(p, c2, "a", vl, SPM, up(p, spm, "%s e. _om" % SPM, ch))
        z1 = fvmpt_at(p, c2, "u", ZS, lambda w: "( Z ` ( suc %s +o %s ) )" % (Qq, w), "a", vo, p.st("fvex", [], "( Z ` ( suc %s +o a ) ) e. _V" % Qq))
        g1 = fvmpt_at(p, c2, "w", GW, lambda w: "( W ` ( K +o %s ) )" % w, "a", vo, p.st("fvex", [], "( W ` ( K +o a ) ) e. _V"))
        zv = rsp_at(p, c2, "v", "a", SPM, lambda v: "( Z ` ( suc %s +o %s ) ) = ( W ` ( K +o %s ) )" % (Qq, v, v), up(p, zsh, ZSH, ch), vl)
        return c2.st("eqtr4d", [c2.st("eqtr4d", [g1, zv], "( %s ` a ) = ( Z ` ( suc %s +o a ) )" % (GW, Qq)), z1], "( %s ` a ) = ( %s ` a )" % (GW, ZS))
    pg = ral_intro(p, c, "o", "a", SPM, lambda o: "( %s ` %s ) = ( %s ` %s )" % (GW, o, ZS, o), pgw)
    gwD = c.st("syl2anc", [wD, kO, p.st("kshncl", [], "( ( W e. %s /\\ K e. _om ) -> %s e. %s )" % (D2, GW, D2))], "%s e. %s" % (GW, D2))
    curV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % CUR2)], "%s e. _V" % CUR2)
    aeq = kawext_at(p, c, SPM, spm, ZS, zsl, CUR2, curV, GW, gwD, pg)
    AWX = AW(CUR2, SPM, ZS)
    awxV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % AWX)], "%s e. _V" % AWX)
    # the index arguments are Z's entries after the major premise
    reK = c.st("syl2anc", [sR, c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( R e. _om /\\ %s e. %s ) -> %s e. KEx )" % (US1, KLO, RECt("R")))], "%s e. KEx" % RECt("R"))
    hdK = c.st("syl3anc", [reK, spm, kO, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ K e. _om ) -> %s e. KEx )" % (RECt("R"), SPM, HD("R", "K")))], "%s e. KEx" % HD("R", "K"))
    RSO = "( %s e. KEx /\\ %s = %s )" % (RS("C", Qq, HD("R", "K")), WG(RS("C", Qq, HD("R", "K"))), AW(WG(HD("R", "K")), Qq, IVt))
    rs = c.st("syl2anc", [c.st("jca", [sru, hdK], "( %s /\\ %s e. KEx )" % (SRU, HD("R", "K"))), c.st("3jca", [cK, sQ, spc], "( C e. KEx /\\ %s e. _om /\\ %s )" % (Qq, SPA("C", Qq))),
                          p.st("kirs", [], "( ( ( %s /\\ %s e. KEx ) /\\ ( C e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (SRU, HD("R", "K"), Qq, SPA("C", Qq), RSO))], RSO)
    rsK, rsv = c.st("simpld", [rs], "%s e. KEx" % RS("C", Qq, HD("R", "K"))), c.st("simprd", [rs], "%s = %s" % (WG(RS("C", Qq, HD("R", "K"))), AW(WG(HD("R", "K")), Qq, IVt)))
    ivD = c.st("syl2anc", [sru, c.st("elexd", [cK], "C e. _V"), p.st("kargsd2", [], "( ( %s /\\ C e. _V ) -> %s e. %s )" % (SRU, IVt, D2))], "%s e. %s" % (IVt, D2))
    yqD = c.st("syl", [zD, p.st("kushcl", [], "( Z e. %s -> %s e. %s )" % (D2, YQ, D2))], "%s e. %s" % (YQ, D2))
    SPX = "( ( C KSp %s ) e. KEx /\\ A. o e. %s ( C KAg o ) e. KEx )" % (Qq, Qq)
    agK = c.st("simprd", [c.st("syl3anc", [cK, sQ, spc, p.st("kspex", [], "( ( C e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (Qq, SPA("C", Qq), SPX))], SPX)], "A. o e. %s ( C KAg o ) e. KEx" % Qq)

    def piv(c2):
        ch = [c.H, c2.H]
        ol = c2.get("b e. %s" % Qq)
        oo = elnn_l(p, c2, "b", ol, Qq, up(p, sQ, "%s e. _om" % Qq, ch))
        AGo = "( C KAg b )"
        i1 = fvmpt_at(p, c2, "w", IVt, lambda w: "if ( ( C KAg %s ) e. KEx , %s , (/) )" % (w, WG("( C KAg %s )" % w)), "b", oo,
                      p.st("ifex", [p.st("fvex", [], "%s e. _V" % WG(AGo)), p.st("0ex", [], "(/) e. _V")], "if ( %s e. KEx , %s , (/) ) e. _V" % (AGo, WG(AGo))))
        ak = rsp_at(p, c2, "o", "b", Qq, lambda o: "( C KAg %s ) e. KEx" % o, up(p, agK, "A. o e. %s ( C KAg o ) e. KEx" % Qq, ch), ol)
        i2 = c2.st("iftrued", [ak], "if ( %s e. KEx , %s , (/) ) = %s" % (AGo, WG(AGo), WG(AGo)))
        y1 = fvmpt_at(p, c2, "v", YQ, lambda v: "( Z ` suc %s )" % v, "b", oo, p.st("fvex", [], "( Z ` suc b ) e. _V"))
        zo = rsp_at(p, c2, "o", "b", Qq, lambda o: "( Z ` suc %s ) = %s" % (o, WG("( C KAg %s )" % o)), up(p, zix, ZIX, ch), ol)
        return c2.st("eqtr4d", [c2.st("eqtrd", [i1, i2], "( %s ` b ) = %s" % (IVt, WG(AGo))), c2.st("eqtrd", [y1, zo], "( %s ` b ) = %s" % (YQ, WG(AGo)))], "( %s ` b ) = ( %s ` b )" % (IVt, YQ))
    pivt = ral_intro(p, c, "o", "b", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (IVt, o, YQ, o), piv)
    beq = kawext_at(p, c, Qq, sQ, YQ, yqD, AWX, awxV, IVt, ivD, pivt)
    # the application ( kiat at a set standing for M ), kawsnoc and kawcmp
    RSt = RS("C", Qq, HD("R", "K"))
    IFM = "if ( M e. _V , M , (/) )"
    KA0 = "%s = ( %s \" { %s } )" % (WG("<. 3o , <. %s , %s >. >." % (RSt, IFM)), WG(RSt), WG(IFM))
    ka0 = c.st("syl", [sru, p.st("kiat", [p.st("fvex", [], "%s e. _V" % RSt), p.st("elimel", [p.st("0ex", [], "(/) e. _V")], "%s e. _V" % IFM)], "( %s -> %s )" % (SRU, KA0))], KA0)
    mif = c.st("iftrued", [c.st("elexd", [mK], "M e. _V")], "%s = M" % IFM)
    ka1, KA1 = rw(p, c, ka0, KA0, mif, IFM, "M")
    assert KA1 == "%s = ( %s \" { %s } )" % (WG(APPt), WG(RSt), WG("M"))
    r1 = c.st("eqtrd", [rsv, c.st("fveq2d", [c.st("opeq1d", [c.st("eqtrd", [hrec, aeq], "%s = %s" % (WG(HD("R", "K")), AWX))], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (WG(HD("R", "K")), Qq, IVt, AWX, Qq, IVt))],
                                          "%s = %s" % (AW(WG(HD("R", "K")), Qq, IVt), AW(AWX, Qq, IVt)))], "%s = %s" % (WG(RSt), AW(AWX, Qq, IVt)))
    r2 = c.st("eqtrd", [r1, beq], "%s = %s" % (WG(RSt), AW(AWX, Qq, YQ)))
    la2 = c.st("eqtrd", [ka1, c.st("imaeq1d", [r2], "( %s \" { %s } ) = ( %s \" { %s } )" % (WG(RSt), WG("M"), AW(AWX, Qq, YQ), WG("M")))], "%s = ( %s \" { %s } )" % (WG(APPt), AW(AWX, Qq, YQ), WG("M")))
    KS = "%s = ( %s \" { ( Z ` (/) ) } )" % (AW(AWX, "suc %s" % Qq, "Z"), AW(AWX, Qq, YQ))
    ksn = c.st("syl3anc", [awxV, sQ, zD, p.st("kawsnoc", [], "( ( %s e. _V /\\ %s e. _om /\\ Z e. %s ) -> %s )" % (AWX, Qq, D2, KS))], KS)
    ksn2, KS2 = rw(p, c, ksn, KS, z0, "( Z ` (/) )", WG("M"))
    KC = "%s = %s" % (AW(AWX, "suc %s" % Qq, "Z"), AW(CUR2, "( %s +o suc %s )" % (SPM, Qq), "Z"))
    kcm = c.st("syl2anc", [c.st("3jca", [curV, spm, sQ1], "( %s e. _V /\\ %s e. _om /\\ suc %s e. _om )" % (CUR2, SPM, Qq)), zD,
                           p.st("kawcmp", [], "( ( ( %s e. _V /\\ %s e. _om /\\ suc %s e. _om ) /\\ Z e. %s ) -> %s )" % (CUR2, SPM, Qq, D2, KC))], KC)
    kcm2, _ = rw(p, c, kcm, KC, A.eq("( %s +o suc %s )" % (SPM, Qq), NR), "( %s +o suc %s )" % (SPM, Qq), NR)
    frD = frb_fd(p, c)
    kca = kcuapp_at(p, c, RTG2, rtK, NR, nr, FRBx, frD, R0, r0, kpRT, "Z", zX, "s", sS, "U", sU)
    assert CUl(RTG2, NR, FRBx, R0, "s", "U") == CUR2
    l1 = c.st("eqtr4d", [la2, ksn2], "%s = %s" % (WG(APPt), AW(AWX, "suc %s" % Qq, "Z")))
    l2 = c.st("eqtrd", [l1, kcm2], "%s = %s" % (WG(APPt), AW(CUR2, NR, "Z")))
    c.st("eqtrd", [l2, kca], KVRBAP_C)
    p.done()


if __name__ == "__main__":
    gen_kmvrbap()
    open("k44e.msrc", "w").write("\n".join(kh.L) + "\n")
