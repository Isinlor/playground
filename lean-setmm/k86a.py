#!/usr/bin/env python3
"""Step 4d (k86, first part): the entries of the restored recursors in the
nested environment.  knrty: at a level valuation, the restored recursor of
every former lies in its type at the restored constant values ` V ` ( krecty
at each former with kfam's facts, its conversion map's bound variables
renamed back for krecty's ` $d ` ).  kvrr: ` V ` and ` T' ` agree at a
recursor's name.  krstss: krstsem at the level valuation ` s ` itself.
knrent: for every former ` e ` , level valuation and tail, the value of
` T' ` at the recursor's name lies in the restored recursor type
` ( ( KRst ` ( D KMrt e ) ) ` <. (/) , M' >. ) ` at ` T' ` (closedness of
the recursor type, ` krstss ` and ` V = TT ( M' , T' ) ` ), under a context
that mentions no level valuation.  Writes k86a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16c import KIl
from k33a import split_tree
from k41h import NF, Mm, Ks, Os, Ie
from k44m import grp
from k71b import DQ, TM, TC, TT, TR, KIv, KRSTSEM_H, KRSTSEM_C
from k74a import KRECTY_H, KRECTY_C, HN
from k81c import M0, YTI, YREN, YTA
from k82b import H_NR, H_DR, G_R
from k82c import TTp, H_MD, H_RF, DXb, H_85
from k85d import RT1
from k85e import KFAM_H, KFAM_C, FAMB, KRt, EQ, VN, RO
from kalpha import alpha
import k85g
import kquant
del kh.L[:]

assert kquant.VTT1 == k85g.VTT1 and kquant.G_R1 == k85g.G_R1 and kquant.VTT == k85g.VTT
VTT, VTT1 = kquant.VTT, kquant.VTT1
LS = "( L\" ` s )"
ML = {"L'": LS}
LQ = "( L\" ` s ) = L'"
RTt = lambda t: tinst(RT1, {"t1": t})
RTYB = lambda t: "( ( V ` ( R ` %s ) ) ` s ) e. %s" % (t, KIl(RTt(t), R0, "s", "V"))
RTYA = "A. t1 e. %s %s" % (NF, RTYB("t1"))
KNRTY_H = KFAM_H
mRv = lambda t: {"E": t, "G": "( ( U ` ( R ` %s ) ) ` s )" % t, "L": "( L' ` %s )" % t}
M0i = dict(M0, **{"Y'": YTI})
_KDV = ["a", "b", "d0", "d1", "e", "e0", "h'", "h0", "i", "i1", "j", "j1", "k", "l0", "n", "o", "q", "r", "r0", "r1", "t", "t0", "t1", "u", "u1", "v", "v0", "w", "w0", "x", "x'", "y", "y'", "y0", "z0"]


def gen_knrty():
    p = P("knrty", "v1: at a level valuation, the restored recursor of every former of the auxiliary block lies in its type at the restored constant values.")
    c = Ctx(p, KNRTY_H)
    used = set(c.H.split()) | set(RTYA.split()) | set(tstr(KRECTY_H).split()) | set(KRECTY_C.split())
    TV = [v for v in ("f1", "g0", "q0", "g1", "h1", "k0", "m0", "p1") if v not in used and v not in _KDV][0]
    fam = kasm.apply(p, c, "kfam", KFAM_H, KFAM_C, {})
    al, ya = alpha(p, YTI, YREN)
    assert ya == YTA

    def prove(c2):
        ch = [c.H, c2.H]
        tN = c2.get("%s e. %s" % (TV, NF))
        mt = {"t1": TV}
        fb = rsp_at(p, c2, "t1", TV, NF, lambda t: tinst(FAMB, {"t1": t}), up(p, fam, KFAM_C, ch), tN)
        KRtv = tinst(KRt, mt)
        REST = tinst("( %s /\\ %s /\\ %s )" % (EQ, VN, RO), mt)
        assert tinst(FAMB, mt) == "( %s /\\ %s )" % (tstr(KRtv), REST)
        kr = c2.st("simpld", [fb], tstr(KRtv))
        lv = split_tree(p, c2, kr, KRtv)
        KRa = tinst(tinst(KRECTY_H, mRv(TV)), M0)
        KRi = tinst(tinst(KRECTY_H, mRv(TV)), M0i)
        assert leaves(KRa) == leaves(KRtv)
        ai = c2.st("eqcomd", [c2.st("a1i", [al], "%s = %s" % (YTI, YTA))], "%s = %s" % (YTA, YTI))
        ia = c2.st("a1i", [al], "%s = %s" % (YTI, YTA))
        facts = {}
        nd = 0
        for xa, xi in zip(leaves(KRa), leaves(KRi)):
            if xa == xi:
                facts[xi] = lv[xa]
            else:
                nd += 1
                r_, rs = rw(p, c2, lv[xa], xa, ai, YTA, YTI)
                assert rs == xi
                facts[xi] = r_
        assert nd == 1
        KCi = tinst(tinst(KRECTY_C, mRv(TV)), M0i)
        ty = kasm.apply(p, c2, "krecty", KRi, KCi, facts)
        ty2, KCa = rw(p, c2, ty, KCi, ia, YTI, YTA)
        assert KCa == tinst(tinst(KRECTY_C, mRv(TV)), M0)
        rest = c2.st("simprd", [fb], REST)
        EQv = tinst(EQ, mt)
        eq = c2.st("simp1d", [rest], EQv)
        lhs, rhs = EQv.split(" = ", 1)
        assert lhs == "( ( V ` ( R ` %s ) ) ` s )" % TV and KCa == "%s e. %s" % (rhs, KIl(RTt(TV), R0, "s", "V"))
        return c2.st("eqeltrd", [eq, ty2], RTYB(TV))
    ral_intro(p, c, "t1", TV, NF, RTYB, prove)
    p.done()


RR = "( R ` t1 )"
KVRR_H = (("V = %s" % TTp, H_MD), (H_RF, H_DR), (H_NR, "t1 e. %s" % NF))
KVRR_C = "( V ` %s ) = ( T' ` %s )" % (RR, RR)


def gen_kvrr():
    p = P("kvrr", "The restored constant values of the nested step agree with the new model at the recursor of a former.")
    c = Ctx(p, KVRR_H)
    g = c.get
    used = set(c.H.split()) | set(KVRR_C.split())
    EV, JV = [v for v in ("e0", "f1", "g0", "g1", "h0", "h1", "q0", "r0") if v not in used][:2]
    tN = g("t1 e. %s" % NF)
    rO = rsp_at(p, c, "e", "t1", NF, lambda e: "( R ` %s ) e. _om" % e, g(H_NR), tN)
    EB = lambda e: "( -. %s e. N /\\ %s = %s )" % (e, RR, Ie(e))
    JB = lambda j: "( -. %s e. N /\\ %s = %s )" % (Os(j), RR, Ks(j))
    rf = rsp_at(p, c, "j", "t1", NF, lambda j: "A. k e. %s -. ( R ` %s ) = %s" % (NF, j, Ie("k")), g(H_RF), tN)
    rd = rsp_at(p, c, "j", "t1", NF, lambda j: "A. k e. %s -. ( R ` %s ) = %s" % (Mm, j, Ks("k")), g(H_DR), tN)

    def pe(ce):
        ne = rsp_at(p, ce, "k", EV, NF, lambda k: "-. %s = %s" % (RR, Ie(k)), up(p, rf, "A. k e. %s -. %s = %s" % (NF, RR, Ie("k")), [c.H, ce.H]), ce.get("%s e. %s" % (EV, NF)))
        return ce.st("intnand", [ne], "-. %s" % EB(EV))

    def pj(cj):
        ne = rsp_at(p, cj, "k", JV, Mm, lambda k: "-. %s = %s" % (RR, Ks(k)), up(p, rd, "A. k e. %s -. %s = %s" % (Mm, RR, Ks("k")), [c.H, cj.H]), cj.get("%s e. %s" % (JV, Mm)))
        return cj.st("intnand", [ne], "-. %s" % JB(JV))
    na = ral_intro(p, c, "e", EV, NF, lambda e: "-. %s" % EB(e), pe)
    nb = ral_intro(p, c, "j", JV, Mm, lambda j: "-. %s" % JB(j), pj)
    EA, EJ = "E. e e. %s %s" % (NF, EB("e")), "E. j e. %s %s" % (Mm, JB("j"))
    nA = c.st("sylib", [na, p.st("ralnex", [], "( A. e e. %s -. %s <-> -. %s )" % (NF, EB("e"), EA))], "-. %s" % EA)
    nB = c.st("sylib", [nb, p.st("ralnex", [], "( A. j e. %s -. %s <-> -. %s )" % (Mm, JB("j"), EJ))], "-. %s" % EJ)
    DX = DXb(RR)
    assert DX == "( %s \\/ %s )" % (EA, EJ)
    nD = c.st("sylibr", [c.st("jca", [nA, nB], "( -. %s /\\ -. %s )" % (EA, EJ)), p.st("ioran", [], "( -. %s <-> ( -. %s /\\ -. %s ) )" % (DX, EA, EJ))], "-. %s" % DX)
    rs = p.st("rspcv", [p.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (RR, DXb("k"), DX))], "( %s e. dom M' -> ( %s -> %s ) )" % (RR, H_MD, DX))
    imc = c.st("syl", [g(H_MD), p.st("com12", [rs], "( %s -> ( %s e. dom M' -> %s ) )" % (H_MD, RR, DX))], "( %s e. dom M' -> %s )" % (RR, DX))
    nd = c.st("mtod", [nD, imc], "-. %s e. dom M'" % RR)
    IFo = lambda o: "if ( %s e. dom M' , ( s e. %s |-> ( ( KI ` ( M' ` %s ) ) ` <. s , <. %s , T' >. >. ) ) , ( T' ` %s ) )" % (o, D1, o, R0, o)
    assert TTp == "( o e. _om |-> %s )" % IFo("o")
    ifV = p.st("ifex", [p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "( s e. %s |-> ( ( KI ` ( M' ` %s ) ) ` <. s , <. %s , T' >. >. ) ) e. _V" % (D1, RR, R0)), p.st("fvex", [], "( T' ` %s ) e. _V" % RR)], "%s e. _V" % IFo(RR))
    fv = c.st("syl", [rO, p.st("fvmpt", [p.st("!cong", [], "( o = %s -> %s = %s )" % (RR, IFo("o"), IFo(RR))), p.st("eqid", [], "%s = %s" % (TTp, TTp)), ifV], "( %s e. _om -> ( %s ` %s ) = %s )" % (RR, TTp, RR, IFo(RR)))],
              "( %s ` %s ) = %s" % (TTp, RR, IFo(RR)))
    v1 = c.st("eqtrd", [c.st("fveq1d", [g("V = %s" % TTp)], "( V ` %s ) = ( %s ` %s )" % (RR, TTp, RR)), fv], "( V ` %s ) = %s" % (RR, IFo(RR)))
    c.st("eqtrd", [v1, c.st("iffalsed", [nd], "%s = ( T' ` %s )" % (IFo(RR), RR))], KVRR_C)
    p.done()


KSS_H = (("M e. %s" % DQ, TM, TC), ("T e. %s" % D3, "A e. KEx", "R e. %s" % D2), "s e. %s" % D1)
KSSb = lambda z: "%s = %s" % (KIv(TR("A"), z, "R", "T"), KIv("A", z, "R", TT))
KSS_C = KSSb("s")


def gen_krstss():
    p = P("krstss", "krstsem at the level valuation ` s ` , the bound level variable of the updated constant values.")
    c = Ctx(p, KSS_H)
    ZV = "k1"
    assert ZV not in set(c.H.split()) | set(KSS_C.split())
    c2 = Ctx(p, (c.t, "%s e. %s" % (ZV, D1)))
    mz = {"S": ZV}
    e = kasm.apply(p, c2, "krstsem", tinst(KRSTSEM_H, mz), tinst(KRSTSEM_C, mz), {})
    assert tinst(KRSTSEM_C, mz) == KSSb(ZV)
    r = p.st("ralrimiva", [e], "( %s -> A. %s e. %s %s )" % (c.H, ZV, D1, KSSb(ZV)))
    rsp_at(p, c, ZV, "s", D1, KSSb, r, c.get("s e. %s" % D1))
    p.done()


TRp = lambda x: "( ( KRst ` %s ) ` <. (/) , M' >. )" % x
KRTe = lambda e: "( D KMrt %s )" % e
KNREb = lambda e, s_, f_: "( ( T' ` ( R ` %s ) ) ` %s ) e. %s" % (e, s_, KIl(TRp(KRTe(e)), f_, s_, "T'"))
KNRE = lambda e: "A. s e. %s A. f e. %s %s" % (D1, D2, KNREb(e, "s", "f"))
KNRENT_C = "A. e e. %s %s" % (NF, KNRE("e"))
CLR = "A. t1 e. %s %s" % (NF, CL(RT1, "(/)"))
TMp, TCp = tinst(TM, {"M": "M'"}), tinst(TC, {"M": "M'"})
assert TMp == H_85
_LF = leaves(KFAM_H)
assert LQ in _LF and "s e. %s" % D1 in _LF and VTT in _LF and G_R in _LF
NCT_R, SPEC_R = kquant.quantify(_LF, ML, [LQ, "s e. %s" % D1])
_EXTRA = ["M' e. %s" % DQ, TCp, "T' e. %s" % D3, CLR] + [l for l in leaves(KVRR_H) if l != "t1 e. %s" % NF]
for _l in _EXTRA:
    _q = VTT1 if _l == VTT else _l
    if _q not in NCT_R:
        NCT_R.append(_q)
KNRENT_H = grp(NCT_R)
Z1t = [l for l in _LF if l.startswith("A. t1 e. %s ( %s e. KEx /\\ " % (NF, RT1))]
assert len(Z1t) == 1
Z1A = Z1t[0]


def gen_knrent():
    p = P("knrent", "v1: the entries of the restored recursors of a nested block (the auxiliary recursor types restored by ` KRst ` with the templates ` M' ` ) hold at the new model ` T' ` .")
    c = Ctx(p, KNRENT_H)
    assert "s" not in c.H.split()
    used = set(c.H.split()) | set(KNRENT_C.split())
    EV = [v for v in ("q1", "p1", "v1", "y1", "g1", "h1") if v not in used][0]
    GS = [v for v in ("y1", "z1", "x1", "v1", "p1") if v not in used and v != EV][0]
    Z1B = Z1A[len("A. t1 e. %s " % NF):]

    def pe(c3):
        eN = c3.get("%s e. %s" % (EV, NF))

        def ps(c4):
            sD = c4.get("s e. %s" % D1)

            def pf(c5):
                ch5 = [c.H, c3.H, c4.H, c5.H]
                gD = c5.get("%s e. %s" % (GS, D2))
                sD5 = up(p, sD, "s e. %s" % D1, [c4.H, c5.H])
                eN5 = up(p, eN, "%s e. %s" % (EV, NF), [c3.H, c4.H, c5.H])
                facts = kquant.supply(p, c5, SPEC_R, ML, sD5)
                facts[tinst(LQ, ML)] = c5.st("a1i", [p.st("eqid", [], "%s = %s" % (LS, LS))], "%s = %s" % (LS, LS))
                facts["s e. %s" % D1] = sD5
                rty = kasm.apply(p, c5, "knrty", tinst(KNRTY_H, ML), RTYA, facts)
                r1 = rsp_at(p, c5, "t1", EV, NF, RTYB, rty, eN5)
                vtt = facts[VTT]
                fv = {VTT: vtt, "%s e. %s" % (EV, NF): eN5}
                vrr = kasm.apply(p, c5, "kvrr", tinst(KVRR_H, {"t1": EV}), tinst(KVRR_C, {"t1": EV}), fv)
                VR, TR_ = "( ( V ` ( R ` %s ) ) ` s )" % EV, "( ( T' ` ( R ` %s ) ) ` s )" % EV
                e1 = c5.st("fveq1d", [vrr], "%s = %s" % (VR, TR_))
                RTv = RTt(EV)
                m1 = c5.st("eqeltrrd", [e1, r1], "%s e. %s" % (TR_, KIl(RTv, R0, "s", "V")))
                z1 = rsp_at(p, c5, "t1", EV, NF, lambda t: tinst(Z1B, {"t1": t}), c5.get(Z1A), eN5)
                rK = c5.st("simpld", [z1], "%s e. KEx" % RTv)
                cl = rsp_at(p, c5, "t1", EV, NF, lambda t: CL(RTt(t), "(/)"), c5.get(CLR), eN5)
                r0 = c5.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
                HY = "( ( %s e. KEx /\\ s e. %s /\\ V e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ %s )" % (RTv, D1, D3, R0, D2, GS, D2, CL(RTv, "(/)"))
                h = c5.st("3jca", [c5.st("3jca", [rK, sD5, c5.get("V e. %s" % D3)], "( %s e. KEx /\\ s e. %s /\\ V e. %s )" % (RTv, D1, D3)), c5.st("jca", [r0, gD], "( %s e. %s /\\ %s e. %s )" % (R0, D2, GS, D2)), cl], HY)
                kd = c5.st("syl", [h, p.st("kdefcl0", [], "( %s -> %s = %s )" % (HY, KIl(RTv, R0, "s", "V"), KIl(RTv, GS, "s", "V")))], "%s = %s" % (KIl(RTv, R0, "s", "V"), KIl(RTv, GS, "s", "V")))
                m2 = c5.st("eleqtrd", [m1, kd], "%s e. %s" % (TR_, KIl(RTv, GS, "s", "V")))
                m3, M3 = rw(p, c5, m2, "%s e. %s" % (TR_, KIl(RTv, GS, "s", "V")), vtt, "V", TTp)
                assert M3 == "%s e. %s" % (TR_, KIl(RTv, GS, "s", TTp))
                mk = {"M": "M'", "T": "T'", "A": RTv, "R": GS}
                fk = {"%s e. KEx" % RTv: rK, "%s e. %s" % (GS, D2): gD, "s e. %s" % D1: sD5}
                ks = kasm.apply(p, c5, "krstss", tinst(KSS_H, mk), tinst(KSS_C, mk), fk)
                assert tinst(KSS_C, mk) == "%s = %s" % (KIl(TRp(RTv), GS, "s", "T'"), KIl(RTv, GS, "s", TTp))
                return c5.st("eleqtrrd", [m3, ks], KNREb(EV, "s", GS))
            return ral_intro(p, c4, "f", GS, D2, lambda f_: KNREb(EV, "s", f_), pf)
        return ral_intro(p, c3, "s", "s", D1, lambda s_: "A. f e. %s %s" % (D2, KNREb(EV, s_, "f")), ps)
    ral_intro(p, c, "e", EV, NF, KNRE, pe)
    p.done()


if __name__ == "__main__":
    gen_knrty()
    gen_kvrr()
    gen_krstss()
    gen_knrent()
    open("k86a.msrc", "w").write("\n".join(kh.L) + "\n")
