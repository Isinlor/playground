#!/usr/bin/env python3
"""v2 copy of Step 4d (k86, first part): the entries of the restored recursors in the
nested environment.  knrtyw: at a level valuation, the restored recursor of
every former lies in its type at the restored constant values ` V ` ( krectyw
at each former with kfam's facts, its conversion map's bound variables
renamed back for krecty's ` $d ` ).  kvrr: ` V ` and ` T' ` agree at a
recursor's name.  krstss: krstsem at the level valuation ` s ` itself.
knrentw: for every former ` e ` , level valuation and tail, the value of
` T' ` at the recursor's name lies in the restored recursor type
` ( ( KRst ` ( D KMrt e ) ) ` <. (/) , M' >. ) ` at ` T' ` (closedness of
the recursor type, ` krstss ` and ` V = TT ( M' , T' ) ` ), under a context
that mentions no level valuation.  Writes k99h.msrc."""
import kh
import k92b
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
from k96a import KRECTY_H, KRECTY_C, HN
from k97h import M0, YTI, YREN, YTA
from k97j import H_NR, H_DR, G_R
from k82c import TTp, H_MD, H_RF, DXb, H_85
from k99c import RT1
from k99d import KFAM_H, KFAM_C, FAMB, KRt, EQ, VN, RO
from kalpha import alpha
import k99f
import kquantw
del kh.L[:]

KTW = k92b.KTW

assert kquantw.VTT1 == k99f.VTT1 and kquantw.G_R1 == k99f.G_R1 and kquantw.VTT == k99f.VTT
VTT, VTT1 = kquantw.VTT, kquantw.VTT1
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


def gen_knrtyw():
    p = P("knrtyw", "v2: at a level valuation, the restored recursor of every former of the auxiliary block lies in its type at the restored constant values.")
    c = Ctx(p, KNRTY_H)
    used = set(c.H.split()) | set(RTYA.split()) | set(tstr(KRECTY_H).split()) | set(KRECTY_C.split())
    TV = [v for v in ("f1", "g0", "q0", "g1", "h1", "k0", "m0", "p1") if v not in used and v not in _KDV][0]
    fam = kasm.apply(p, c, "kfamw", KFAM_H, KFAM_C, {})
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
        ty = kasm.apply(p, c2, "krectyw", KRi, KCi, facts)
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


KSS_H = (("M e. %s" % DQ, TM, TC), ("T e. %s" % D3, "A e. KEx", "R e. %s" % D2), "s e. %s" % D1)
KSSb = lambda z: "%s = %s" % (KIv(TR("A"), z, "R", "T"), KIv("A", z, "R", TT))
KSS_C = KSSb("s")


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
NCT_R, SPEC_R = kquantw.quantify(_LF, ML, [LQ, "s e. %s" % D1])
_EXTRA = ["M' e. %s" % DQ, TCp, "T' e. %s" % D3, CLR] + [l for l in leaves(KVRR_H) if l != "t1 e. %s" % NF]
for _l in _EXTRA:
    _q = VTT1 if _l == VTT else _l
    if _q not in NCT_R:
        NCT_R.append(_q)
KNRENT_H = grp(NCT_R)
Z1t = [l for l in _LF if l.startswith("A. t1 e. %s ( %s e. KEx /\\ " % (NF, RT1))]
assert len(Z1t) == 1
Z1A = Z1t[0]


def gen_knrentw():
    p = P("knrentw", "v2: the entries of the restored recursors of a nested block (the auxiliary recursor types restored by ` KRst ` with the templates ` M' ` ) hold at the new model ` T' ` .")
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
                facts = kquantw.supply(p, c5, SPEC_R, ML, sD5)
                facts[tinst(LQ, ML)] = c5.st("a1i", [p.st("eqid", [], "%s = %s" % (LS, LS))], "%s = %s" % (LS, LS))
                facts["s e. %s" % D1] = sD5
                rty = kasm.apply(p, c5, "knrtyw", tinst(KNRTY_H, ML), RTYA, facts)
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
    gen_knrtyw()
    gen_knrentw()
    open("k99h.msrc", "w").write("\n".join(kh.L) + "\n")
