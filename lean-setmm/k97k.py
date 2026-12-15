#!/usr/bin/env python3
"""v2 copy of Step 4d (k83, first part): khmvw, the model facts F1 restated at the
restored model ` V0 ` : in ` kontw ` 's context with ` Z = R0 ` and ` L' `
the preimage map, given ` kgv ` 's description of ` V0 ` at the formers'
names ( ` QTP ` : an auxiliary former's value at ` V0 ` is its template's
value at every level valuation; ` QM2 ` : an original former's value is
unchanged), ` khm1w ` and ` khjw ` hold with ` V0 ` 's values in place of the
templates' values.  These are the per-level hypotheses ` HMT ` and ` HJ `
of the restored rules.  Writes k97k.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, up, rw
from k13c import ral_intro, rsp_at
from k95a import AX
from k41h import NF, Ie
from k66b import KIC as KIC1
from k97g import KF1_H, KF2_H, KHM1_C, KHJ_C, LL
from k82c import QTP, QTPb, QM2, KIC as KIC2
del kh.L[:]

KTW = k92b.KTW

QTP0 = tinst(QTP, {"V": "V0"})
QM20 = tinst(QM2, {"V": "V0"})
QTPb0 = lambda t: tinst(QTPb(t), {"V": "V0"})
QM2b0 = lambda t: "( %s e. N -> ( V0 ` %s ) = ( U ` %s ) )" % (t, Ie(t), Ie(t))
assert QM20 == "A. t e. %s %s" % (NF, QM2b0("t"))
assert QTP0 == "A. t e. %s %s" % (NF, QTPb0("t"))
assert KIC2("t", "S") == KIC1("t")
KHMV_H = (KF2_H, (QTP0, QM20))
VS0 = lambda X, t: "( ( ( %s ` %s ) ` S ) i^i LW )" % (X, Ie(t))
HMTb = lambda X, t: "( ( -. %s e. N -> A. h' e. %s %s e. %s ) /\\ ( %s e. N -> ( %s ` %s ) = ( U ` %s ) ) )" % (t, AX("U", t), KTW("h'"), VS0(X, t), t, X, Ie(t), Ie(t))
HJVb = lambda X, t: "( -. %s e. N -> A. y' e. %s ( %s e. %s /\\ %s = y' ) )" % (t, VS0(X, t), LL(t, "y'"), AX("U", t), KTW(LL(t, "y'")))
HMTALL = lambda X: "A. t e. %s %s" % (NF, HMTb(X, "t"))
HJVALL = lambda X: "A. t e. %s %s" % (NF, HJVb(X, "t"))
KHMV_C = "( %s /\\ %s )" % (HMTALL("V0"), HJVALL("V0"))
BH1 = lambda t: "( -. %s e. N -> A. h' e. %s %s e. ( %s i^i LW ) )" % (t, AX("U", t), KTW("h'"), KIC1(t))
BJ1 = lambda t: "( -. %s e. N -> A. y' e. ( %s i^i LW ) ( %s e. %s /\\ %s = y' ) )" % (t, KIC1(t), LL(t, "y'"), AX("U", t), KTW(LL(t, "y'")))
assert KHM1_C == "A. t e. %s %s" % (NF, BH1("t"))
assert KHJ_C == "A. t e. %s %s" % (NF, BJ1("t"))


def gen_khmvw():
    p = P("khmvw", "v2: ` khm1 ` and ` khj ` at the restored model ` V0 ` , whose value at an auxiliary former's name is its template's value and at an original former's name is Step 4c's.")
    c = Ctx(p, KHMV_H)
    g = c.get
    used = set(c.H.split()) | set(KHMV_C.split())
    TV = [v for v in ("t0", "t1", "e0", "e1", "m0", "q0") if v not in used][0]
    hm1 = kasm.apply(p, c, "khm1w", KF1_H, KHM1_C, {})
    hj = kasm.apply(p, c, "khjw", KF2_H, KHJ_C, {})
    sD = g("S e. %s" % D1)

    def vq(cc, chain, tD):
        """( cc.H -> ( -. TV e. N -> ( ( V0 ` Ie TV ) ` S ) = KIC ( TV ) ) )"""
        q = rsp_at(p, cc, "t", TV, NF, QTPb0, up(p, g(QTP0), QTP0, chain), tD)
        c3 = Ctx(p, (cc.t, "-. %s e. N" % TV))
        ch3 = chain + [c3.H]
        XB = lambda x: "( ( V0 ` %s ) ` %s ) = %s" % (Ie(TV), x, KIC2(TV, x))
        q3 = c3.st("mpd", [c3.get("-. %s e. N" % TV), up(p, q, QTPb0(TV), [cc.H, c3.H])], "A. x e. %s %s" % (D1, XB("x")))
        r = rsp_at(p, c3, "x", "S", D1, XB, q3, up(p, sD, "S e. %s" % D1, ch3))
        return p.st("ex", [r], "( %s -> ( -. %s e. N -> %s ) )" % (cc.H, TV, XB("S")))

    def under(cc, lab, B1, tN):
        """from ( cc.H -> ( -. TV e. N -> B1 ) ) and the template equation get ( cc.H -> ( -. TV e. N -> B1[KIC:=V0 value] ) )"""
        c3 = Ctx(p, (cc.t, "-. %s e. N" % TV))
        nN = c3.get("-. %s e. N" % TV)
        a3 = c3.st("mpd", [nN, up(p, lab, "( -. %s e. N -> %s )" % (TV, B1), [cc.H, c3.H])], B1)
        e3 = c3.st("mpd", [nN, up(p, tN, "( -. %s e. N -> ( ( V0 ` %s ) ` S ) = %s )" % (TV, Ie(TV), KIC1(TV)), [cc.H, c3.H])], "( ( V0 ` %s ) ` S ) = %s" % (Ie(TV), KIC1(TV)))
        e4 = c3.st("eqcomd", [e3], "%s = ( ( V0 ` %s ) ` S )" % (KIC1(TV), Ie(TV)))
        r, B2 = rw(p, c3, a3, B1, e4, KIC1(TV), "( ( V0 ` %s ) ` S )" % Ie(TV))
        return p.st("ex", [r], "( %s -> ( -. %s e. N -> %s ) )" % (cc.H, TV, B2)), B2

    def prove_m(c2):
        ch = [c.H, c2.H]
        tD = c2.get("%s e. %s" % (TV, NF))
        tN = vq(c2, ch, tD)
        a = rsp_at(p, c2, "t", TV, NF, BH1, up(p, hm1, KHM1_C, ch), tD)
        B1 = "A. h' e. %s %s e. ( %s i^i LW )" % (AX("U", TV), KTW("h'"), KIC1(TV))
        r1, B2 = under(c2, a, B1, tN)
        assert "( -. %s e. N -> %s )" % (TV, B2) == "( -. %s e. N -> A. h' e. %s %s e. %s )" % (TV, AX("U", TV), KTW("h'"), VS0("V0", TV))
        r2 = rsp_at(p, c2, "t", TV, NF, QM2b0, up(p, g(QM20), QM20, ch), tD)
        return c2.st("jca", [r1, r2], HMTb("V0", TV))
    m = ral_intro(p, c, "t", TV, NF, lambda t: HMTb("V0", t), prove_m)

    def prove_j(c2):
        ch = [c.H, c2.H]
        tD = c2.get("%s e. %s" % (TV, NF))
        tN = vq(c2, ch, tD)
        a = rsp_at(p, c2, "t", TV, NF, BJ1, up(p, hj, KHJ_C, ch), tD)
        B1 = "A. y' e. ( %s i^i LW ) ( %s e. %s /\\ %s = y' )" % (KIC1(TV), LL(TV, "y'"), AX("U", TV), KTW(LL(TV, "y'")))
        r1, B2 = under(c2, a, B1, tN)
        assert "( -. %s e. N -> %s )" % (TV, B2) == HJVb("V0", TV)
        return r1
    j = ral_intro(p, c, "t", TV, NF, lambda t: HJVb("V0", t), prove_j)
    c.st("jca", [m, j], KHMV_C)
    p.done()


if __name__ == "__main__":
    gen_khmvw()
    open("k97k.msrc", "w").write("\n".join(kh.L) + "\n")
