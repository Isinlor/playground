#!/usr/bin/env python3
"""v3 copy of k97k (k107, sixteenth part): khmvwp, the model facts F1 restated
at the restored model ` V0 ` , at the parameters' valuation ` Z ` : given that
an auxiliary former's value at ` V0 ` applied to ` Z ` is its template's
value at ` Z ` ( ` QTPZ ` ; with ` V0 ` 's value the template curried over
the parameters, this is ` kcuapp ` where ` V0 ` is known) and that an
original former's value is unchanged ( ` QM2 ` ), ` khm1wp ` and ` khjwp `
hold with ` V0 ` 's values in place of the templates' values: these are the
hypotheses ` HMT ` and ` HJ ` of the restored rules at ` Z ` .  Writes
k107p.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from k13b import up, rw
from k13c import ral_intro, rsp_at
from k105b import AX, AXA
from k41h import NF, Ie
from k66b import KIC as KIC1
from k82c import QM2
import k107o
del kh.L[:]

KTW = k92b.KTW
G = k107o.K97G
KF1_H, KF2_H, KHM1_C, KHJ_C, LL = G.KF1_H, G.KF2_H, G.KHM1_C, G.KHJ_C, G.LL

QTPZb = lambda t: "( -. %s e. N -> %s = %s )" % (t, AXA("V0", t), KIC1(t))
QTPZ = "A. t e. %s %s" % (NF, QTPZb("t"))
QM20 = tinst(QM2, {"V": "V0"})
QM2b0 = lambda t: "( %s e. N -> ( V0 ` %s ) = ( U ` %s ) )" % (t, Ie(t), Ie(t))
assert QM20 == "A. t e. %s %s" % (NF, QM2b0("t"))
KHMVP_H = (KF2_H, (QTPZ, QM20))
HMTb = lambda X, t: "( ( -. %s e. N -> A. h' e. %s %s e. %s ) /\\ ( %s e. N -> ( %s ` %s ) = ( U ` %s ) ) )" % (t, AX("U", t), KTW("h'"), AX(X, t), t, X, Ie(t), Ie(t))
HJVb = lambda X, t: "( -. %s e. N -> A. y' e. %s ( %s e. %s /\\ %s = y' ) )" % (t, AX(X, t), LL(t, "y'"), AX("U", t), KTW(LL(t, "y'")))
HMTALL = lambda X: "A. t e. %s %s" % (NF, HMTb(X, "t"))
HJVALL = lambda X: "A. t e. %s %s" % (NF, HJVb(X, "t"))
KHMVP_C = "( %s /\\ %s )" % (HMTALL("V0"), HJVALL("V0"))
BH1 = lambda t: "( -. %s e. N -> A. h' e. %s %s e. ( %s i^i LW ) )" % (t, AX("U", t), KTW("h'"), KIC1(t))
BJ1 = lambda t: "( -. %s e. N -> A. y' e. ( %s i^i LW ) ( %s e. %s /\\ %s = y' ) )" % (t, KIC1(t), LL(t, "y'"), AX("U", t), KTW(LL(t, "y'")))
assert KHM1_C == "A. t e. %s %s" % (NF, BH1("t"))
assert KHJ_C == "A. t e. %s %s" % (NF, BJ1("t"))
assert AX("V0", "t") == "( %s i^i LW )" % AXA("V0", "t")


def gen_khmvwp():
    p = P("khmvwp", "v3: ` khm1wp ` and ` khjwp ` at the restored model ` V0 ` , whose value at an auxiliary former's name applied to the parameters' valuation is its template's value there and at an original former's name is Step 4c's.")
    c = Ctx(p, KHMVP_H)
    g = c.get
    used = set(c.H.split()) | set(KHMVP_C.split())
    TV = [v for v in ("t0", "t1", "e0", "e1", "m0", "q0") if v not in used][0]
    hm1 = kasm.apply(p, c, "khm1wp", KF1_H, KHM1_C, {})
    hj = kasm.apply(p, c, "khjwp", KF2_H, KHJ_C, {})

    def under(cc, lab, B1, tN):
        """from ( cc.H -> ( -. TV e. N -> B1 ) ) and tN : ( cc.H -> QTPZb ( TV ) ) get ( cc.H -> ( -. TV e. N -> B1[KIC:=V0 value] ) )"""
        c3 = Ctx(p, (cc.t, "-. %s e. N" % TV))
        nN = c3.get("-. %s e. N" % TV)
        a3 = c3.st("mpd", [nN, up(p, lab, "( -. %s e. N -> %s )" % (TV, B1), [cc.H, c3.H])], B1)
        e3 = c3.st("mpd", [nN, up(p, tN, QTPZb(TV), [cc.H, c3.H])], "%s = %s" % (AXA("V0", TV), KIC1(TV)))
        e4 = c3.st("eqcomd", [e3], "%s = %s" % (KIC1(TV), AXA("V0", TV)))
        r, B2 = rw(p, c3, a3, B1, e4, KIC1(TV), AXA("V0", TV))
        return p.st("ex", [r], "( %s -> ( -. %s e. N -> %s ) )" % (cc.H, TV, B2)), B2

    def prove_m(c2):
        ch = [c.H, c2.H]
        tD = c2.get("%s e. %s" % (TV, NF))
        tN = rsp_at(p, c2, "t", TV, NF, QTPZb, up(p, g(QTPZ), QTPZ, ch), tD)
        a = rsp_at(p, c2, "t", TV, NF, BH1, up(p, hm1, KHM1_C, ch), tD)
        B1 = "A. h' e. %s %s e. ( %s i^i LW )" % (AX("U", TV), KTW("h'"), KIC1(TV))
        r1, B2 = under(c2, a, B1, tN)
        assert B2 == "A. h' e. %s %s e. %s" % (AX("U", TV), KTW("h'"), AX("V0", TV))
        r2 = rsp_at(p, c2, "t", TV, NF, QM2b0, up(p, g(QM20), QM20, ch), tD)
        return c2.st("jca", [r1, r2], HMTb("V0", TV))
    m = ral_intro(p, c, "t", TV, NF, lambda t: HMTb("V0", t), prove_m)

    def prove_j(c2):
        ch = [c.H, c2.H]
        tD = c2.get("%s e. %s" % (TV, NF))
        tN = rsp_at(p, c2, "t", TV, NF, QTPZb, up(p, g(QTPZ), QTPZ, ch), tD)
        a = rsp_at(p, c2, "t", TV, NF, BJ1, up(p, hj, KHJ_C, ch), tD)
        B1 = "A. y' e. ( %s i^i LW ) ( %s e. %s /\\ %s = y' )" % (KIC1(TV), LL(TV, "y'"), AX("U", TV), KTW(LL(TV, "y'")))
        r1, B2 = under(c2, a, B1, tN)
        assert "( -. %s e. N -> %s )" % (TV, B2) == HJVb("V0", TV)
        return r1
    j = ral_intro(p, c, "t", TV, NF, lambda t: HJVb("V0", t), prove_j)
    c.st("jca", [m, j], KHMVP_C)
    p.done()


if __name__ == "__main__":
    gen_khmvwp()
    open("k107p.msrc", "w").write("\n".join(kh.L) + "\n")
