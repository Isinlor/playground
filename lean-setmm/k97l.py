#!/usr/bin/env python3
"""v2 copy of Step 4d (k83, second part): ksemsaw, four of the per-level hypotheses of
the restored rule ` J ` ( ` krmiorsthw ` 's ` HMT ` , the preimages' typing at
the auxiliary fields' targets ` HJ ` , the inverse conversion at the owner
` HJI ` and the auxiliary fields' facts ` PFH ` ) at the restored model ` V0 `
from ` khmvw ` and ` khjiw ` , with the rule telescope's binder facts at the
fields as a hypothesis.  Writes k97l.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import up, rw
from k13c import ral_intro, rsp_at
from k95a import AX
from k41h import NF, Mm, Os, Ie
from k96p import FTe, XNe, BNe, TDe, LLe, TGKe, PFb
from k97g import KF2_H, KHJI_C, HJIB, LL
from k97k import KHMV_H, KHMV_C, HMTALL, HJVALL, HJVb, VS0
import k97f
import k97h
del kh.L[:]

KTW = k92b.KTW

FL = leaves(k97f.KRMH_H)
V0m = {"V": "V0"}
F15, F30, F32, F38 = [tinst(FL[i], V0m) for i in (15, 30, 32, 38)]
MAPF = dict(k97h.M0, V0="V", V="V'", R="R'")
for i, f in ((15, F15), (30, F30), (32, F32), (38, F38)):
    assert tinst(f, MAPF) == k97h.FC[i], i
assert F15 == HMTALL("V0")
OSALL = "A. o e. %s %s e. %s" % (Mm, Os("o"), NF)
assert OSALL in leaves(KF2_H)
SY38b = lambda e: "( %s /\\ %s /\\ ( %s /\\ %s ) )" % (FTe(e), XNe(e), BNe(e), TDe(e))
SY38 = "A. e e. G %s" % SY38b("e")
PF0b = lambda e: tinst(PFb(e), V0m)
assert F38 == "A. e e. G %s" % PF0b("e")
B30 = lambda e: "( -. %s e. N -> A. y' e. %s %s e. %s )" % (TGKe(e), VS0("V0", TGKe(e)), LL(TGKe(e), "y'"), AX("U", TGKe(e)))
assert F30 == "A. e e. G %s" % B30("e")
assert F32 == HJIB(Os("J"))
WIT = {"B": 'S"'}
KSA_H = (tinst(KHMV_H, WIT), ("J e. %s" % Mm, SY38))
KSA_C = tstr(((F15, F30), (F32, F38)))


def gen_ksemsaw():
    p = P("ksemsaw", "v2: four per-level hypotheses of a restored iota rule ( the auxiliary formers' conversion into the restored model's values, the preimages' typing at the auxiliary fields' targets, the inverse conversion at the owner, the auxiliary fields' facts ) from ` khmv ` and ` khji ` .")
    c = Ctx(p, KSA_H)
    g = c.get
    used = set(c.H.split()) | set(KSA_C.split())
    EV = [v for v in ("e0", "e1", "f1", "q0", "r0") if v not in used][0]
    hv = kasm.apply(p, c, "khmvw", tinst(KHMV_H, WIT), tinst(KHMV_C, WIT), {})
    hmt = c.st("simpld", [hv], HMTALL("V0"))
    hjv = c.st("simprd", [hv], HJVALL("V0"))
    hji = kasm.apply(p, c, "khjiw", tinst(KF2_H, WIT), tinst(KHJI_C, WIT), {})
    jM = g("J e. %s" % Mm)
    tgD = rsp_at(p, c, "o", "J", Mm, lambda o: "%s e. %s" % (Os(o), NF), g(OSALL), jM)
    l32 = rsp_at(p, c, "t", Os("J"), NF, HJIB, hji, tgD)

    def facts(c2):
        """the field's binder facts and B30 at EV"""
        ch = [c.H, c2.H]
        eG = c2.get("%s e. G" % EV)
        sy = rsp_at(p, c2, "e", EV, "G", SY38b, up(p, g(SY38), SY38, ch), eG)
        ft = c2.st("simp1d", [sy], FTe(EV))
        xn = c2.st("simp2d", [sy], XNe(EV))
        bt = c2.st("simp3d", [sy], "( %s /\\ %s )" % (BNe(EV), TDe(EV)))
        bn, td = c2.st("simpld", [bt], BNe(EV)), c2.st("simprd", [bt], TDe(EV))
        TG = TGKe(EV)
        hj = rsp_at(p, c2, "t", TG, NF, lambda t: HJVb("V0", t), up(p, hjv, HJVALL("V0"), ch), td)
        c3 = Ctx(p, (c2.t, "-. %s e. N" % TG))
        A_ = "%s e. %s" % (LL(TG, "y'"), AX("U", TG))
        B_ = "%s = y'" % KTW(LL(TG, "y'"))
        h3 = c3.st("mpd", [c3.get("-. %s e. N" % TG), up(p, hj, HJVb("V0", TG), [c2.H, c3.H])], "A. y' e. %s ( %s /\\ %s )" % (VS0("V0", TG), A_, B_))
        ri = p.st("ralimi", [p.st("simpl", [], "( ( %s /\\ %s ) -> %s )" % (A_, B_, A_))], "( A. y' e. %s ( %s /\\ %s ) -> A. y' e. %s %s )" % (VS0("V0", TG), A_, B_, VS0("V0", TG), A_))
        r3 = c3.st("syl", [h3, ri], "A. y' e. %s %s" % (VS0("V0", TG), A_))
        b30 = p.st("ex", [r3], "( %s -> %s )" % (c2.H, B30(EV)))
        return ft, xn, bn, td, b30

    def p30(c2):
        return facts(c2)[4]
    l30 = ral_intro(p, c, "e", EV, "G", B30, p30)

    def p38(c2):
        ft, xn, bn, td, b30 = facts(c2)
        TG = TGKe(EV)
        eq = c2.st("eqcomd", [bn], "%s = ( B ` %s )" % (Ie(TG), EV))
        ll, LLs = rw(p, c2, b30, B30(EV), eq, Ie(TG), "( B ` %s )" % EV)
        assert LLs == tinst(LLe(EV), V0m), LLs[:300]
        xl = c2.st("jca", [xn, ll], "( %s /\\ %s )" % (XNe(EV), LLs))
        bt = c2.st("jca", [bn, td], "( %s /\\ %s )" % (BNe(EV), TDe(EV)))
        return c2.st("3jca", [ft, xl, bt], PF0b(EV))
    l38 = ral_intro(p, c, "e", EV, "G", PF0b, p38)
    c.st("jca", [c.st("jca", [hmt, l30], "( %s /\\ %s )" % (F15, F30)), c.st("jca", [l32, l38], "( %s /\\ %s )" % (F32, F38))], KSA_C)
    p.done()


if __name__ == "__main__":
    gen_ksemsaw()
    open("k97l.msrc", "w").write("\n".join(kh.L) + "\n")
