#!/usr/bin/env python3
"""v3 copy of k97l (k107, eighteenth part): ksemsawp, four of the per-level
hypotheses of krmall0wp at the restored model ` V0 ` , each at every
parameters' valuation ` f1 ` reached at ` V0 ` ( ` HMT ` , the preimages'
typing at the auxiliary fields' targets ` HJ ` , the inverse conversion at
the owner ` HJI ` and the auxiliary fields' facts ` PFH ` ): at each ` f1 ` ,
` khmvwp ` and ` khjiwp ` with ` Z := f1 ` and the preimage map
` ( L' ` f1 ) ` , as k97l at ` R0 ` ; their hypotheses that mention ` Z ` or
` L' ` are hypotheses at every ` f1 ` .  Writes k107r.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import up, rw
from k13c import ral_intro, rsp_at
from k105b import AX
from k41h import NF, Mm, Os, Ie
from k106r import FTe, XNe, BNe, TDe, LLe, TGKe, PFb
from k44m import grp
import k107e
import k107p
import k107q
del kh.L[:]

KTW = k92b.KTW
G97 = k107p.G
KF2_H, KHJI_C, HJIB, LL = G97.KF2_H, G97.KHJI_C, G97.HJIB, G97.LL
KHMVP_H, KHMVP_C, HMTALL, HJVALL, HJVb = k107p.KHMVP_H, k107p.KHMVP_C, k107p.HMTALL, k107p.HJVALL, k107p.HJVb

FL = k107q.FL
V0m = {"V": "V0"}
XTZ0 = tinst(k107e.XTZ("V"), V0m)
ZM = k107e.ZM
PRE = "A. f1 e. %s " % XTZ0
F46, F48, F54, F50 = [tinst(FL[i], V0m) for i in (46, 48, 54, 50)]
MAPF = dict(k107q.M0, V0="V", V="V'", R="R'")
for i, f in ((46, F46), (48, F48), (54, F54), (50, F50)):
    assert tinst(f, MAPF) == k107q.FI[i], i
    assert f.startswith(PRE)
OSALL = "A. o e. %s %s e. %s" % (Mm, Os("o"), NF)
assert OSALL in leaves(KF2_H)
SY50b = lambda e: "( %s /\\ %s /\\ ( %s /\\ %s ) )" % (FTe(e), XNe(e), BNe(e), TDe(e))
SY50 = "A. e e. G %s" % SY50b("e")
PF0b = lambda e: tinst(PFb(e), V0m)
B48 = lambda e: "( -. %s e. N -> A. y' e. %s %s e. %s )" % (TGKe(e), AX("V0", TGKe(e)), LL(TGKe(e), "y'"), AX("U", TGKe(e)))
ZB = lambda s_: tinst(s_, ZM("f1"))
assert F46 == PRE + ZB(HMTALL("V0"))
assert F48 == PRE + ZB("A. e e. G %s" % B48("e"))
assert F54 == PRE + ZB(HJIB(Os("J")))
assert F50 == PRE + ZB("A. e e. G %s" % PF0b("e"))
WIT = {"B": 'S"'}
HB = tinst(KHMVP_H, WIT)
LZ = [l for l in leaves(HB) if set(l.split()) & {"Z", "L'"}]
LO = [l for l in leaves(HB) if not set(l.split()) & {"Z", "L'"}]
for _l in LZ:
    assert "f1" not in _l.split()
ZALLV = lambda l: PRE + tinst(l, ZM("f1"))
KSAP_H = (grp(LO), grp([ZALLV(l) for l in LZ]), ("J e. %s" % Mm, SY50))
KSAP_C = tstr(((F46, F48), (F54, F50)))


def gen_ksemsawp():
    p = P("ksemsawp", "v3: four per-level hypotheses of a restored iota rule at every parameters' valuation ( the auxiliary formers' conversion into the restored model's values, the preimages' typing at the auxiliary fields' targets, the inverse conversion at the owner, the auxiliary fields' facts ) from ` khmvwp ` and ` khjiwp ` .")
    c = Ctx(p, KSAP_H)
    g = c.get
    used = set(c.H.split()) | set(KSAP_C.split())
    EV = [v for v in ("e0", "e1", "q0", "r0") if v not in used][0]
    FV = [v for v in ("m1", "j0", "k0", "g1", "h1", "q1", "r1") if v not in used][0]
    jM = g("J e. %s" % Mm)
    tgD = rsp_at(p, c, "o", "J", Mm, lambda o: "%s e. %s" % (Os(o), NF), g(OSALL), jM)
    ZF = lambda s_: tinst(s_, ZM(FV))

    def at_f(cf):
        """the four bodies at the parameters' valuation FV"""
        chf = [c.H, cf.H]
        fX = cf.get("%s e. %s" % (FV, XTZ0))
        facts = {}
        for l in LZ:
            facts[ZF(l)] = rsp_at(p, cf, "f1", FV, XTZ0, lambda z, l=l: tinst(l, ZM(z)), up(p, g(ZALLV(l)), ZALLV(l), chf), fX)
        hv = kasm.apply(p, cf, "khmvwp", ZF(HB), ZF(tinst(KHMVP_C, WIT)), facts)
        hmt = cf.st("simpld", [hv], ZF(HMTALL("V0")))
        hjv = cf.st("simprd", [hv], ZF(HJVALL("V0")))
        hji = kasm.apply(p, cf, "khjiwp", ZF(tinst(KF2_H, WIT)), ZF(tinst(KHJI_C, WIT)), facts)
        l54 = rsp_at(p, cf, "t", Os("J"), NF, lambda t: ZF(HJIB(t)), hji, up(p, tgD, "%s e. %s" % (Os("J"), NF), chf))

        def facts_e(c2):
            ch = [c.H, cf.H, c2.H]
            eG = c2.get("%s e. G" % EV)
            sy = rsp_at(p, c2, "e", EV, "G", SY50b, up(p, g(SY50), SY50, ch), eG)
            ft = c2.st("simp1d", [sy], FTe(EV))
            xn = c2.st("simp2d", [sy], XNe(EV))
            bt = c2.st("simp3d", [sy], "( %s /\\ %s )" % (BNe(EV), TDe(EV)))
            bn, td = c2.st("simpld", [bt], BNe(EV)), c2.st("simprd", [bt], TDe(EV))
            TG = TGKe(EV)
            hj = rsp_at(p, c2, "t", TG, NF, lambda t: ZF(HJVb("V0", t)), up(p, hjv, ZF(HJVALL("V0")), [cf.H, c2.H]), td)
            c3 = Ctx(p, (c2.t, "-. %s e. N" % TG))
            A_ = ZF("%s e. %s" % (LL(TG, "y'"), AX("U", TG)))
            B_ = ZF("%s = y'" % KTW(LL(TG, "y'")))
            AV = ZF(AX("V0", TG))
            h3 = c3.st("mpd", [c3.get("-. %s e. N" % TG), up(p, hj, ZF(HJVb("V0", TG)), [c2.H, c3.H])], "A. y' e. %s ( %s /\\ %s )" % (AV, A_, B_))
            ri = p.st("ralimi", [p.st("simpl", [], "( ( %s /\\ %s ) -> %s )" % (A_, B_, A_))], "( A. y' e. %s ( %s /\\ %s ) -> A. y' e. %s %s )" % (AV, A_, B_, AV, A_))
            r3 = c3.st("syl", [h3, ri], "A. y' e. %s %s" % (AV, A_))
            b48 = p.st("ex", [r3], "( %s -> %s )" % (c2.H, ZF(B48(EV))))
            return ft, xn, bn, td, b48

        l48 = ral_intro(p, cf, "e", EV, "G", lambda e: ZF(B48(e)), lambda c2: facts_e(c2)[4])

        def p50(c2):
            ft, xn, bn, td, b48 = facts_e(c2)
            TG = TGKe(EV)
            eq = c2.st("eqcomd", [bn], "%s = ( B ` %s )" % (Ie(TG), EV))
            ll, LLs = rw(p, c2, b48, ZF(B48(EV)), eq, Ie(TG), "( B ` %s )" % EV)
            assert LLs == ZF(tinst(LLe(EV), V0m)), LLs[:300]
            xl = c2.st("jca", [xn, ll], "( %s /\\ %s )" % (XNe(EV), LLs))
            bt = c2.st("jca", [bn, td], "( %s /\\ %s )" % (BNe(EV), TDe(EV)))
            return c2.st("3jca", [ft, xl, bt], ZF(PF0b(EV)))
        l50 = ral_intro(p, cf, "e", EV, "G", lambda e: ZF(PF0b(e)), p50)
        B4 = "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % tuple(ZF(b) for b in BODIES)
        return cf.st("jca", [cf.st("jca", [hmt, l48], "( %s /\\ %s )" % (ZF(BODIES[0]), ZF(BODIES[1]))), cf.st("jca", [l54, l50], "( %s /\\ %s )" % (ZF(BODIES[2]), ZF(BODIES[3])))], B4)
    BODIES = (HMTALL("V0"), "A. e e. G %s" % B48("e"), HJIB(Os("J")), "A. e e. G %s" % PF0b("e"))
    B4z = lambda z: "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % tuple(tinst(b, ZM(z)) for b in BODIES)
    a4 = ral_intro(p, c, "f1", FV, XTZ0, B4z, at_f)
    parts = []
    for k, rule in enumerate(("simpll", "simplr", "simprl", "simprr")):
        bk = tinst(BODIES[k], ZM("f1"))
        prj = p.st(rule, [], "( %s -> %s )" % (B4z("f1"), bk))
        parts.append(c.st("syl", [a4, p.st("ralimi", [prj], "( A. f1 e. %s %s -> A. f1 e. %s %s )" % (XTZ0, B4z("f1"), XTZ0, bk))], PRE + bk))
    c.st("jca", [c.st("jca", parts[:2], "( %s /\\ %s )" % (F46, F48)), c.st("jca", parts[2:], "( %s /\\ %s )" % (F54, F50))], KSAP_C)
    p.done()


if __name__ == "__main__":
    gen_ksemsawp()
    open("k107r.msrc", "w").write("\n".join(kh.L) + "\n")
