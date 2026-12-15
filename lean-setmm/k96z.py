#!/usr/bin/env python3
"""v2 copy of Step 4d (k79, twenty-third part): krmiotrw, the restored iota rule ` J `
holds at the restored constant values ` V ` at the tail ` R0 ` :
` kmiogen ` at ` V ` , its per-valuation hypothesis from ` kriow ` at every
rule valuation, whose ` UALL ` is ` kmiouall ` 's conclusion at the
auxiliary model ` U ` (rewritten with ` E = T0 ` and, as ` Pp = (/) ` , the
binder count ` NL = NLr ` ), and whose major premise facts ` HMAJ ` and
` HJQ ` hold at every rule valuation ( ` HMQ ` ).  Writes k96z.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import rw, up
from k13c import rsp_at, ral_intro
from k16c import XTl
from k15b import R0
from k41h import NF, Mm, Pp
from k44b import NL, SPM
from k44f import T0R as T0
from k72a import NFM
from k96a import B0
from k96f import NLr
import k44x
from k96q import HMAJ, HJQ
from k96w import XTU
from k96y import KRIO_H, KRIO_C, UALL, UVb, XTw
from k79v import KMIOG_H, KMIOG_C, PVALL, KIOVb, XT0, PB, _KT, grp
del kh.L[:]

KTW = k92b.KTW

om = lambda x: "%s e. _om" % x
RO, XRm = k44x.RO, k44x.XRm


def repl(t, old, new):
    if isinstance(t, str):
        return new if t == old else t
    return tuple(repl(x, old, new) for x in t)


HMQb = lambda w: "( %s /\\ %s )" % (tinst(HMAJ, {"w0": w}), tinst(HJQ, {"w0": w}))
HMQ = "A. w0 e. %s %s" % (XTw, HMQb("w0"))
WX = "w0 e. %s" % XTw
assert WX in leaves(KRIO_H) and KRIO_H[2][1][1] == (HMAJ, HJQ) and KRIO_H[2][1][2] == UALL
KRIO_R = repl((KRIO_H[0], KRIO_H[1], (KRIO_H[2][0], KRIO_H[2][1][0])), WX, HMQ)
ET = "E = %s" % T0
KMIOT4_H = (KRIO_R, grp(_KT + [om(RO), "R e. _V"]), (ET, PVALL))
KMIOT4_C = tinst(KMIOG_C, {"U": "V"})
XT0V = tinst(XT0, {"U": "V"})
KIOVbV = lambda x: tinst(KIOVb(x), {"U": "V"})
PVALLV = tinst(PVALL, {"U": "V"})
assert PVALLV == "A. %s e. %s %s" % (PB, XT0V, KIOVbV(PB))
assert "U" not in " ".join(_KT).split()
assert R0 == B0 and SPM == "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
_TK = set(tstr(KMIOT4_H).split())
_KRW = ['a', 'b', 'd0', 'd1', 'e', 'e0', 'i', 'i0', 'k', 'l0', 'l1', 'n', 'o', 'p0', 'q', 'r', 't', 't0', 'u', 'u0', 'v', 'w', "x'", 'x0', 'x1', 'y', "y'", 'y0', 'z0', 'z1']
FR_ = [x for x in ["m1", "n1", "j0", "k0", "e1", "f1", "g1", "h1", "k1", "q1", "r1"] if x not in _TK and x not in _KRW][0]


def gen_krmiotrw():
    p = P("krmiotrw", "v2: the restored iota rule ` J ` holds at the restored constant values at the tail ` R0 ` : both sides have the same value, which lies in the value of the rule's type.")
    c = Ctx(p, KMIOT4_H)
    g = c.get
    # the binder counts agree
    pp0, nfO = g("%s = (/)" % Pp), g(om(NF))
    e1 = c.st("oveq1d", [pp0], "( %s +o %s ) = ( (/) +o %s )" % (Pp, NF, NF))
    e2 = c.st("syl", [nfO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (NF, NF, NF))], "( (/) +o %s ) = %s" % (NF, NF))
    e3 = c.st("eqtrd", [e1, e2], "( %s +o %s ) = %s" % (Pp, NF, NF))
    e4 = c.st("oveq1d", [e3], "%s = %s" % (SPM, NFM))
    FJ = NLr[len("( %s +o " % NFM):-2]
    assert NL == "( %s +o %s )" % (SPM, FJ) and NLr == "( %s +o %s )" % (NFM, FJ)
    nleq = c.st("oveq1d", [e4], "%s = %s" % (NL, NLr))
    te = c.st("eqcomd", [g(ET)], "%s = E" % T0)
    # UALL from the rule at every valuation at U
    u1, U1 = rw(p, c, g(PVALL), PVALL, te, T0, "E")
    u2, U2 = rw(p, c, u1, U1, nleq, NL, NLr)
    assert U2 == "A. %s e. %s %s" % (PB, XTU, KIOVb(PB))
    assert KIOVb("r") == UVb("r")
    uall = c.st("sylib", [u2, p.st("cbvralvw", [p.st("!cong", [], "( %s = r -> ( %s <-> %s ) )" % (PB, KIOVb(PB), UVb("r")))], "( %s <-> %s )" % (U2, UALL))], UALL)

    # the rule at every valuation at V ( krio )
    def prove(c2):
        ch = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch)
        fx = c2.get("%s e. %s" % (FR_, XT0V))
        f1, F1 = rw(p, c2, fx, "%s e. %s" % (FR_, XT0V), L2(te, "%s = E" % T0), T0, "E")
        f2, F2 = rw(p, c2, f1, F1, L2(nleq, "%s = %s" % (NL, NLr)), NL, NLr)
        assert F2 == "%s e. %s" % (FR_, XTw)
        hq = rsp_at(p, c2, "w0", FR_, XTw, HMQb, c2.get(HMQ), f2)
        HA, HQ = tinst(HMAJ, {"w0": FR_}), tinst(HJQ, {"w0": FR_})
        KH, KC = tinst(KRIO_H, {"w0": FR_}), tinst(KRIO_C, {"w0": FR_})
        assert KC == KIOVbV(FR_)
        facts = {F2: f2, HA: c2.st("simpld", [hq], HA), HQ: c2.st("simprd", [hq], HQ), UALL: L2(uall, UALL)}
        return kasm.apply(p, c2, "kriow", KH, KC, facts)
    pv = ral_intro(p, c, PB, FR_, XT0V, KIOVbV, prove)
    kasm.apply(p, c, "kmiogen", tinst(KMIOG_H, {"U": "V"}), KMIOT4_C, {PVALLV: pv})
    p.done()


if __name__ == "__main__":
    gen_krmiotrw()
    open("k96z.msrc", "w").write("\n".join(kh.L) + "\n")
