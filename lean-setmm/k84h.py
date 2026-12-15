#!/usr/bin/env python3
"""Step 4d (k84, eighth part): khc, the constructor fact ` HC ` of krmall0
for one constructor ` J ` (v1): at a valuation ` e ` of its minor premise
` ( W1 ` J ) ` at Step 4c's model ` U ` , the constructor's value applied to
the fields lies in the owner's value (` khci ` ), at an auxiliary owner its
conversion is the restored value applied to the converted fields
(` khcii ` ), at an original owner it is that value (` khciii ` ).  The
hypotheses particular to each kind of owner are assumed under the owner's
kind.  Writes k84h.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import D2, up
from k13c import ral_intro, rsp_at
from k44m import grp
import k43g
import k83e
import k84c
import k84d
import k84g
del kh.L[:]

OJ = k43g.OJ
NOJ = "-. %s e. N" % OJ
YOJ = "%s e. N" % OJ
_S2 = [l for l in leaves(k84d.KHCII_H) if l != NOJ]
_S3 = leaves(k84g.KHCIII_H)
assert NOJ in leaves(k84d.KHCII_H) and YOJ not in _S3 and NOJ not in _S3
C0 = [l for l in _S2 if l in _S3]
AUXL = [l for l in _S2 if l not in C0]
ORGL = [l for l in _S3 if l not in C0]
for _l in leaves(k84d.KHCI1_H):
    assert _l in C0
AUXT, ORGT = grp(AUXL), grp(ORGL)
GA = "( %s -> %s )" % (NOJ, tstr(AUXT))
GO = "( %s -> %s )" % (YOJ, tstr(ORGT))
KHC_H = (grp(C0), (GA, GO))
XTW = k84c.XTW
X3, X_, Y_ = k84g.X3, k84d.X_, k84d.Y_
AXO = k83e.AXO
HCE = lambda b, e: "( %s e. %s /\\ ( %s -> %s = %s ) /\\ ( %s -> %s = %s ) )" % (X3(e), AXO, NOJ, X_(e), Y_(b, e), YOJ, X3(e), Y_(b, e))
KHC_C = "A. b e. %s A. a e. %s A. e e. %s %s" % (D2, D2, XTW("a"), HCE("b", "e"))
assert KHC_C == k84c.HCJ1


def gen_khc():
    p = P("khc", "v1: the constructor fact ` HC ` for one constructor of the auxiliary block: its value at a minor premise valuation's fields lies in its owner's value, and corresponds to the restored value at the converted fields, through ` KTo ` at an auxiliary owner.")
    c = Ctx(p, KHC_H)
    g = c.get
    used = set(c.H.split()) | set(KHC_C.split())
    BV, AV, EV = [[v for v in cands if v not in used][0] for cands in (("q0", "y0", "z0"), ("d1", "f1", "g1"), ("e0", "e1", "h0"))]
    hci = kasm.apply(p, c, "khci", k84d.KHCI1_H, k84d.KHCI1_C, {})
    # the auxiliary owner's case
    ca = Ctx(p, (c.t, NOJ))
    af = ca.st("mpd", [ca.get(NOJ), ca.get(GA)], tstr(AUXT))
    ca2 = Ctx(p, (ca.t, AUXT))
    k2 = kasm.apply(p, ca2, "khcii", k84d.KHCII_H, k84d.KHCII_C, {})
    k2a = p.st("mpdan", [af, k2], "( %s -> %s )" % (ca.H, k84d.KHCII_C))
    k2b = p.st("ex", [k2a], "( %s -> ( %s -> %s ) )" % (c.H, NOJ, k84d.KHCII_C))
    # the original owner's case
    co = Ctx(p, (c.t, YOJ))
    of = co.st("mpd", [co.get(YOJ), co.get(GO)], tstr(ORGT))
    co2 = Ctx(p, (co.t, ORGT))
    k3 = kasm.apply(p, co2, "khciii", k84g.KHCIII_H, k84g.KHCIII_C, {})
    k3a = p.st("mpdan", [of, k3], "( %s -> %s )" % (co.H, k84g.KHCIII_C))
    k3b = p.st("ex", [k3a], "( %s -> ( %s -> %s ) )" % (c.H, YOJ, k84g.KHCIII_C))
    HB2 = lambda b, e: "%s = %s" % (X_(e), Y_(b, e))
    HB3 = lambda b, e: "%s = %s" % (X3(e), Y_(b, e))
    HCB = lambda e: tinst(k83e.HCIb(e), {"W": "W1"})

    def at3(cx, lab, body):
        """from lab : ( cx.H -> A. b A. a A. e body ( b , e ) ) get ( cx.H -> body ( BV , EV ) ) in a context with BV , AV , EV"""
        l1 = rsp_at(p, cx, "b", BV, D2, lambda b: "A. a e. %s A. e e. %s %s" % (D2, XTW("a"), body(b, "e")), lab, cx.get("%s e. %s" % (BV, D2)))
        l2 = rsp_at(p, cx, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), body(BV, "e")), l1, cx.get("%s e. %s" % (AV, D2)))
        return rsp_at(p, cx, "e", EV, XTW(AV), lambda e: body(BV, e), l2, cx.get("%s e. %s" % (EV, XTW(AV))))

    def pb(c2):
        def pa(c3):
            def pe(c4):
                ch4 = [c.H, c2.H, c3.H, c4.H]
                L = lambda lab, st: up(p, lab, st, ch4)
                h1 = rsp_at(p, c4, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), HCB("e")), L(hci, k84d.KHCI1_C), c4.get("%s e. %s" % (AV, D2)))
                h2 = rsp_at(p, c4, "e", EV, XTW(AV), HCB, h1, c4.get("%s e. %s" % (EV, XTW(AV))))
                RB0 = k83e.RBF(EV)
                FCB = "( %s ` %s )" % (k43g.FCx, RB0)
                t1 = c4.st("eqeltrd", [c4.st("simp2d", [h2], "%s = %s" % (X3(EV), FCB)), c4.st("simp3d", [h2], "%s e. %s" % (FCB, AXO))], "%s e. %s" % (X3(EV), AXO))
                # the auxiliary owner
                cn = Ctx(p, (c4.t, NOJ))
                n1 = cn.st("mpd", [cn.get(NOJ), up(p, k2b, "( %s -> %s )" % (NOJ, k84d.KHCII_C), ch4 + [cn.H])], k84d.KHCII_C)
                n2 = at3(cn, n1, HB2)
                t2 = p.st("ex", [n2], "( %s -> ( %s -> %s ) )" % (c4.H, NOJ, HB2(BV, EV)))
                # the original owner
                cy = Ctx(p, (c4.t, YOJ))
                y1 = cy.st("mpd", [cy.get(YOJ), up(p, k3b, "( %s -> %s )" % (YOJ, k84g.KHCIII_C), ch4 + [cy.H])], k84g.KHCIII_C)
                y2 = at3(cy, y1, HB3)
                t3 = p.st("ex", [y2], "( %s -> ( %s -> %s ) )" % (c4.H, YOJ, HB3(BV, EV)))
                return c4.st("3jca", [t1, t2, t3], HCE(BV, EV))
            return ral_intro(p, c3, "e", EV, XTW(AV), lambda e: HCE(BV, e), pe)
        return ral_intro(p, c2, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), HCE(BV, "e")), pa)
    ral_intro(p, c, "b", BV, D2, lambda b: "A. a e. %s A. e e. %s %s" % (D2, XTW("a"), HCE(b, "e")), pb)
    p.done()


if __name__ == "__main__":
    gen_khc()
    open("k84h.msrc", "w").write("\n".join(kh.L) + "\n")
