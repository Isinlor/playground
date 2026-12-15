#!/usr/bin/env python3
"""v2 (k98, eleventh part): khcw, the constructor fact ` HC ` of krmall0w for
one constructor ` J ` (k84h's ` khc ` through ` KTw ` ): at a valuation ` e `
of its minor premise ` ( W1 ` J ) ` at Step 4c's model ` U ` , the
constructor's value applied to the fields lies in the owner's value
( ` khci ` ), at an auxiliary owner its image under ` KTw ` is the restored
value applied to the converted fields ( ` khciia ` without a Step 4b
container, ` khciib ` with one), at an original owner it is that value
( ` khciiiw ` ).  The hypotheses particular to each kind of owner are
assumed under the owner's kind.  Writes k98k.msrc."""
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
import k98f
import k98g
import k98j
del kh.L[:]

OJ = k43g.OJ
NOJ, YOJ, KOJ, NKOJ = "-. %s e. N" % OJ, "%s e. N" % OJ, "%s e. K" % OJ, "-. %s e. K" % OJ
_LA, _LB, _S3 = leaves(k98g.KHCIIA_H), leaves(k98g.KHCIIB_H), leaves(k98j.KHCIII_H)
assert NOJ in _LA and NKOJ in _LA and NOJ in _LB and KOJ in _LB
assert not set([NOJ, YOJ, KOJ, NKOJ]) & set(_S3)
_SA = [l for l in _LA if l not in (NOJ, NKOJ)]
_SB = [l for l in _LB if l not in (NOJ, KOJ)]
C0 = [l for l in _SA if l in _SB and l in _S3]
AUXA = [l for l in _SA if l not in C0]
AUXB = [l for l in _SB if l not in C0]
ORGL = [l for l in _S3 if l not in C0]
for _l in leaves(k98g.KHCI1_H):
    assert _l in C0
AUXAT, AUXBT, ORGT = grp(AUXA), grp(AUXB), grp(ORGL)
NA, NB = "( %s /\\ %s )" % (NOJ, NKOJ), "( %s /\\ %s )" % (NOJ, KOJ)
GA = "( %s -> %s )" % (NA, tstr(AUXAT))
GB = "( %s -> %s )" % (NB, tstr(AUXBT))
GO = "( %s -> %s )" % (YOJ, tstr(ORGT))
KHCW_H = (grp(C0), (GA, GB, GO))
XTW = k98f.XTW
X3, X_, Y_ = k98j.X3, k98g.X_, k98g.Y_
AXO = k83e.AXO
HCE = lambda b, e: "( %s e. %s /\\ ( %s -> %s = %s ) /\\ ( %s -> %s = %s ) )" % (X3(e), AXO, NOJ, X_(e), Y_(b, e), YOJ, X3(e), Y_(b, e))
KHCW_C = "A. b e. %s A. a e. %s A. e e. %s %s" % (D2, D2, XTW("a"), HCE("b", "e"))
assert KHCW_C == k98f.HCJ1
assert k98g.KHCII_C == "A. b e. %s A. a e. %s A. e e. %s %s = %s" % (D2, D2, XTW("a"), X_("e"), Y_("b", "e"))


def gen_khcw():
    p = P("khcw", "v2: the constructor fact ` HC ` for one constructor of the auxiliary block: its value at a minor premise valuation's fields lies in its owner's value, and corresponds to the restored value at the converted fields, through ` KTw ` at an auxiliary owner.")
    c = Ctx(p, KHCW_H)
    used = set(c.H.split()) | set(KHCW_C.split())
    BV, AV, EV = [[v for v in cands if v not in used][0] for cands in (("q0", "y0", "z0"), ("d1", "f1", "g1"), ("e0", "e1", "h0"))]
    hci = kasm.apply(p, c, "khci", k98g.KHCI1_H, k98g.KHCI1_C, {})
    KC = k98g.KHCII_C

    def aux_case(nt, nlab, g_, auxt, lemma, H_):
        """( c.H -> ( nt -> KC ) ) from the owner's case nt and its facts"""
        ca = Ctx(p, (c.t, nlab))
        af = ca.st("mpd", [ca.st("jca", [ca.get(nlab[0]), ca.get(nlab[1])], nt), ca.get(g_)], tstr(auxt))
        ca2 = Ctx(p, (ca.t, auxt))
        k2 = kasm.apply(p, ca2, lemma, H_, KC, {})
        k2a = p.st("mpdan", [af, k2], "( %s -> %s )" % (ca.H, KC))
        return p.st("ex", [k2a], "( %s -> ( %s -> %s ) )" % (c.H, nt, KC))
    kA = aux_case(NA, (NOJ, NKOJ), GA, AUXAT, "khciia", k98g.KHCIIA_H)
    kB = aux_case(NB, (NOJ, KOJ), GB, AUXBT, "khciib", k98g.KHCIIB_H)
    # the auxiliary owner, with or without a Step 4b container
    cN = Ctx(p, (c.t, NOJ))
    nO = cN.get(NOJ)
    cNK = Ctx(p, (cN.t, KOJ))
    kb1 = cNK.st("mpd", [cNK.st("jca", [up(p, nO, NOJ, [cN.H, cNK.H]), cNK.get(KOJ)], NB), up(p, kB, "( %s -> %s )" % (NB, KC), [c.H, cN.H, cNK.H])], KC)
    cNN = Ctx(p, (cN.t, NKOJ))
    ka1 = cNN.st("mpd", [cNN.st("jca", [up(p, nO, NOJ, [cN.H, cNN.H]), cNN.get(NKOJ)], NA), up(p, kA, "( %s -> %s )" % (NA, KC), [c.H, cN.H, cNN.H])], KC)
    kN = p.st("pm2.61dan", [kb1, ka1], "( %s -> %s )" % (cN.H, KC))
    k2b = p.st("ex", [kN], "( %s -> ( %s -> %s ) )" % (c.H, NOJ, KC))
    # the original owner
    co = Ctx(p, (c.t, YOJ))
    of = co.st("mpd", [co.get(YOJ), co.get(GO)], tstr(ORGT))
    co2 = Ctx(p, (co.t, ORGT))
    k3 = kasm.apply(p, co2, "khciiiw", k98j.KHCIII_H, k98j.KHCIII_C, {})
    k3a = p.st("mpdan", [of, k3], "( %s -> %s )" % (co.H, k98j.KHCIII_C))
    k3b = p.st("ex", [k3a], "( %s -> ( %s -> %s ) )" % (c.H, YOJ, k98j.KHCIII_C))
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
                h1 = rsp_at(p, c4, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), HCB("e")), L(hci, k98g.KHCI1_C), c4.get("%s e. %s" % (AV, D2)))
                h2 = rsp_at(p, c4, "e", EV, XTW(AV), HCB, h1, c4.get("%s e. %s" % (EV, XTW(AV))))
                RB0 = k83e.RBF(EV)
                FCB = "( %s ` %s )" % (k43g.FCx, RB0)
                t1 = c4.st("eqeltrd", [c4.st("simp2d", [h2], "%s = %s" % (X3(EV), FCB)), c4.st("simp3d", [h2], "%s e. %s" % (FCB, AXO))], "%s e. %s" % (X3(EV), AXO))
                # the auxiliary owner
                cn = Ctx(p, (c4.t, NOJ))
                n1 = cn.st("mpd", [cn.get(NOJ), up(p, k2b, "( %s -> %s )" % (NOJ, KC), ch4 + [cn.H])], KC)
                n2 = at3(cn, n1, HB2)
                t2 = p.st("ex", [n2], "( %s -> ( %s -> %s ) )" % (c4.H, NOJ, HB2(BV, EV)))
                # the original owner
                cy = Ctx(p, (c4.t, YOJ))
                y1 = cy.st("mpd", [cy.get(YOJ), up(p, k3b, "( %s -> %s )" % (YOJ, k98j.KHCIII_C), ch4 + [cy.H])], k98j.KHCIII_C)
                y2 = at3(cy, y1, HB3)
                t3 = p.st("ex", [y2], "( %s -> ( %s -> %s ) )" % (c4.H, YOJ, HB3(BV, EV)))
                return c4.st("3jca", [t1, t2, t3], HCE(BV, EV))
            return ral_intro(p, c3, "e", EV, XTW(AV), lambda e: HCE(BV, e), pe)
        return ral_intro(p, c2, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), HCE(BV, "e")), pa)
    ral_intro(p, c, "b", BV, D2, lambda b: "A. a e. %s A. e e. %s %s" % (D2, XTW("a"), HCE(b, "e")), pb)
    p.done()


if __name__ == "__main__":
    gen_khcw()
    open("k98k.msrc", "w").write("\n".join(kh.L) + "\n")
