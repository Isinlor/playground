#!/usr/bin/env python3
"""v2 (k93, fifth part): konto1a, ` KTw ` 's onto direction at one value of
an auxiliary former without a Step 4b container (k69c's ` konto1 ` ): for a
fields valuation ` X ` of the recorded constructor ` O ` copied by the
auxiliary constructor ` J ` , with the induction hypothesis for the values
of rank in ` P ` , ` kontow ` gives a fields valuation ` W ` of ` J ` at ` U `
that ` GQ ` converts back to ` X ` , ` kontreea ` a coherent tree of ` J ` 's
former whose image under ` KTw ` is ` <. ( M ` J ) , ( CV_GQ ( fJ , W ) KTu fJ ) >. ` ,
and ` ktueq ` makes that ` <. O , ( X KTu fO ) >. ` .  Writes k93e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13c import rsp_at, ral_intro
from k40c import G3, g3_at
from k41h import Os
from k42d import fJ, Mm, XTh
from k57a import leaves_of
from k63a import D2
from k65c import fO
from k66b import COt, RF, nest
from k92f import CVQ
import k92b
from k93b import KONTOF_CTX
from k93c import KONTOW_H, KONTOW_C, WV2, PB, kontow_qs
from k93d import EXTRA, KONTA_H, KONTA_C
del kh.L[:]

KTW = k92b.KTW
_C = set(leaves_of(KONTOF_CTX))
KONTO1A_H = (KONTOF_CTX, (nest([l for l in EXTRA if l not in _C]), ("-. %s e. N" % Os("J"), "-. %s e. K" % Os("J"))))
KONTOV = "<. O , ( X KTu %s ) >." % fO
KONTO1B = lambda t: "( %s = %s /\\ %s = %s )" % (RF(t), Os("J"), KTW(t), KONTOV)
KONTO1A_C = "E. t e. %s %s" % (COt, KONTO1B("t"))
XB = "x'"
assert XB not in set(tstr(KONTO1A_H).split()) and "H" not in set(tstr(KONTO1A_H).split())


def gen_konto1a():
    p = P("konto1a", "v2: a fields valuation of the recorded constructor copied by an auxiliary constructor whose former has no Step 4b container, whose auxiliary fields' values have preimages by the induction hypothesis, gives a coherent tree of the auxiliary former converting under ` KTw ` to the recorded constructor's value.")
    c = Ctx(p, KONTO1A_H)
    g = c.get
    jM = g("J e. %s" % Mm)
    fOJ = g3_at(p, c, "J", jM, g(G3))[0]
    kw = kasm.apply(p, c, "kontow", KONTOW_H, KONTOW_C, {})
    XTW2 = "%s e. %s" % (WV2, XTh(fJ, "U"))
    kx2 = c.st("simpld", [kw], XTW2)
    allp = c.st("simprd", [kw], "A. k e. %s %s" % (fJ, PB("k")))
    # the constructor's tree at W
    KCB = lambda b: tinst(KONTA_C, {"H": b})
    allk = ral_intro(p, c, XB, XB, XTh(fJ, "U"), KCB, lambda cv: kasm.apply(p, cv, "kontreea", tinst(KONTA_H, {"H": XB}), KCB(XB), {}))
    kt = rsp_at(p, c, XB, WV2, XTh(fJ, "U"), KCB, allk, kx2)
    KTV = "<. ( M ` J ) , ( %s KTu %s ) >." % (CVQ(fJ, WV2), fJ)
    assert KCB(WV2) == "E. t e. %s ( %s = %s /\\ %s = %s )" % (COt, RF("t"), Os("J"), KTW("t"), KTV)
    # its image is O 's value at X
    xD = c.st("simpld", [kontow_qs(p, c)], "X e. %s" % D2)
    TUE = "( %s KTu %s ) = ( X KTu %s )" % (CVQ(fJ, WV2), fJ, fJ)
    tu = c.st("syl21anc", [c.st("jca", [c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % CVQ(fJ, WV2))], "%s e. _V" % CVQ(fJ, WV2)), c.st("elexd", [xD], "X e. _V")],
                               "( %s e. _V /\\ X e. _V )" % CVQ(fJ, WV2)), fOJ, allp,
                          p.st("ktueq", [], "( ( ( ( %s e. _V /\\ X e. _V ) /\\ %s e. _om ) /\\ A. k e. %s %s ) -> %s )" % (CVQ(fJ, WV2), fJ, fJ, PB("k"), TUE))], TUE)
    V2 = "<. O , ( X KTu %s ) >." % fJ
    e1 = c.st("syl", [g("( M ` J ) = O"), p.st("!cong", [], "( ( M ` J ) = O -> %s = <. O , ( %s KTu %s ) >. )" % (KTV, CVQ(fJ, WV2), fJ))], "%s = <. O , ( %s KTu %s ) >." % (KTV, CVQ(fJ, WV2), fJ))
    e2 = c.st("syl", [tu, p.st("!cong", [], "( %s -> <. O , ( %s KTu %s ) >. = %s )" % (TUE, CVQ(fJ, WV2), fJ, V2))], "<. O , ( %s KTu %s ) >. = %s" % (CVQ(fJ, WV2), fJ, V2))
    FOE = "%s = %s" % (fO, fJ)
    e3 = c.st("syl", [c.st("eqcomd", [g(FOE)], "%s = %s" % (fJ, fO)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (fJ, fO, V2, KONTOV))], "%s = %s" % (V2, KONTOV))
    vv = c.st("eqtrd", [c.st("eqtrd", [e1, e2], "%s = %s" % (KTV, V2)), e3], "%s = %s" % (KTV, KONTOV))
    KB1 = lambda t: "( %s = %s /\\ %s = %s )" % (RF(t), Os("J"), KTW(t), KTV)
    bi = c.st("syl", [vv, p.st("!cong", [], "( %s = %s -> ( E. t e. %s %s <-> %s ) )" % (KTV, KONTOV, COt, KB1("t"), KONTO1A_C))], "( E. t e. %s %s <-> %s )" % (COt, KB1("t"), KONTO1A_C))
    c.st("mpbid", [kt, bi], KONTO1A_C)
    p.done()


if __name__ == "__main__":
    gen_konto1a()
    open("k93e.msrc", "w").write("\n".join(kh.L) + "\n")
