#!/usr/bin/env python3
"""Step 4b, recursor (k25, first part): the induction principle of the
coherent trees ( kcoind ): a class containing the constructor's tree
whenever the label is a label and the children are coherent trees in the
class with the root index values their branches ask contains every
coherent tree.  Writes k25a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, up
from k13c import rsp_at
from k24a import LB, BR, RX, CX, WT, CO, CObody, CLO, ROOT
from k24e import co_val

HC = ("S e. %s" % D1, "T e. %s" % D3, "D e. _V")
COt, WTt = CO("D", "S", "T", "Z"), WT("D", "S", "T", "Z")
CH = "( %s i^i H )" % COt
KCOIND_H = ((HC, "Z e. %s" % D2), CLO("D", "S", "T", "Z", CH))
KCOIND_C = "%s C_ H" % COt


def gen_kcoind():
    p = P("kcoind", "Induction over the coherent trees: a class closed under the constructor for coherent children in it contains every coherent tree.")
    c = Ctx(p, KCOIND_H)
    g = c.get
    cl = g(CLO("D", "S", "T", "Z", CH))
    cv = co_val(p, c)
    cob = CObody("D", "S", "T", "Z")
    css = c.st("eqsstrd", [cv, c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (cob, WTt))], "%s C_ %s" % (cob, WTt))], "%s C_ %s" % (COt, WTt))
    chs = c.st("sstrd", [c.st("a1i", [p.st("inss1", [], "%s C_ %s" % (CH, COt))], "%s C_ %s" % (CH, COt)), css], "%s C_ %s" % (CH, WTt))
    chV = c.st("a1i", [p.st("inex1", [p.st("fvex", [], "%s e. _V" % COt)], "%s e. _V" % CH)], "%s e. _V" % CH)
    chP = c.st("mpbird", [chs, c.st("syl", [chV, p.st("elpwg", [], "( %s e. _V -> ( %s e. ~P %s <-> %s C_ %s ) )" % (CH, CH, WTt, CH, WTt))], "( %s e. ~P %s <-> %s C_ %s )" % (CH, WTt, CH, WTt))],
               "%s e. ~P %s" % (CH, WTt))
    c2 = Ctx(p, (c.t, "t e. %s" % COt))
    ch2 = [c.H, c2.H]
    tC = c2.get("t e. %s" % COt)
    tB = c2.st("eleqtrd", [tC, up(p, cv, "%s = %s" % (COt, cob), ch2)], "t e. %s" % cob)
    BODY = lambda u: "( %s -> t e. %s )" % (CLO("D", "S", "T", "Z", u), u)
    assert cob == "{ t e. %s | A. u e. ~P %s %s }" % (WTt, WTt, BODY("u"))
    el = p.st("rabid", [], "( t e. %s <-> ( t e. %s /\\ A. u e. ~P %s %s ) )" % (cob, WTt, WTt, BODY("u")))
    al = c2.st("simprd", [c2.st("sylib", [tB, el], "( t e. %s /\\ A. u e. ~P %s %s )" % (WTt, WTt, BODY("u")))], "A. u e. ~P %s %s" % (WTt, BODY("u")))
    bi = rsp_at(p, c2, "u", CH, "~P %s" % WTt, BODY, al, up(p, chP, "%s e. ~P %s" % (CH, WTt), ch2))
    tin = c2.st("mpd", [up(p, cl, CLO("D", "S", "T", "Z", CH), ch2), bi], "t e. %s" % CH)
    th = c2.st("elin2d", [tin], "t e. H")
    p.st("ssd", [th], "( %s -> %s )" % (c.H, KCOIND_C))
    p.done()


if __name__ == "__main__":
    gen_kcoind()
    open("k25a.msrc", "w").write("\n".join(kh.L) + "\n")
    print("wrote k25a.msrc")
