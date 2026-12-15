#!/usr/bin/env python3
"""Step 4d (k69, fifth part): konto, KTo's onto direction (v1), by induction
on the rank of the value (` tfis2 ` , the step ` konto2 ` ): with the
block-level hypotheses of k69d, every value of an auxiliary former's
template at ` Z ` is ` KTo ` of a coherent tree of the former.  Writes
k69e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from k13b import up
from k13c import rsp_at
from k69b import PRE
from k69d import KONTO_H, KONTO2_H, KONTO_C, IHU, EU, YC, TX, TY
del kh.L[:]

H = tstr(KONTO_H)
PSI = lambda z, y: "( ( rank ` %s ) e. %s -> ( %s -> %s ) )" % (y, z, H, PRE(y))
PHI = lambda z: "A. %s %s" % (YC, PSI(z, YC))
KONTOF = "( %s -> %s )" % (H, KONTO_C)


def gen_konto():
    p = P("konto", "v1: every value of the template of an auxiliary former of the auxiliary block at ` Z ` is ` KTo ` of a coherent tree of the former (` KTo ` onto).")
    # the induction step
    cs = Ctx(p, ("%s e. On" % TX, "A. %s e. %s %s" % (TY, TX, PHI(TY))))
    cr = Ctx(p, (cs.t, ("( rank ` %s ) e. %s" % (EU, TX), KONTO_H)))
    rin = cr.get("( rank ` %s ) e. %s" % (EU, TX))
    ih = rsp_at(p, cr, TY, "( rank ` %s )" % EU, TX, PHI, up(p, cs.get("A. %s e. %s %s" % (TY, TX, PHI(TY))), "A. %s e. %s %s" % (TY, TX, PHI(TY)), [cs.H, cr.H]), rin)
    A_ = "( rank ` %s ) e. ( rank ` %s )" % (YC, EU)
    b1 = p.st("albii", [p.st("bi2.04", [], "( ( %s -> ( %s -> %s ) ) <-> ( %s -> ( %s -> %s ) ) )" % (A_, H, PRE(YC), H, A_, PRE(YC)))],
              "( %s <-> A. %s ( %s -> ( %s -> %s ) ) )" % (PHI("( rank ` %s )" % EU), YC, H, A_, PRE(YC)))
    b2 = p.st("19.21v", [], "( A. %s ( %s -> ( %s -> %s ) ) <-> ( %s -> %s ) )" % (YC, H, A_, PRE(YC), H, IHU(EU)))
    hih = cr.st("sylib", [cr.st("sylib", [ih, b1], "A. %s ( %s -> ( %s -> %s ) )" % (YC, H, A_, PRE(YC))), b2], "( %s -> %s )" % (H, IHU(EU)))
    hl = kasm.build(p, cr, KONTO_H, {})
    ihu = cr.st("mpd", [hl, hih], IHU(EU))
    pre = kasm.apply(p, cr, "konto2", KONTO2_H, PRE(EU), {IHU(EU): ihu})
    ps = p.st("expd", [p.st("ex", [pre], "( %s -> ( ( ( rank ` %s ) e. %s /\\ %s ) -> %s ) )" % (cs.H, EU, TX, H, PRE(EU)))], "( %s -> %s )" % (cs.H, PSI(TX, EU)))
    al = p.st("alrimiv", [ps], "( %s -> A. %s %s )" % (cs.H, EU, PSI(TX, EU)))
    cb = p.st("cbvalvw", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (EU, YC, PSI(TX, EU), PSI(TX, YC)))], "( A. %s %s <-> %s )" % (EU, PSI(TX, EU), PHI(TX)))
    st = p.st("ex", [cs.st("sylib", [al, cb], PHI(TX))], "( %s e. On -> ( A. %s e. %s %s -> %s ) )" % (TX, TY, TX, PHI(TY), PHI(TX)))
    tf = p.st("tfis2", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (TX, TY, PHI(TX), PHI(TY))), st], "( %s e. On -> %s )" % (TX, PHI(TX)))
    # at the successor of the value's rank
    SR = "suc ( rank ` %s )" % EU
    rg = p.st("rgen", [tf], "A. %s e. On %s" % (TX, PHI(TX)))
    son = p.st("ax-mp", [p.st("rankon", [], "( rank ` %s ) e. On" % EU), p.st("onsuc", [], "( ( rank ` %s ) e. On -> %s e. On )" % (EU, SR))], "%s e. On" % SR)
    ps1 = p.st("mp2", [son, rg, p.st("rspcv", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (TX, SR, PHI(TX), PHI(SR)))], "( %s e. On -> ( A. %s e. On %s -> %s ) )" % (SR, TX, PHI(TX), PHI(SR)))], PHI(SR))
    ps2 = p.st("ax-mp", [ps1, p.st("spv", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (YC, EU, PSI(SR, YC), PSI(SR, EU)))], "( %s -> %s )" % (PHI(SR), PSI(SR, EU)))], PSI(SR, EU))
    si = p.st("ax-mp", [p.st("fvex", [], "( rank ` %s ) e. _V" % EU), p.st("sucidg", [], "( ( rank ` %s ) e. _V -> ( rank ` %s ) e. %s )" % (EU, EU, SR))], "( rank ` %s ) e. %s" % (EU, SR))
    hp = p.st("ax-mp", [si, ps2], "( %s -> %s )" % (H, PRE(EU)))
    p.st("alrimiv", [hp], KONTOF)
    p.done()


if __name__ == "__main__":
    gen_konto()
    open("k69e.msrc", "w").write("\n".join(kh.L) + "\n")
