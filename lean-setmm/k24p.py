#!/usr/bin/env python3
"""Step 4b (k24, sixteenth part): ` kzrd2 ` (a valuation blanked at the
recursive positions is a valuation) and the terms and hypotheses of the
constructor typing ` kvcbtyp ` , which k28p proves with restated semantic
hypotheses ( ` HBR ` there equates branch tuple sets, not binder sets over
different bases).  Writes k24p.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k15d import KIg, LL
from k15c import EVu
from k24a import KXT, SH, KSB, BDy, UT, LB, RP, BR, RX, RXbody, CX, CY, CO, PAR, ROOT, ZR, LAB, CHV, FCb, FIb, VCB, VCBbody, VQ
from k24b import Aa, Pp, Qq, Mm, Co, fo, I_, NN, G3, G3R, UTD3, g3_at
from k24c import HD
from k24i import KLAB_H, KLAB_C, HSEM, SHv, SHw, PF
from k24j import KSPF_H, KSPF_C, Z0 as Z0J
from k24m import KFIBFD_H, KPVPOS_H, KPVPOS_C, DMe
from k24n import (KCHCB_H, KCHCB_C, HBR, SPK, TYK, NMP, AGR, CLA, UIV, BRY, IC, xtsh2)
from k24o import KFCB_H, KCYMK_H, KCYMK_C
from k24h import KSP_H, CONC as KSP_C
from k24n import Wy as Wy_

CJ, fJ = Co("J"), fo("J")
BJ = "( ( KBd ` %s ) ` %s )" % (CJ, Pp)
Bj = BDy(CJ, PF)
Gj = "( c' e. _om |-> ( %s KAg ( KSb ` <. %s , suc c' >. ) ) )" % (Bj, NN)
TYj = lambda kk: "( 1st ` ( 2nd ` ( <. %s , %s >. KTy %s ) ) )" % (Aa, Gj, kk)
XTC = KXT(CJ, PF, "S", R0, "U")
UTt = UT("D", "T")
ZRz = ZR("D", "J", "z")
LABz = LAB("D", "J", "z")
SPJ = ("( ( A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KSp %s ) = %s ) /\\ ( A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( %s +o w ) >. /\\ A. o e. %s ( ( KNm ` ( %s KAg o ) ) ` Y ) = 1o ) )"
       % (NN, Bj, Bj, NN, IC, Pp, Bj, Qq, fJ, NN, Bj))
SRXb = lambda x: "A. i e. %s %s = %s" % (Qq, KIg("( %s KAg i )" % Bj, x, "T"), KIg("( %s KAg i )" % Bj, ZR("D", "J", x), "T"))
SRXa = "A. x e. %s %s" % (XTC, SRXb("x"))
TYJb = lambda x, kk="k'": "A. %s e. %s %s e. %s" % (kk, NN, KIg("( %s ` %s )" % (Gj, kk), x, "T"), KIg(TYj(kk), x, "T"))
TYJa = "A. x e. %s %s" % (XTC, TYJb("x"))
HBRx = lambda x: tsub(HBR, {"z": x})
TYKx = lambda x: tsub(TYK, {"z": x})
HBRa = "A. x e. %s %s" % (XTC, HBRx("x"))
TYKa = "A. x e. %s %s" % (XTC, TYKx("x"))
KVCB_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3),
          (("D e. _V", "J e. %s" % Mm, UTD3), (("%s e. KEx" % Aa, "%s e. _om" % Pp, "%s e. _om" % Qq), KPS(Aa, NN)), (G3, "%s e. KEx" % CJ, KPS(CJ, PF))),
          ((HSEM, (G3R, "%s e. _om" % Mm, CLA), (UIV, ("Y e. ~P _om", AGR, "-. %s e. Y" % I_), NMP)), ((SPJ, SRXa, TYJa), (HBRa, SPK, TYKa))))
KVCB_C = "( %s ` S ) e. %s" % (VCB("D", "J", "T", "U"), KIg(CJ, R0, "U"))
TOKS = set(tstr(KVCB_H).split())
for v_ in ["z", "y", "a", "b", "t", "f", "d", "h"]:
    assert v_ not in TOKS, v_

FC = FCb("D", "J", "S", "T")
FCx = tsub(FC, {"z": "h"})
FI = FIb("D", "S", "T")
FIh = tsub(FI, {"z": "h"})
IFz = FC[len("( z e. %s |-> " % D2):-2]
IFh = FCx[len("( h e. %s |-> " % D2):-2]
FIB = FI[len("( z e. %s |-> " % D2):-2]
FIBh = FIh[len("( h e. %s |-> " % D2):-2]


def gen_kzrd2():
    p = P("kzrd2", "A valuation with ` (/) ` at the recursive positions is a valuation.")
    c = Ctx(p, "z e. %s" % D2)
    zD = c.get("z e. %s" % D2)
    c3 = Ctx(p, (c.t, "v e. _om"))
    zf = c3.st("syl", [up(p, zD, "z e. %s" % D2, [c.H, c3.H]), p.st("elmapi", [], "( z e. %s -> z : _om --> LW )" % D2)], "z : _om --> LW")
    zv = c3.st("ffvelcdmd", [zf, c3.get("v e. _om")], "( z ` v ) e. LW")
    IFv = ZRz[len("( v e. _om |-> "):-2]
    ifl = c3.st("ifcld", [c3.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), zv], "%s e. LW" % IFv)
    zrf = p.st("fmptd", [ifl, p.st("eqid", [], "%s = %s" % (ZRz, ZRz))], "( %s -> %s : _om --> LW )" % (c.H, ZRz))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (ZRz, D2, ZRz))],
              "( %s e. %s <-> %s : _om --> LW )" % (ZRz, D2, ZRz))
    c.st("sylibr", [zrf, em], "%s e. %s" % (ZRz, D2))
    p.done()


if __name__ == "__main__":
    gen_kzrd2()
    open("k24p.msrc", "w").write("\n".join(kh.L) + "\n")
    print("wrote k24p.msrc")
