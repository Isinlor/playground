#!/usr/bin/env python3
"""Step 4d (k85, second part): agreement of the two stages of the nested
step's model.  kgt2: ` T1 ` is an assignment and ` T' ` agrees with it off
the recursors' names (` kgt ` 's derivation, ` knupdr ` ).  kttag: two
assignments that agree on a set of names ` Y ` give, updated at the names of
templates ` M ` that mention only names in ` Y ` , assignments
` TT ( M , T ) ` that agree on ` Y ` (` kinmo ` ).  Writes k85b.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k71b import TT, IFo, FSo, KIv
import k82b
from k82b import KGT_H, YR1
del kh.L[:]

# kgt2
KGT2_C = "( T1 e. %s /\\ A. o e. %s ( T' ` o ) = ( T1 ` o ) )" % (D3, YR1)
_src = inspect.getsource(k82b.gen_kgt)
_old_head = """    p = P("kgt", "The assignments of the nested step: ` T' ` gives the original constructors their curried values and the recursors their restored values and agrees with Step 4c's model elsewhere.")
"""
_new_head = """    p = P("kgt2", "The first stage ` T1 ` of the nested step's assignment is an assignment, and the second stage ` T' ` agrees with it off the recursors' names.")
"""
_cut = """    tpD, cj2, co2 = c.st("simp1d", [kr2], c2_), c.st("simp2d", [kr2], CJ2), c.st("simp3d", [kr2], CO2)
"""
assert _src.count(_old_head) == 1 and _src.count(_cut) == 1
_src = _src[:_src.index(_cut) + len(_cut)] + """    c.st("jca", [t1D, co2], KGT2_C)
    p.done()
"""
_src = _src.replace(_old_head, _new_head).replace("def gen_kgt():", "def gen_kgt2():")
_ns = dict(vars(k82b))
_ns["KGT2_C"] = KGT2_C
exec(_src, _ns)
gen_kgt2 = _ns["gen_kgt2"]

# kttag
TTm = lambda t: tinst(TT, {"T": t})
NMY = "A. k e. dom M ( ( KNm ` ( M ` k ) ) ` Y ) = 1o"
KTTAG_H = (("A. k e. dom M ( M ` k ) e. KEx", NMY), ("T e. %s" % D3, "U e. %s" % D3), ("Y e. ~P _om", "A. o e. Y ( T ` o ) = ( U ` o )"))
_UT = set(tstr(KTTAG_H).split()) | set(TTm("T").split()) | set(TTm("U").split())
OV, SV = [v for v in ("x", "y", "z", "w", "a", "b", "f", "g") if v not in _UT][:2]
AGO = lambda o: "( %s ` %s ) = ( %s ` %s )" % (TTm("T"), o, TTm("U"), o)
KTTAG_C = "A. %s e. Y %s" % (OV, AGO(OV))


def gen_kttag():
    p = P("kttag", "Two assignments that agree on a set of names, updated at the names of templates mentioning only names in that set, agree on it.")
    c = Ctx(p, KTTAG_H)
    g = c.get
    sT, sU, sY = g("T e. %s" % D3), g("U e. %s" % D3), g("Y e. ~P _om")
    IFt = lambda o, t: tinst(IFo(o), {"T": t})
    FSt = lambda o, t: tinst(FSo(o), {"T": t})
    assert TTm("T") == "( o e. _om |-> %s )" % IFt("o", "T")

    def po(co):
        ch = [c.H, co.H]
        L = lambda lab, st: up(p, lab, st, ch)
        oY = co.get("%s e. Y" % OV)
        yO = co.st("syl", [L(sY, "Y e. ~P _om"), p.st("elpwi", [], "( Y e. ~P _om -> Y C_ _om )")], "Y C_ _om")
        oO = co.st("sseldd", [yO, oY], "%s e. _om" % OV)

        def fv(t):
            ifV = p.st("ifex", [p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % FSt(OV, t)), p.st("fvex", [], "( %s ` %s ) e. _V" % (t, OV))], "%s e. _V" % IFt(OV, t))
            return co.st("syl", [oO, p.st("fvmpt", [p.st("!cong", [], "( o = %s -> %s = %s )" % (OV, IFt("o", t), IFt(OV, t))), p.st("eqid", [], "%s = %s" % (TTm(t), TTm(t))), ifV],
                                          "( %s e. _om -> ( %s ` %s ) = %s )" % (OV, TTm(t), OV, IFt(OV, t)))], "( %s ` %s ) = %s" % (TTm(t), OV, IFt(OV, t)))
        fT, fU = fv("T"), fv("U")
        # a template's name: the templates' values agree by kinmo
        cm = Ctx(p, (co.t, "%s e. dom M" % OV))
        chm = ch + [cm.H]
        Lm = lambda lab, st: up(p, lab, st, chm)
        oM = cm.get("%s e. dom M" % OV)
        mK = rsp_at(p, cm, "k", OV, "dom M", lambda k: "( M ` %s ) e. KEx" % k, cm.get("A. k e. dom M ( M ` k ) e. KEx"), oM)
        mN = rsp_at(p, cm, "k", OV, "dom M", lambda k: "( ( KNm ` ( M ` %s ) ) ` Y ) = 1o" % k, cm.get(NMY), oM)
        KIt = lambda s, t: KIv("( M ` %s )" % OV, s, R0, t)
        cs = Ctx(p, (cm.t, "%s e. %s" % (SV, D1)))
        H6 = "( ( ( M ` %s ) e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` ( M ` %s ) ) ` Y ) = 1o ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ A. o e. Y ( T ` o ) = ( U ` o ) ) )" % (
            OV, OV, SV, D1, R0, D2, D3, D3)
        r0 = cs.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
        Ls = lambda lab, st: up(p, lab, st, [cm.H, cs.H])
        h6 = cs.st("3jca", [cs.st("3jca", [Ls(mK, "( M ` %s ) e. KEx" % OV), cs.get("Y e. ~P _om"), Ls(mN, "( ( KNm ` ( M ` %s ) ) ` Y ) = 1o" % OV)], "( ( M ` %s ) e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` ( M ` %s ) ) ` Y ) = 1o )" % (OV, OV)),
                            cs.st("jca", [cs.get("%s e. %s" % (SV, D1)), r0], "( %s e. %s /\\ %s e. %s )" % (SV, D1, R0, D2)),
                            cs.st("jca", [cs.st("jca", [cs.get("T e. %s" % D3), cs.get("U e. %s" % D3)], "( T e. %s /\\ U e. %s )" % (D3, D3)), cs.get("A. o e. Y ( T ` o ) = ( U ` o )")],
                                  "( ( T e. %s /\\ U e. %s ) /\\ A. o e. Y ( T ` o ) = ( U ` o ) )" % (D3, D3))], H6)
        ks = cs.st("syl", [h6, p.st("kinmo", [], "( %s -> %s = %s )" % (H6, KIt(SV, "T"), KIt(SV, "U")))], "%s = %s" % (KIt(SV, "T"), KIt(SV, "U")))
        assert FSt(OV, "T") == "( s e. %s |-> %s )" % (D1, KIt("s", "T"))
        mq = p.st("mpteq2dva", [ks], "( %s -> ( %s e. %s |-> %s ) = ( %s e. %s |-> %s ) )" % (cm.H, SV, D1, KIt(SV, "T"), SV, D1, KIt(SV, "U")))
        cbT = p.st("cbvmptv", [p.st("!cong", [], "( s = %s -> %s = %s )" % (SV, KIt("s", "T"), KIt(SV, "T")))], "%s = ( %s e. %s |-> %s )" % (FSt(OV, "T"), SV, D1, KIt(SV, "T")))
        cbU = p.st("cbvmptv", [p.st("!cong", [], "( s = %s -> %s = %s )" % (SV, KIt("s", "U"), KIt(SV, "U")))], "%s = ( %s e. %s |-> %s )" % (FSt(OV, "U"), SV, D1, KIt(SV, "U")))
        fs = cm.st("eqtr4d", [cm.st("eqtrd", [cm.st("a1i", [cbT], "%s = ( %s e. %s |-> %s )" % (FSt(OV, "T"), SV, D1, KIt(SV, "T"))), mq],
                                        "%s = ( %s e. %s |-> %s )" % (FSt(OV, "T"), SV, D1, KIt(SV, "U"))), cm.st("a1i", [cbU], "%s = ( %s e. %s |-> %s )" % (FSt(OV, "U"), SV, D1, KIt(SV, "U")))],
                   "%s = %s" % (FSt(OV, "T"), FSt(OV, "U")))
        iT = cm.st("iftrued", [oM], "%s = %s" % (IFt(OV, "T"), FSt(OV, "T")))
        iU = cm.st("iftrued", [oM], "%s = %s" % (IFt(OV, "U"), FSt(OV, "U")))
        am = cm.st("eqtr4d", [cm.st("eqtrd", [cm.st("eqtrd", [Lm(fT, "( %s ` %s ) = %s" % (TTm("T"), OV, IFt(OV, "T"))), iT], "( %s ` %s ) = %s" % (TTm("T"), OV, FSt(OV, "T"))), fs],
                                        "( %s ` %s ) = %s" % (TTm("T"), OV, FSt(OV, "U"))),
                              cm.st("eqtrd", [Lm(fU, "( %s ` %s ) = %s" % (TTm("U"), OV, IFt(OV, "U"))), iU], "( %s ` %s ) = %s" % (TTm("U"), OV, FSt(OV, "U")))], AGO(OV))
        # another name: the assignments agree there
        cn = Ctx(p, (co.t, "-. %s e. dom M" % OV))
        chn = ch + [cn.H]
        Ln = lambda lab, st: up(p, lab, st, chn)
        nM = cn.get("-. %s e. dom M" % OV)
        jT = cn.st("iffalsed", [nM], "%s = ( T ` %s )" % (IFt(OV, "T"), OV))
        jU = cn.st("iffalsed", [nM], "%s = ( U ` %s )" % (IFt(OV, "U"), OV))
        ag = rsp_at(p, cn, "o", OV, "Y", lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), cn.get("A. o e. Y ( T ` o ) = ( U ` o )"), up(p, oY, "%s e. Y" % OV, [co.H, cn.H]))
        an = cn.st("eqtr4d", [cn.st("eqtrd", [cn.st("eqtrd", [Ln(fT, "( %s ` %s ) = %s" % (TTm("T"), OV, IFt(OV, "T"))), jT], "( %s ` %s ) = ( T ` %s )" % (TTm("T"), OV, OV)), ag],
                                        "( %s ` %s ) = ( U ` %s )" % (TTm("T"), OV, OV)),
                              cn.st("eqtrd", [Ln(fU, "( %s ` %s ) = %s" % (TTm("U"), OV, IFt(OV, "U"))), jU], "( %s ` %s ) = ( U ` %s )" % (TTm("U"), OV, OV))], AGO(OV))
        return p.st("pm2.61dan", [am, an], "( %s -> %s )" % (co.H, AGO(OV)))
    ral_intro(p, c, OV, OV, "Y", AGO, po)
    p.done()


if __name__ == "__main__":
    gen_kgt2()
    gen_kttag()
    open("k85b.msrc", "w").write("\n".join(kh.L) + "\n")
