#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), twenty-sixth part:
the telescope of rule ` J ` of the recursor with induction hypotheses is
closed when its body is closed below the rule's binders ( ` kcltlr ` ,
k18c's ` kcltl ` with ` kclrtr ` and ` ktelg ` ); the type and the left
side of the rule are closed expressions ( ` kclryr ` , ` kclrlr ` , k18c's
` kclry ` , ` kclrl ` with ` kryrval ` , ` krlrval ` ).  Writes k30z.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import KPS, trep
import k17a
import k18c
import k27f
import k30b
import k30f
import k30o
import k30y
from k30y import KCLRTR_L, KCLRTR_H, KCLRTR_C, TBg, RTG2, GG, Mm

grp = k30o.grp
NL, SPM = k30b.NL, k30b.SPM
TELR = k30b.TELR
BV = "V"
assert BV not in set(tstr(KCLRTR_H).split())
KCLR_L = KCLRTR_L + ["J e. %s" % Mm]
KCLTLR_L = KCLR_L + ["%s e. KEx" % BV, CL(BV, NL)]
KCLTLR_H = grp(KCLTLR_L)
KCLTLR_C = CL(TELR(BV), "(/)")
KCLRH_H = grp(KCLR_L)
KCLRL_H = grp(KCLR_L + ["R e. _om"])
CLE = k18c.CLE

_XF = {}


def xf(p, c):
    """the facts of kclrtr in the context c (cached; p and c are kept so that their ids stay unique)"""
    k = (id(p), id(c))
    if k not in _XF:
        r = kasm.apply(p, c, "kclrtr", KCLRTR_H, KCLRTR_C, {})
        _XF[k] = (p, c, {TBg(GG): c.st("simpld", [r], TBg(GG)), CL(RTG2, "(/)"): c.st("simprd", [r], CL(RTG2, "(/)"))})
    return _XF[k][2]


def tel_at3(p, c, Y, Yl, fsrc=None):
    from k16a import DM, BD, RC
    KH = tinst(k30b.KTELG_H, {"G": k30y.MNRF, "Y": Y})
    TL = tinst(k30b.TLOUTg, {"G": k30y.MNRF, "Y": Y})
    fx = dict((fsrc or xf)(p, c))
    fx["%s e. KEx" % Y] = Yl
    lab = kasm.apply(p, c, "ktelg", KH, TL, fx)
    T1, T2, T3 = [tinst(x, {"G": k30y.MNRF, "Y": Y}) for x in (k30b.TL1g, k30b.TL2g, k30b.TL3g)]
    t1, t2, t3 = c.st("simp1d", [lab], T1), c.st("simp2d", [lab], T2), c.st("simp3d", [lab], T3)
    X3, LFJ, fJ = k30f.X3, k30f.LFJ, k30y.fJ
    return dict(teq=c.st("simp1d", [t1], "%s = %s" % (TELR(Y), RC(RTG2, SPM, X3(Y)))), x3K=c.st("simp2d", [t1], "%s e. KEx" % X3(Y)), kpX3=c.st("simp3d", [t1], KPS(X3(Y), fJ)),
                tK=c.st("simp1d", [t2], "%s e. KEx" % TELR(Y)), tkp=c.st("simp2d", [t2], KPS(TELR(Y), NL)), tbd=c.st("simp3d", [t2], "%s = %s" % (BD(TELR(Y), NL), Y)),
                tdm=c.st("simp1d", [t3], "A. k e. %s %s = %s" % (SPM, DM(TELR(Y), "k"), DM(RTG2, "k"))), tbs=c.st("simp2d", [t3], "%s = %s" % (BD(TELR(Y), SPM), X3(Y))),
                dmX3=c.st("simp3d", [t3], "A. k e. %s %s = %s" % (fJ, DM(X3(Y), "k"), DM(LFJ, "k"))))


def rtg_at3(p, c, fsrc=None):
    kr = kasm.apply(p, c, "krtgsh", tinst(k27f.HDG_t, {"G": k30y.MNRF}), TBg(k27f.KRTGSH_C), (fsrc or xf)(p, c))
    R1 = "( %s e. KEx /\\ %s )" % (RTG2, KPS(RTG2, k27f.NR))
    r1 = c.st("simp1d", [kr], R1)
    return dict(rtK=c.st("simpld", [r1], "%s e. KEx" % RTG2), kpRT=c.st("simprd", [r1], KPS(RTG2, k27f.NR)))


def tel_cl3(p, c, Y, Yl, clY):
    return kasm.apply(p, c, "kcltlr", tinst(KCLTLR_H, {BV: Y}), CL(TELR(Y), "(/)"), {"%s e. KEx" % Y: Yl, CL(Y, NL): clY})


def _ns():
    ns = dict(vars(k18c))
    ns.update(P=P, RTp=RTG2, TEL=TELR, tel_facts=tel_at3, tel_cl=tel_cl3, rtsh_at=rtg_at3, KCLTLR_H=KCLTLR_H, KCLRH_H=KCLRH_H, KCLRL_H=KCLRL_H, xf=xf, kasm=kasm)
    return ns


def _src_kcltlr():
    src = inspect.getsource(k18c.gen_kcltl)
    src = src.replace("def gen_kcltl():", "def gen_kcltlr():", 1)
    src = src.replace('P("kcltl", "The telescope of rule ` J ` whose body', 'P("kcltlr", "The telescope of rule ` J ` of the recursor with induction hypotheses whose body', 1)
    src = src.replace("    c = Ctx(p, KCLTL_H)", "    c = Ctx(p, KCLTLR_H)", 1)
    a = src.index('    kr = c.st("syl", [g("D e. _V"), p.st("krtp"')
    b = src.index("    kpRS = kps_le_n(")
    src = src[:a] + '    crt = xf(p, c)[CL(RTp, "(/)")]\n' + src[b:]
    src = src.replace('g("Y e. KEx")', 'g("%s e. KEx")' % BV).replace('"Y"', '"%s"' % BV)
    assert "krtp" not in src and "kclrt" not in src and '"Y' not in src
    return src


def gen_kcltlr():
    ns = _ns()
    exec(_src_kcltlr(), ns)
    ns["gen_kcltlr"]()


def _src_rule(name, new, desc_old, desc_new, vals):
    src = inspect.getsource(getattr(k18c, "gen_" + name))
    src = src.replace("def gen_%s():" % name, "def gen_%s():" % new, 1)
    assert desc_old in src
    src = src.replace(desc_old, desc_new, 1)
    for a, b in vals:
        assert a in src, a
        src = src.replace(a, b)
    return src


def gen_kclryr():
    src = _src_rule("kclry", "kclryr", 'P("kclry", "The type of rule ` J ` of the recursor of', 'P("kclryr", "The type of rule ` J ` of the recursor with induction hypotheses of',
                    [('p.st("kryval", [], "( ( D e. _V /\\\\ J e. _om ) -> %s = %s )" % (RY_, RYt))', 'p.st("kryrval", [], "( ( D e. _V /\\\\ J e. _om ) -> %s = %s )" % (RY_, RYt))')])
    ns = _ns()
    ns.update(RY_="( D KRyr J )", RYt=k30b.RYr)
    assert k30b.RYr == TELR(k17a.YBt)
    exec(src, ns)
    ns["gen_kclryr"]()


def gen_kclrlr():
    src = _src_rule("kclrl", "kclrlr", 'P("kclrl", "The left side of rule ` J ` of the recursor named', 'P("kclrlr", "The left side of rule ` J ` of the recursor with induction hypotheses named',
                    [('p.st("krlval", [], "( ( R e. _V /\\\\ D e. _V /\\\\ J e. _om ) -> %s = %s )" % (RL_, RLt("R")))', 'p.st("krlrval", [], "( ( R e. _V /\\\\ D e. _V /\\\\ J e. _om ) -> %s = %s )" % (RL_, RLt("R")))')])
    ns = _ns()
    ns.update(RL_="( ( R KRlr D ) ` J )", RLt=lambda r: trep(k30b.RLr, "R", r))
    assert k30b.RLr == "( ( KPl ` %s ) ` %s )" % (TELR(k17a.LBt("R")), NL)
    exec(src, ns)
    ns["gen_kclrlr"]()


if __name__ == "__main__":
    gen_kcltlr()
    gen_kclryr()
    gen_kclrlr()
    open("k30z.msrc", "w").write("\n".join(kh.L) + "\n")
