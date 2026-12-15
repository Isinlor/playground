#!/usr/bin/env python3
"""Step 4b (k35, discharging the semantic hypotheses of the environment
step, structural part): the induction hypotheses of every constructor are
expressions ( kmkj from k30y's ` kclmnr ` , kmkall ), the minor premises
are expressions and the recursor type is an expression with ` NR ` binders
( krtgx , from kclrtr and krtgsh ).  Writes k35a.msrc."""
import inspect
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import up, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub, leaves
from k16b import Mm, Cs, HD_t
import k27a
import k27f
import k30y
import k20d as K20D
import k20e as K20E
from k30y import pick
del kh.L[:]

HDL = list(leaves(HD_t))
MKJ = k27a.MK(k30y.fJ)
assert MKJ == k27f.MKo("J")
KMKJ_L = k30y.KCLMNR_L
KMKJ_H = k30y.KCLMNR_H


def gen_kmkj():
    src = inspect.getsource(k30y.gen_kclmnr)
    src = src.replace("def gen_kclmnr():", "def gen_kmkj():", 1)
    old = 'p = P("kclmnr", "Minor premise ` J ` of the recursor with induction hypotheses is closed below ` P + 1 + J ` (the parameters, the motive and the earlier minor premises) when the constructor\'s type is closed.")'
    assert old in src
    src = src.replace(old, 'p = P("kmkj", "The induction hypotheses of constructor ` J ` of a declaration with recursive fields are expressions.")', 1)
    cut = "    fk = {"
    assert cut in src
    src = src[:src.index(cut)] + "    p.done()\n"
    ns = dict(vars(k30y))
    exec(src, ns)
    ns["gen_kmkj"]()


Z0, Z3 = K20D.Z0, K20E.Z3
MKALL = "A. j' e. %s %s" % (Mm, k27f.MKo("j'"))
SPKA, G3R = k30y.SPKA, k30y.G3R
CLC = "A. j' e. %s %s" % (Mm, CL(Cs("j'"), "(/)"))
KMKALL_L = [l for l in HDL if l not in ("S e. %s" % D1, "T e. %s" % D3)] + [G3R, SPKA, CLC]
KMKALL_H = k30y.grp(KMKALL_L)


def gen_kmkall():
    p = P("kmkall", "The induction hypotheses of every constructor of a declaration with recursive fields are expressions.")
    c = Ctx(p, KMKALL_H)
    toks = set(tstr(c.t).split()) | set(MKALL.split())
    JV, = pick(toks | {"a", "b", "e", "r", "k", "o", "q", "u", "v", "w", "x", "y", "z", "t", "j", "s", "h", "g", "i"}, 1)
    z0 = c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    z3 = c.st("a1i", [p.st("kz3", [], "%s e. %s" % (Z3, D3))], "%s e. %s" % (Z3, D3))

    def pj(c2):
        ch = [c.H, c2.H]
        jM = c2.get("%s e. %s" % (JV, Mm))
        cl = rsp_at(p, c2, "j'", JV, Mm, lambda j: CL(Cs(j), "(/)"), up(p, c.get(CLC), CLC, ch), jM)
        spk = rsp_at(p, c2, "j'", JV, Mm, lambda j: tsub(k30y.SPKp, {"J": j}), up(p, c.get(SPKA), SPKA, ch), jM)
        m = {"J": JV, "S": Z0, "T": Z3}
        return kasm.apply(p, c2, "kmkj", tinst(KMKJ_H, m), tsub(MKJ, m),
                          {"%s e. %s" % (Z0, D1): up(p, z0, "%s e. %s" % (Z0, D1), ch), "%s e. %s" % (Z3, D3): up(p, z3, "%s e. %s" % (Z3, D3), ch),
                           "%s e. %s" % (JV, Mm): jM, CL(Cs(JV), "(/)"): cl, tsub(k30y.SPKp, {"J": JV}): spk})
    ral_intro(p, c, "j'", JV, Mm, k27f.MKo, pj)
    p.done()


RTG2, MNRF, NR = k30y.RTG2, k30y.MNRF, k27f.NR
GGM = k30y.TBg(k27f.GG)
KRTGX_L = [l for l in HDL if l not in ("S e. %s" % D1, "T e. %s" % D3)] + [G3R, SPKA] + list(k30y.CLHL)
KRTGX_H = k30y.grp(KRTGX_L)
KRTGX = "( %s /\\ ( %s e. KEx /\\ %s ) )" % (GGM, RTG2, KPS(RTG2, NR))


def gen_krtgx():
    p = P("krtgx", "The minor premises of a declaration with recursive fields are expressions, and its recursor type is an expression with ` NR ` binders.")
    c = Ctx(p, KRTGX_H)
    z0 = c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    z3 = c.st("a1i", [p.st("kz3", [], "%s e. %s" % (Z3, D3))], "%s e. %s" % (Z3, D3))
    m = {"S": Z0, "T": Z3}
    cr = kasm.apply(p, c, "kclrtr", tinst(k30y.KCLRTR_H, m), tsub(k30y.KCLRTR_C, m), {"%s e. %s" % (Z0, D1): z0, "%s e. %s" % (Z3, D3): z3})
    GGs = tsub(GGM, m)
    assert GGs == GGM
    gg = c.st("simpld", [cr], GGM)
    kr2 = kasm.apply(p, c, "krtgsh", tinst(k27f.HDG_t, {"G": MNRF, "S": Z0, "T": Z3}), tsub(k30y.TBg(k27f.KRTGSH_C), m), {GGM: gg, "%s e. %s" % (Z0, D1): z0, "%s e. %s" % (Z3, D3): z3})
    r1 = c.st("simp1d", [kr2], "( %s e. KEx /\\ %s )" % (RTG2, KPS(RTG2, NR)))
    c.st("jca", [gg, r1], KRTGX)
    p.done()


if __name__ == "__main__":
    gen_kmkj()
    gen_kmkall()
    gen_krtgx()
    open("k35a.msrc", "w").write("\n".join(kh.L) + "\n")
