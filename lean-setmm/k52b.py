#!/usr/bin/env python3
"""Step 4c, M6 (k52, second part), ported from k35a: the expression facts
that the environment step for a mutual block uses and that follow from the
other admissibility conditions.  ` kmmkj ` (the first part of ` kmclmnr ` ),
` kmmkall ` : the induction hypotheses of every constructor are expressions;
` kmrtgx ` (from ` kmclrtr ` at former ` (/) ` ): the minor premises and the
motives are expressions, and so is former ` (/) ` 's type at the motive's
levels, with the parameters' binders; ` kmperex ` (from ` kmclrtr ` and
` kmrtgsh ` at every former): the per-former leaves of ` kmindexr ` with the
recursor types, from those without.  Writes k52b.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr, CL
from k13b import D1, D3, up
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub, leaves
from k30o import grp
from k33a import split_tree
from k45b import pick
from k41h import NF, Mm, Cs
import k41d
import k41f
import k43e
import k45c
import k45d
import k48a
import k48b
import k51b
import k52a
del kh.L[:]

YE, ZS, ZF, zfs = k52a.YE, k52a.ZS, k52a.ZF, k52a.zfs
TB2 = k45d.TB2
YS = {"Y": YE}
MKJ, MKALL, GG2, GH2 = k41d.MKJ, k43e.MKALL, k43e.GG2, k43e.GH2
assert MKALL == "A. j' e. %s %s" % (Mm, tinst(MKJ, {"J": "j'"}))
SHt = TB2(k41f.KMRTGSH_H)
assert tstr(SHt) == k45d.SHm
_t0 = tinst(SHt, {"E": "(/)"})
A1K, A1P = leaves(_t0)[-2:]
assert tinst(A1K, {"E": "(/)"}) == A1K and "E" not in (A1K + " " + A1P).split()
assert GG2 in leaves(_t0) and GH2 in leaves(_t0)
NF0 = "(/) e. %s" % NF
CLRT_L = [tinst(l, ZS) for l in leaves(k45d.KMCLRTR_H)]
assert CLRT_L[:2] == ZF and CLRT_L[-1] == "E e. %s" % NF
CLRT_L = CLRT_L[2:-1]
# kmmkall
KMMKALL_L = [tsub(l, YS) for l in k45c.KCLMNR_L if l not in ("S e. %s" % D1, "T e. %s" % D3, "J e. %s" % Mm, CL(Cs("J"), "(/)"), k45c.SPKp, k45c.TGF)] + [tsub(x, YS) for x in (k45d.TGFA, k45d.SPKA, k45d.CLCA)]
KMMKALL_H = grp(KMMKALL_L)
# kmrtgx
KMRTGX_L = CLRT_L + [NF0]
KMRTGX_H = grp(KMRTGX_L)
KMRTGX = tstr(grp([GG2, GH2, A1K, A1P]))
# kmperex
CVE, LEX = k48a.CVE, k48b.LEX
E12, E13 = LEX[12], LEX[13]
assert TB2(k41f.R1) == "( %s /\\ %s )" % (E12, E13) and E12 == "%s e. KEx" % TB2(k41f.RTGm)
LEXP = [l for l in LEX if l not in (E12, E13)]
PEREXF = tsub(k48b.PEREX, YS)
PEREXP = tsub("A. %s e. %s %s" % (CVE, NF, k48a.CE(LEXP, CVE)), YS)
KMPEREX_L = CLRT_L + [PEREXP]
KMPEREX_H = grp(KMPEREX_L)
ETUP = lambda ls, w: grp([tsub(tsub(l, {"E": w}), YS) for l in ls])
assert "A. %s e. %s %s" % (CVE, NF, tstr(ETUP(LEX, CVE))) == PEREXF


def gen_kmmkj():
    src = inspect.getsource(k45c.gen_kmclmnr)
    src = src.replace("def gen_kmclmnr():", "def gen_kmmkj():", 1)
    old = 'p = P("kmclmnr", "Minor premise ` J ` of ` df-kmrt ` is closed below the parameters, the motives and the earlier minor premises when the constructor\'s type is closed.")'
    assert old in src
    src = src.replace(old, 'p = P("kmmkj", "The induction hypotheses of constructor ` J ` of a mutual block are expressions.")', 1)
    cut = "    fk = dict(fm)\n"
    assert src.count(cut) == 1
    src = src[:src.index(cut)] + "    p.done()\n"
    ns = dict(vars(k45c))
    exec(src, ns)
    ns["gen_kmmkj"]()


def gen_kmmkall():
    p = P("kmmkall", "The induction hypotheses of every constructor of a mutual block are expressions.")
    c = Ctx(p, KMMKALL_H)
    toks = set(c.H.split()) | set(MKALL.split()) | set("abcdefghijklmnopqrstuvwxyz")
    JV, = pick(toks, 1)
    zf = zfs(p, c)
    TGFA, SPKA, CLCA = [tsub(x, YS) for x in (k45d.TGFA, k45d.SPKA, k45d.CLCA)]

    def pj(c2):
        ch = [c.H, c2.H]
        jM = c2.get("%s e. %s" % (JV, Mm))
        at = lambda X, body: rsp_at(p, c2, "j'", JV, Mm, body, up(p, c.get(X), X, ch), jM)
        cl = at(CLCA, lambda j: CL(Cs(j), "(/)"))
        spk = at(SPKA, lambda j: tsub(tsub(k45c.SPKp, {"J": j}), YS))
        tg = at(TGFA, lambda j: tsub(k45c.TGF, {"J": j}))
        m = {"J": JV, "S": k52a.Z0, "T": k52a.Z3, "Y": YE}
        f = {k_: up(p, v_, k_, ch) for k_, v_ in zf.items()}
        f.update({"%s e. %s" % (JV, Mm): jM, CL(Cs(JV), "(/)"): cl, tinst(k45c.SPKp, m): spk, tinst(k45c.TGF, m): tg})
        return kasm.apply(p, c2, "kmmkj", tinst(k45c.KCLMNR_H, m), tinst(MKJ, m), f)
    ral_intro(p, c, "j'", JV, Mm, lambda j: tinst(MKJ, {"J": j}), pj)
    p.done()


def clrtr_at(p, c, e, el, zf):
    """( c.H -> SHm at former e ) through kmclrtr"""
    mE = dict(ZS, E=e)
    f = dict(zf)
    f["%s e. %s" % (e, NF)] = el
    cr = kasm.apply(p, c, "kmclrtr", tinst(k45d.KMCLRTR_H, mE), tinst(k45d.KMCLRTR_C, mE), f)
    return c.st("simpld", [cr], tinst(k45d.SHm, mE)), mE


def gen_kmrtgx():
    p = P("kmrtgx", "The minor premises and the motives of a mutual block are expressions, and so is the type of former ` (/) ` at the motives' levels, with the parameters' binders.")
    c = Ctx(p, KMRTGX_H)
    sh, mE = clrtr_at(p, c, "(/)", c.get(NF0), zfs(p, c))
    f = split_tree(p, c, sh, tinst(SHt, mE))
    kasm.build(p, c, grp([GG2, GH2, A1K, A1P]), f)
    p.done()


def gen_kmperex():
    p = P("kmperex", "The per-former leaves of ` kmindexr ` : the recursor types are expressions with their binders.")
    c = Ctx(p, KMPEREX_H)
    toks = set(c.H.split()) | set(PEREXF.split()) | set("abcdefghijklmnopqrstuvwxyz")
    XV, = pick(toks, 1)
    zf = zfs(p, c)

    def pf(c2):
        ch = [c.H, c2.H]
        el = c2.get("%s e. %s" % (XV, NF))
        pr = rsp_at(p, c2, CVE, XV, NF, lambda w: tstr(ETUP(LEXP, w)), up(p, c.get(PEREXP), PEREXP, ch), el)
        f = split_tree(p, c2, pr, ETUP(LEXP, XV))
        sh, mE = clrtr_at(p, c2, XV, el, {k_: up(p, v_, k_, ch) for k_, v_ in zf.items()})
        kr = kasm.apply(p, c2, "kmrtgsh", tinst(SHt, mE), tinst(TB2(k41f.KMRTGSH_C), mE), {tinst(k45d.SHm, mE): sh})
        r1 = c2.st("simp1d", [kr], tinst(TB2(k41f.R1), mE))
        e12, e13 = tsub(tsub(E12, {"E": XV}), YS), tsub(tsub(E13, {"E": XV}), YS)
        assert tinst(TB2(k41f.R1), mE) == "( %s /\\ %s )" % (e12, e13)
        f[e12] = c2.st("simpld", [r1], e12)
        f[e13] = c2.st("simprd", [r1], e13)
        return kasm.build(p, c2, ETUP(LEX, XV), f)
    ral_intro(p, c, CVE, XV, NF, lambda w: tstr(ETUP(LEX, w)), pf)
    p.done()


if __name__ == "__main__":
    gen_kmmkj()
    gen_kmmkall()
    gen_kmrtgx()
    gen_kmperex()
    open("k52b.msrc", "w").write("\n".join(kh.L) + "\n")
