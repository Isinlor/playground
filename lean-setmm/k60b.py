#!/usr/bin/env python3
"""Step 4d (k60, second part): the models of the steps with their agreement
facts, for the record of blocks (DESIGN4d.md, piece 2).  kindexg: Step 4a's
extension has a model that agrees with the given one on the environment's
names and gives the type former and the constructors their canonical
values ( ` KVi ` , ` KVc ` ) and the recursor its value (k20e's kindex with
the witness's facts kept); kindexag: the same under Lean's checks (k21c's
kindexa); kmodsg: the same for a structure declaration with its
projections and entries (k57u's kmods); kindexrg, kindexarg: the same for
a declaration with recursive fields (k33b's kindexr, k36c's kindexar);
kmindexrg, kmindexarg: the same for a mutual block (k48b's kmindexr,
k51c's kmindexar); kdefagr: the model of a definition or an opaque
declaration (k6b's update at the new name) agrees with the given one on
the environment's names.  Writes k60b.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from kasm import tsub, tinst, apply
import k20c as K20
import k20d as K20D
import k20e as K20E
import k21c as K21C
import k57u
import k33b
import k36a
import k36b
import kasm
import k48b
import k51a
import k51b
import k6b
from k13c import ral_intro
del kh.L[:]

EXT = K20.EXT
KINDXG = "E. u e. %s ( u KMod %s /\\ %s )" % (D3, EXT, K20D.BODYU("u"))


def gen_kindexg():
    p = P("kindexg", "An environment with a model, extended by an inductive declaration with fresh names that meets the semantic hypotheses, has a model that agrees with the given one on the environment's names and gives the new constants their canonical values.")
    c = Ctx(p, K20E.KINDX_H)
    tD = K20.tD_of(p, c)
    ex = apply(p, c, "kindu", K20D.KINDU_H, K20D.KINDU, {"T e. %s" % D3: tD})
    c2 = Ctx(p, (c.t, "u e. %s" % D3))
    c3 = Ctx(p, (c2.t, K20D.BODYU("u")))
    km = apply(p, c3, "kindmod", tinst(K20.KIND_H, {"U": "u"}), "u KMod %s" % EXT, {})
    BOD = "( u KMod %s /\\ %s )" % (EXT, K20D.BODYU("u"))
    bj = c3.st("jca", [km, c3.get(K20D.BODYU("u"))], BOD)
    e = p.st("ex", [bj], "( %s -> ( %s -> %s ) )" % (c2.H, K20D.BODYU("u"), BOD))
    r = p.st("reximdva", [e], "( %s -> ( %s -> %s ) )" % (c.H, K20D.KINDU, KINDXG))
    c.st("mpd", [ex, r], KINDXG)
    p.done()


def gen_kindexag():
    p = P("kindexag", "An environment with a model, extended by an inductive declaration that passes Lean's checks, has a model that agrees with the given one on the environment's names and gives the new constants their canonical values.")
    c = Ctx(p, K21C.KINDXA_H)
    sem = apply(p, c, "ksems", tinst(K21C.KSEMS_H, {"F": "E"}), K20.SEMS, {})
    apply(p, c, "kindexg", K20E.KINDX_H, KINDXG, {K20.SEMS: sem})
    p.done()


def gen_kindexarg():
    p = P("kindexarg", "The environment extended by an admissible declaration with recursive fields has a model that agrees with the given one on the environment's names and gives the new constants their canonical values.")
    c = Ctx(p, k36b.KADM_H)
    f = dict(k36a.common(p, c))
    f[k36a.SEMTx] = kasm.apply(p, c, "kls0", k36a.KADM0_H, k36a.SEMTx, {})
    f[k36a.HSEMx] = kasm.apply(p, c, "klsx", k36b.KADM_H, k36a.HSEMx, {})
    kasm.apply(p, c, "kindexrg", k33b.KINDXR_H, k33b.KINDXRG(), f)
    p.done()


def gen_kmindexarg():
    p = P("kmindexarg", "The environment extended by an admissible mutual block has a model that agrees with the given one on the environment's names and gives the new constants their canonical values.")
    c = Ctx(p, k51b.KMADM_H)
    f = dict(k51a.mcommon(p, c))
    f[k51a.SEMTx] = kasm.apply(p, c, "kmls0", k51a.KMADM0_H, k51a.SEMTx, {})
    f[k51a.HSEMx] = kasm.apply(p, c, "kmlsx", k51b.KMADM_H, k51a.HSEMx, {})
    kasm.apply(p, c, "kmindexrg", k48b.KMINDXR_H, k48b.KMINDXRG(), f)
    p.done()


def gen_kdefagr():
    TP = k6b.TPf()
    ZF = k6b.ZF()
    DE = "dom ( 1st ` E )"
    CON = "A. o e. %s ( T ` o ) = ( %s ` o )" % (DE, TP)
    p = P("kdefagr", "The model of an environment extended by a definition or an opaque declaration (the given model updated at the new name) agrees with the given one on the environment's names.")
    c = Ctx(p, ("%s C_ _om" % DE, "-. C e. %s" % DE))
    ss, nc = c.get("%s C_ _om" % DE), c.get("-. C e. %s" % DE)

    IFW = "if ( w' = C , %s , ( T ` w' ) )" % ZF

    def prove(c5):
        from k13b import up
        ch = [c.H, c5.H]
        wd = c5.get("w' e. %s" % DE)
        wo = c5.st("sseldd", [up(p, ss, "%s C_ _om" % DE, ch), wd], "w' e. _om")
        ne = c5.st("syl2anc", [wd, up(p, nc, "-. C e. %s" % DE, ch), p.st("nelne2", [], "( ( w' e. %s /\\ -. C e. %s ) -> w' =/= C )" % (DE, DE))], "w' =/= C")
        nq = c5.st("neneqd", [ne], "-. w' = C")
        zex = p.st("mptex", [p.st("ovex", [], "%s e. _V" % k6b.D1)], "%s e. _V" % ZF)
        iex = p.st("ifex", [zex, p.st("fvex", [], "( T ` w' ) e. _V")], "%s e. _V" % IFW)
        fv = p.st("fvmpt", [p.st("!cong", [], "( m = w' -> if ( m = C , %s , ( T ` m ) ) = %s )" % (ZF, IFW)), p.st("eqid", [], "%s = %s" % (TP, TP)), iex], "( w' e. _om -> ( %s ` w' ) = %s )" % (TP, IFW))
        f1 = c5.st("syl", [wo, fv], "( %s ` w' ) = %s" % (TP, IFW))
        f2 = c5.st("iffalsed", [nq], "%s = ( T ` w' )" % IFW)
        return c5.st("eqcomd", [c5.st("eqtrd", [f1, f2], "( %s ` w' ) = ( T ` w' )" % TP)], "( T ` w' ) = ( %s ` w' )" % TP)
    ral_intro(p, c, "o", "w'", DE, lambda o: "( T ` %s ) = ( %s ` %s )" % (o, TP, o), prove)
    p.done()


if __name__ == "__main__":
    gen_kindexg()
    gen_kindexag()
    k57u.gen_kmods("kmodsg", strong=True)
    k33b.gen_kindexr("kindexrg", strong=True)
    gen_kindexarg()
    k48b.gen_kmindexr("kmindexrg", strong=True)
    gen_kmindexarg()
    gen_kdefagr()
    open("k60b.msrc", "w").write("\n".join(kh.L) + "\n")
