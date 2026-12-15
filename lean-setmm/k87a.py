#!/usr/bin/env python3
"""Step 4d (k87, first part): kmindexrh, Step 4c's model with all its facts:
an environment with a model, extended by a mutual block with fresh names that
meets the semantic hypotheses, has a model that agrees with the given one on
the environment's names, gives the new constants their canonical values and
satisfies the per-constructor, per-former and per-level facts of Step 4c's
typing lemmas ( ` PERJ ` , ` PERE ` , ` SEMSR ` at the model; k48b's
kmindexr with these facts, which its proof establishes, in the conclusion).
The nested step takes its auxiliary model from here.  Writes k87a.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
import k48b
from k48b import *
del kh.L[:]

FCTn = "( %s /\\ %s /\\ %s )" % (tsub(PERJ, {"Y": Y_, "U": NV}), tsub(PERE, {"Y": Y_, "U": NV}), tsub(SEMSR, {"Y": Y_, "U": NV}))
MODn = "%s KMod %s" % (NV, EXTM)
KMINDXRH = "E. %s e. %s ( %s /\\ %s /\\ %s )" % (NV, D3, MODn, tsub(BODYUR(NV), {"Y": Y_}), FCTn)

_src = inspect.getsource(k48b.gen_kmindexr)
_reps = [
    ('def gen_kmindexr(name="kmindexr", strong=False):', 'def gen_kmindexrh(name="kmindexrh", strong=True):'),
    ('        p = P(name, "An environment with a model, extended by a mutual block with fresh names that meets the semantic hypotheses, has a model that agrees with the given one on the environment\'s names and gives the new constants their canonical values.")',
     '        p = P(name, "An environment with a model, extended by a mutual block with fresh names that meets the semantic hypotheses, has a model that agrees with the given one on the environment\'s names, gives the new constants their canonical values and satisfies the facts of Step 4c\'s typing lemmas.")'),
    ('    KX = KMINDXRG() if strong else KMINDXR', '    KX = KMINDXRH'),
    ('        bj = c3.st("jca", [km, c3.get(BD_)], "( %s /\\\\ %s )" % (MOD, BD_))\n        e = p.st("ex", [bj], "( %s -> ( %s -> ( %s /\\\\ %s ) ) )" % (c2.H, BD_, MOD, BD_))',
     '        assert FCTn == "( %s /\\\\ %s /\\\\ %s )" % (PERJn, PEREn, SEMn) and MOD == MODn\n        fc = c3.st("3jca", [perj, pere, sem], FCTn)\n        bj = c3.st("3jca", [km, c3.get(BD_), fc], "( %s /\\\\ %s /\\\\ %s )" % (MOD, BD_, FCTn))\n        e = p.st("ex", [bj], "( %s -> ( %s -> ( %s /\\\\ %s /\\\\ %s ) ) )" % (c2.H, BD_, MOD, BD_, FCTn))'),
]
for _o, _n in _reps:
    assert _src.count(_o) == 1, _o[:80]
    _src = _src.replace(_o, _n)
exec(_src)


if __name__ == "__main__":
    gen_kmindexrh()
    open("k87a.msrc", "w").write("\n".join(kh.L) + "\n")
