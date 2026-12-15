#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), fourth part:
` kvrbtr ` : at a valuation ` z' ` reached through the binders of the
recursor type with induction hypotheses, for a coherent tree ` W ` with
the indices of ` z' ` as root index values, equal to the major premise
when the type is not a proposition, the body of the recursor's value at
` z' ` is the W recursion at ` W ` .  The proof is k28o's ` kvrbpt ` with
the value tracked in its three regimes: the major premise itself (Type),
the only coherent tree with those root index values (Prop with large
elimination, ` HLEb ` ), and ` (/) ` (Prop with small elimination, every
value lying in a proposition).  Writes k30d.msrc."""
import inspect
import kh
from kh import P
from k13b import trep
import k28o
from k28o import KVRBPT_H, CYZ, PR, X0, RECz
from kind import tstr

KVRBTR_H = (KVRBPT_H, ("W e. %s" % CYZ, "( -. %s -> %s = W )" % (PR, X0)))
assert " W " not in " %s " % tstr(KVRBPT_H)
KVRBTR_C = "( %s ` z' ) = %s" % (k28o.FRBx, RECz("W"))


def _ins(src, after, text):
    assert after in src, after[:60]
    return src.replace(after, after + text, 1)


def _src():
    src = inspect.getsource(k28o.gen_kvrbpt)
    src = src.replace("def gen_kvrbpt():", "def gen_kvrbtr():", 1)
    a = 'p = P("kvrbpt", "The value of the body of the recursor with induction hypotheses at a valuation reached through its binders lies in "\n          "the recursor type\'s body there.")'
    assert a in src
    src = src.replace(a, 'p = P("kvrbtr", "At a valuation reached through the binders of the recursor type with induction hypotheses, the body of the recursor\'s value is "\n          "the W recursion at a coherent tree with the indices as root index values that is the major premise when the type is not a proposition.")', 1)
    assert "    c = Ctx(p, KVRBPT_H)\n" in src
    src = src.replace("    c = Ctx(p, KVRBPT_H)\n", "    c = Ctx(p, KVRBTR_H)\n    wC, xw0 = c.get(\"W e. %s\" % CYZ), c.get(\"( -. %s -> %s = W )\" % (PR, X0))\n", 1)
    # the Type case: the major premise is W
    src = _ins(src, '    gN = cn.st("eqeltrd", [cn.st("eqtrd", [gn1, gn2], "%s = %s" % (BBz, RECz(X0))), tn2], GOAL)\n', '''    xw = cn.st("mpd", [npr, up(p, xw0, "( -. %s -> %s = W )" % (PR, X0), chn)], "%s = W" % X0)
    rxw = cn.st("syl", [xw, p.st("!cong", [], "( %s = W -> %s = %s )" % (X0, RECz(X0), RECz("W")))], "%s = %s" % (RECz(X0), RECz("W")))
    gNt = cn.st("eqtrd", [cn.st("eqtrd", [gn1, gn2], "%s = %s" % (BBz, RECz(X0))), rxw], "%s = %s" % (BBz, RECz("W")))
''')
    # large elimination: W is the only element
    src = _ins(src, '    gla = cla.st("eqeltrd", [cla.st("eqtrd", [gl1, gl2], "%s = %s" % (BBz, RECz("d"))), ta], GOAL)\n', '''    s1w = rsp_at(p, cla, "a", "W", CYZ, lambda a: "A. b e. %s %s = b" % (CYZ, a), up(p, ss1, "A. a e. %s A. b e. %s a = b" % (CYZ, CYZ), [cl.H, cla.H]), up(p, wC, "W e. %s" % CYZ, chl + [cla.H]))
    wd = rsp_at(p, cla, "b", "d", CYZ, lambda b: "W = %s" % b, s1w, aF)
    rwd = cla.st("syl", [wd, p.st("!cong", [], "( W = d -> %s = %s )" % (RECz("W"), RECz("d")))], "%s = %s" % (RECz("W"), RECz("d")))
    glat = cla.st("eqtr4d", [cla.st("eqtrd", [gl1, gl2], "%s = %s" % (BBz, RECz("d"))), rwd], "%s = %s" % (BBz, RECz("W")))
''')
    src = _ins(src, '''    gL = cl.st("mpd", [up(p, exa, "E. d d e. %s" % CYZ, [cp.H, cl.H]), p.st("exlimdv", [p.st("ex", [gla], "( %s -> ( d e. %s -> %s ) )" % (cl.H, CYZ, GOAL))], "( %s -> ( E. d d e. %s -> %s ) )" % (cl.H, CYZ, GOAL))], GOAL)\n''', '''    GT = "%s = %s" % (BBz, RECz("W"))
    gLt = cl.st("mpd", [up(p, exa, "E. d d e. %s" % CYZ, [cp.H, cl.H]), p.st("exlimdv", [p.st("ex", [glat], "( %s -> ( d e. %s -> %s ) )" % (cl.H, CYZ, GT))], "( %s -> ( E. d d e. %s -> %s ) )" % (cl.H, CYZ, GT))], GT)
''')
    # small elimination: both are (/)
    src = _ins(src, '    gZ = cz.st("eqeltrd", [gz1, e0z], GOAL)\n', '''    tww = rsp_at(p, cz, "n", "W", CYZ, TX, up(p, allx, "A. n e. %s %s" % (CYZ, TX("n")), [cp.H, cz.H]), up(p, wC, "W e. %s" % CYZ, chz))
    tw0w = cz.st("sylib", [cz.st("sseldd", [i1, tww], "%s e. 1o" % RECz("W")), p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (RECz("W"), RECz("W")))], "%s = (/)" % RECz("W"))
    gZt = cz.st("eqtr4d", [gz1, tw0w], GT)
''')
    src = _ins(src, '    gg = p.st("pm2.61dan", [gP, gN], "( %s -> %s )" % (c.H, GOAL))\n', '''    ggt = p.st("pm2.61dan", [p.st("pm2.61dan", [gZt, gLt], "( %s -> %s )" % (cp.H, GT)), gNt], "( %s -> %s )" % (c.H, GT))
''')
    z = '    c.st("eleqtrrd", [c.st("eqeltrd", [fv2, gg], "( %s ` z\' ) e. %s" % (FRBx, IMX)), bveq], KVRBPT_C)\n'
    assert z in src
    src = src.replace(z, '    c.st("eqtrd", [fv2, ggt], KVRBTR_C)\n', 1)
    return src


def gen_kvrbtr():
    ns = dict(vars(k28o))
    ns.update(KVRBTR_H=KVRBTR_H, KVRBTR_C=KVRBTR_C, P=P, trep=trep)
    exec(_src(), ns)
    ns["gen_kvrbtr"]()


if __name__ == "__main__":
    gen_kvrbtr()
    open("k30d.msrc", "w").write("\n".join(kh.L) + "\n")
