#!/usr/bin/env python3
"""v2 copy of Step 4d (k75, fourth part): kpcfw, krectyb's hypothesis PCF (the facts
` krcvn2w ` needs for every constructor's minor premise) from ` kpcjw ` 's
hypotheses for every constructor ` j ` : the per-constructor data are class
functions of ` j ` (first recursive field ` ( A' ` j ) ` , count
` ( R' ` j ) ` , target names ` ( B' ` j ) ` , auxiliary fields ` ( X' ` j ) ` ,
the induction hypotheses' fields, positions and targets ` ( W' ` j ) ` ,
` ( P' ` j ) ` , ` ( Q' ` j ) ` ), and ` W ` , ` H' ` , ` F' ` , ` O' ` , ` K' ` take
the minor premise, binder count, field count, owner and constructor of
` j ` .  Writes k96d.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import up, rw
from k13c import rsp_at, ral_intro
from k57a import leaves_of
from k41h import Fs, Ks, Os, MNRk, Mm
from k96b import PCj, PCF
from k96c import KPCJ_H, KPCJ_C
del kh.L[:]

KTW = k92b.KTW

PERV = set(["J", "A", "R", "B", "X", "W", "P", "Q"])
_L = leaves_of(KPCJ_H)
GLOB = [l for l in _L if not (set(l.split()) & PERV)]
PERJ = [l for l in _L if set(l.split()) & PERV and l != "J e. _om"]
assert "J e. _om" in _L


def nest(lst):
    if len(lst) == 1:
        return lst[0]
    if len(lst) <= 3:
        return tuple(lst)
    k = (len(lst) + 2) // 3
    return tuple(nest(lst[i:i + k]) for i in range(0, len(lst), k))


mj = lambda j: {"J": j, "A": "( A' ` %s )" % j, "R": "( R' ` %s )" % j, "B": "( B' ` %s )" % j, "X": "( X' ` %s )" % j, "W": "( W' ` %s )" % j, "P": "( P' ` %s )" % j, "Q": "( Q' ` %s )" % j}
PJt = lambda j: nest([tinst(l, mj(j)) for l in PERJ])
PJ = lambda j: tstr(PJt(j))
HHj = lambda j: "( %s +o ( R' ` %s ) )" % (Fs(j), j)
DEFt = lambda j: ("( W ` %s ) = %s" % (j, MNRk(j)), "( H' ` %s ) = %s" % (j, HHj(j)), ("( F' ` %s ) = %s" % (j, Fs(j)), "( O' ` %s ) = %s" % (j, Os(j)), "( K' ` %s ) = %s" % (j, Ks(j))))
DEF = lambda j: tstr(DEFt(j))
KPCF_H = (nest(GLOB), ("%s e. _om" % Mm, "A. j e. %s %s" % (Mm, PJ("j")), "A. j e. %s %s" % (Mm, DEF("j"))))
KPCF_C = PCF


def gen_kpcfw():
    p = P("kpcfw", "v2: the facts ` krcvn2 ` needs about every constructor's minor premise, from the per-constructor hypotheses of ` kpcj ` .")
    c = Ctx(p, KPCF_H)
    assert "j0" not in c.H.split()

    def leaf_labels(cc, t, lab, out):
        if isinstance(t, str):
            out[t] = lab
            return
        rules = ("simpld", "simprd") if len(t) == 2 else ("simp1d", "simp2d", "simp3d")
        for i, x in enumerate(t):
            leaf_labels(cc, x, cc.st(rules[i], [lab], tstr(x)), out)

    def pj(c2):
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        jM = c2.get("j0 e. %s" % Mm)
        jO = c2.st("syl2anc", [jM, c2.get("%s e. _om" % Mm), p.st("elnn", [], "( ( j0 e. %s /\\ %s e. _om ) -> j0 e. _om )" % (Mm, Mm))], "j0 e. _om")
        lv = {"j0 e. _om": jO}
        leaf_labels(c2, PJt("j0"), rsp_at(p, c2, "j", "j0", Mm, PJ, c2.get("A. j e. %s %s" % (Mm, PJ("j"))), jM), lv)
        df = {}
        leaf_labels(c2, DEFt("j0"), rsp_at(p, c2, "j", "j0", Mm, DEF, c2.get("A. j e. %s %s" % (Mm, DEF("j"))), jM), df)
        m = mj("j0")
        Hk, Ck = tinst(KPCJ_H, m), tinst(KPCJ_C, m)
        kp = kasm.apply(p, c2, "kpcjw", Hk, Ck, lv)
        lab, cur = kp, Ck
        for old, new, key in ((MNRk("j0"), "( W ` j0 )", "( W ` j0 ) = %s" % MNRk("j0")), (HHj("j0"), "( H' ` j0 )", "( H' ` j0 ) = %s" % HHj("j0")),
                              (Fs("j0"), "( F' ` j0 )", "( F' ` j0 ) = %s" % Fs("j0")), (Os("j0"), "( O' ` j0 )", "( O' ` j0 ) = %s" % Os("j0")),
                              (Ks("j0"), "( K' ` j0 )", "( K' ` j0 ) = %s" % Ks("j0"))):
            e = c2.st("eqcomd", [df[key]], "%s = %s" % (old, new))
            lab, cur = rw(p, c2, lab, cur, e, old, new)
        assert cur == PCj("j0"), [x for x in zip(cur.split(), PCj("j0").split()) if x[0] != x[1]][:5]
        return lab
    ral_intro(p, c, "j", "j0", Mm, PCj, pj)
    p.done()


if __name__ == "__main__":
    gen_kpcfw()
    open("k96d.msrc", "w").write("\n".join(kh.L) + "\n")
