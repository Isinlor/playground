#!/usr/bin/env python3
"""Step 4d (k87, eleventh part): the nested step.  knkmx: Step 4c's
admissibility of the auxiliary block gives the hypotheses of ` kmindexrh `
and the facts of ` mcommon ` ( ` KMut ` 's model, its agreement with ` T ` ,
...).  knbody: from Step 4c's model with its facts, the definitions of
` T1 ` , ` T' ` , ` V ` , ` L" ` exist (sets), so ` knfin ` gives a model of
the extended environment.  knstep: an environment with a model, extended by
a nested inductive declaration that meets its conditions, has a model that agrees with the given one on the old names.
Deduction form: the conditions are hypotheses ` ( ph -> A ) ` .  Writes
k87k.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tsub, leaves
from k13b import D1, D3
from k44m import grp
import k48b
import k50a
import k51a
import k51b
import k87a
import kn4c
from kn4c import split_all
import k87j
from k87j import M4C, PHH, CHH, BODY, BT, KNFIN_C, TH
del kh.L[:]

KMADM_L = leaves(k51b.KMADM_H)
AGUt = "A. o e. %s ( T ` o ) = ( %s ` o )" % (k51a.YE, k51a.UTt)
KMXL = leaves(k48b.KMINDXR_H) + [k50a.KMUTMOD, AGUt, k51a.NMAE(k51a.YE), k51a.DIST, k51a.SHA]
KMXT = grp(KMXL)
KMXC = tstr(KMXT)


def gen_knkmx():
    p = P("knkmx", "The admissibility of a mutual block gives the hypotheses of its model's construction with the facts exported ( ` kmindexrh ` ) and the facts of ` KMut ` 's model.")
    c = Ctx(p, k51b.KMADM_H)
    f = dict(k51a.mcommon(p, c))
    f[k51a.SEMTx] = kasm.apply(p, c, "kmls0", k51a.KMADM0_H, k51a.SEMTx, {})
    f[k51a.HSEMx] = kasm.apply(p, c, "kmlsx", k51b.KMADM_H, k51a.HSEMx, {})
    kasm.build(p, c, KMXT, f)
    p.done()


class PCtx:
    """the context ph of a deduction-form lemma: get ( x ) is the hypothesis ( ph -> x )"""

    def __init__(self, p, labs):
        self.p, self.H, self.paths = p, "ph", labs

    def get(self, x):
        return self.paths[x]

    def st(self, rule, refs, x):
        return self.p.st(rule, refs, "( ph -> %s )" % x)


GOALT = tsub(k87j.k86c.KNMOD_C, kn4c.FMAP)
assert GOALT.startswith("T' KMod ")
EXTNF = GOALT[len("T' KMod "):]
assert not set(EXTNF.split()) & ({"l"} | k87j.SEMV)
AGl = lambda x: "A. o e. dom ( 1st ` E ) ( T ` o ) = ( %s ` o )" % x
GOALB = lambda x: "( %s KMod %s /\\ %s )" % (x, EXTNF, AGl(x))
GOAL = "E. l e. %s %s" % (D3, GOALB("l"))
assert KNFIN_C == GOALB('c"')
PSS = 'a" e. %s' % D3
assert tstr(BT) == BODY('a"')
PSX = "( %s /\\ %s )" % (PSS, BODY('a"'))
DEFV = ('b"', 'c"', 'd"', 'f"')
CHV = dict(zip(DEFV, CHH))
CHO = [CHH[3], CHH[0], CHH[1], CHH[2]]
assert [x.split()[0] for x in CHO] == ['f"', 'b"', 'c"', 'd"']
CHX = "( ( ( %s /\\ %s ) /\\ %s ) /\\ %s )" % tuple(CHO)
CHT = (((CHO[0], CHO[1]), CHO[2]), CHO[3])
assert tstr(CHT) == CHX
for _v, _d in CHV.items():
    assert _d.startswith("%s = " % _v)
DEFR = dict((v, d[len("%s = " % v):]) for v, d in CHV.items())
PHN = []
for _x in PHH:
    if _x not in PHN:
        PHN.append(_x)


def phhyps(name, xs):
    labs, hl = {}, []
    for x in xs:
        lab = "%s.%d" % (name, len(hl) + 1)
        hl.append("%s |- ( ph -> %s )" % (lab, x))
        labs[x] = lab
    return labs, hl


def setex(p, A):
    """|- A e. _V for a definition's right side , a map over _om or over the level valuations"""
    t = A.split()
    assert t[0] == "(" and t[2] == "e."
    if A.startswith("( %s e. _om |-> " % t[1]):
        return p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % A)
    assert A.startswith("( %s e. %s |-> " % (t[1], D1)), A[:80]
    return p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % A)


def gen_knbody():
    labs, hl = phhyps("knbody", PHN)
    p = P("knbody", "v1: Step 4c's model with its facts gives a model of the environment extended by the nested declaration that agrees with the old model on the old names, under the nested declaration's conditions.", hyps=hl)
    flabs, fhl = k87j.hyps("knfin")
    X0 = "( ph /\\ %s )" % PSX
    cps = Ctx(p, (PSS, BT))
    cch = Ctx(p, CHT)
    assert cps.H == PSX and cch.H == CHX
    refs = []
    for h in fhl:
        lab, st = h.split(" |- ", 1)
        if st.startswith("( ph -> "):
            refs.append(labs[st[len("( ph -> "):-2]])
        elif st.startswith("( ps -> "):
            refs.append(cps.get(st[len("( ps -> "):-2]))
        else:
            assert st.startswith("( ch -> ")
            refs.append(cch.get(st[len("( ch -> "):-2]))
    ANT = "( ( %s /\\ %s ) /\\ %s )" % ("ph", PSX, CHX)
    assert TH == "( ( ph /\\ ps ) /\\ ch )"
    kf = p.st("knfin", refs, "( %s -> %s )" % (ANT, KNFIN_C))
    km = p.st("simpld", [kf], "( %s -> c\" KMod %s )" % (ANT, EXTNF))
    cd = p.st("syl", [km, p.st("kmodd3", [], "( c\" KMod %s -> c\" e. %s )" % (EXTNF, D3))], "( %s -> c\" e. %s )" % (ANT, D3))
    rc = p.st("rspcev", [p.st("!cong", [], "( l = c\" -> ( %s <-> %s ) )" % (GOALB("l"), GOALB('c"')))], "( ( c\" e. %s /\\ %s ) -> %s )" % (D3, KNFIN_C, GOAL))
    g0 = p.st("syl2anc", [cd, kf, rc], "( %s -> %s )" % (ANT, GOAL))
    # the definitions eliminated, from the last
    BCD = "( ( %s /\\ %s ) /\\ %s )" % (CHO[0], CHO[1], CHO[2])
    BC = "( %s /\\ %s )" % (CHO[0], CHO[1])

    def elim(lab, ant, v):
        """from ( ant -> ( v = A -> GOAL ) ) : ( ant -> GOAL )"""
        A = DEFR[v]
        e1 = p.st("isseti", [setex(p, A)], "E. %s %s = %s" % (v, v, A))
        e2 = p.st("exlimdv", [lab], "( %s -> ( E. %s %s = %s -> %s ) )" % (ant, v, v, A, GOAL))
        return p.st("mpi", [e2, e1], "( %s -> %s )" % (ant, GOAL))
    s = p.st("ex", [g0], "( %s -> ( %s -> %s ) )" % (X0, CHX, GOAL))
    s = p.st("expd", [s], "( %s -> ( %s -> ( %s -> %s ) ) )" % (X0, BCD, CHO[3], GOAL))
    s = p.st("imp", [s], "( ( %s /\\ %s ) -> ( %s -> %s ) )" % (X0, BCD, CHO[3], GOAL))
    s = elim(s, "( %s /\\ %s )" % (X0, BCD), 'd"')
    s = p.st("ex", [s], "( %s -> ( %s -> %s ) )" % (X0, BCD, GOAL))
    s = p.st("expd", [s], "( %s -> ( %s -> ( %s -> %s ) ) )" % (X0, BC, CHO[2], GOAL))
    s = p.st("imp", [s], "( ( %s /\\ %s ) -> ( %s -> %s ) )" % (X0, BC, CHO[2], GOAL))
    s = elim(s, "( %s /\\ %s )" % (X0, BC), 'c"')
    s = p.st("ex", [s], "( %s -> ( %s -> %s ) )" % (X0, BC, GOAL))
    s = p.st("expd", [s], "( %s -> ( %s -> ( %s -> %s ) ) )" % (X0, CHO[0], CHO[1], GOAL))
    s = p.st("imp", [s], "( ( %s /\\ %s ) -> ( %s -> %s ) )" % (X0, CHO[0], CHO[1], GOAL))
    s = elim(s, "( %s /\\ %s )" % (X0, CHO[0]), 'b"')
    s = p.st("ex", [s], "( %s -> ( %s -> %s ) )" % (X0, CHO[0], GOAL))
    elim(s, X0, 'f"')
    p.done()


ADMN = list(KMADM_L) + [x for x in PHN if x not in KMADM_L and x not in KMXL]
assert len(set(ADMN)) == len(ADMN)


def gen_knstep():
    labs, hl = phhyps("knstep", ADMN)
    p = P("knstep", "v1: an environment with a model, extended by a nested inductive declaration that meets its conditions, has a model that agrees with the given one on the environment's names.", hyps=hl)
    c = PCtx(p, labs)
    facts = {}
    kmx = kasm.apply(p, c, "knkmx", k51b.KMADM_H, KMXC, facts)
    split_all(p, c, kmx, KMXC, facts)
    KXH = tsub(k87a.KMINDXRH, M4C)
    ex = kasm.apply(p, c, "kmindexrh", k48b.KMINDXR_H, KXH, facts)
    cb = p.st("cbvrexvw", [p.st("!cong", [], "( n = a\" -> ( %s <-> %s ) )" % (BODY("n"), BODY('a"')))], "( %s <-> E. a\" e. %s %s )" % (KXH, D3, BODY('a"')))
    ex2 = c.st("sylib", [ex, cb], "E. a\" e. %s %s" % (D3, BODY('a"')))
    refs = []
    for x in PHN:
        refs.append(facts[x] if x in facts else labs[x])
    kb = p.st("knbody", refs, "( ( ph /\\ %s ) -> %s )" % (PSX, GOAL))
    k2 = p.st("expr", [kb], "( ( ph /\\ %s ) -> ( %s -> %s ) )" % (PSS, BODY('a"'), GOAL))
    k3 = p.st("rexlimdva", [k2], "( ph -> ( E. a\" e. %s %s -> %s ) )" % (D3, BODY('a"'), GOAL))
    c.st("mpd", [ex2, k3], GOAL)
    p.done()


if __name__ == "__main__":
    gen_knkmx()
    gen_knbody()
    gen_knstep()
    open("k87k.msrc", "w").write("\n".join(kh.L) + "\n")
