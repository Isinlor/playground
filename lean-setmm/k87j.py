#!/usr/bin/env python3
"""Step 4d (k87, tenth part): the nested step's model satisfies the extended
environment and agrees with the old model on the old names, from the
nested declaration's conditions, Step 4c's model with its facts, and the
definitions of the two model updates, the restored constant values and the
preimage maps ( knfin ).  Deduction form: the
conditions are hypotheses ` ( ph -> A ) ` , Step 4c's model's facts
` ( ps -> B ) ` and the definitions ` ( ch -> C ) ` , so the steps carry the
short antecedent ` ( ( ph /\\ ps ) /\\ ch ) ` .  The lemmas of k86 and k87 are
applied in an order where each one's hypotheses are conditions or earlier
conclusions.  Writes k87j.msrc."""
import kh
from kh import P
from kind import tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D3
from k44m import grp
from k48a import EXTM
from kn4c import UF, FMAP, conj_parts, split_all
import k85h
import k86a
import k86b
import k86c
import k87a
import k87b
import k87c
import k87d
import k87f
import k87g
import k87h
import k87i
del kh.L[:]

MV = {"U": 'a"', "T1": 'b"', "T'": 'c"', "V": 'd"', 'L"': 'f"'}
# Step 4c's level count of the auxiliary recursors is M" in the nested step ( M is the constructor map of konto )
M4C = {"M": 'M"'}
SEMV = set(MV.values())
D3U = "U e. %s" % D3


def lemmas():
    out = []
    for src, fks, nm in k87b.GSRC:
        out.append((nm, src, tstr(grp([k87b.Gs(f, k) for f, k in fks]))))
    for nm, tg, fks, desc in k87b.GROUPS:
        H = grp([k87b.Gs(f, k) for f, k in fks] + [k87b.OJN, k87b.PP0, D3U] + [k87b.RECS[i][1] for i in tg if k87b.RECS[i][0] == "ALPHA"])
        out.append((nm, H, tstr(grp([UF[i] for i in tg]))))
    out += [("kn4u", tinst(k87d.KN4U_H, M4C), k87d.KN4U_C), ("kndef", k87f.KNDEF_H, k87f.KNDEF_C), ("knrec", k87h.KNREC_H, k87h.KNREC_C),
            ("knarg", tinst(k87i.KNARG_H, M4C), k87i.KNARG_C), ("knhr0", k87i.KNHR0_H, k87i.KNHR0_C), ("knhmr", k87g.KNHMR_H, k87g.KNHMR_C),
            ("knhc", k87g.KNHC_H, k87g.KNHC_C), ("knpcf", k87g.KNPCF_H, k87g.KNPCF_C)]
    for nm, ix, desc in k87c.LEMMAS:
        n_, g_ = k87c.planned(ix)
        out.append((nm, grp(g_ + n_), tstr(grp([UF[i] for i in ix]))))
    for nm, H, C in (("kniota", k85h.KIOTA_H, k85h.KIOTA_C), ("knrent", k86a.KNRENT_H, k86a.KNRENT_C), ("kncent", k86b.KNCENT_H, k86b.KNCENT_C),
                     ("knfent", k86b.KNFENT_H, k86b.KNFENT_C), ("knmod", k86c.KNMOD_H, k86c.KNMOD_C)):
        out.append((nm, tinst(H, FMAP), tsub(C, FMAP)))
    for nm, H, C in out:
        toks = set(tstr(H).split()) | set(C.split())
        assert not toks & (SEMV | {"ph", "ps", "ch"}), nm
        assert ('M"' in toks) == (nm in ("kn4u", "knarg")), nm
        assert EXTM not in tstr(H) and "M e. _om" not in leaves(H), nm
    return out


LEM = lemmas()
BPRE = "E. n e. %s " % D3
assert k87a.KMINDXRH.startswith(BPRE)
BODYn = k87a.KMINDXRH[len(BPRE):]
BODY = lambda u: tsub(BODYn, dict(M4C, n=u))


def ctree(s, d):
    ps_ = conj_parts(s)
    if d == 0 or len(ps_) == 1:
        return s
    return tuple(ctree(x, d - 1) for x in ps_)


BT = ctree(BODY('a"'), 3)
PSH = ['a" e. %s' % D3] + leaves(BT)
DEFS0 = ("T1 = %s" % k87f.T1X0, "T' = %s" % k87f.TPX0, k87f.VTT1, k87f.LH)
CHH = [tinst(x, MV) for x in DEFS0]


def plan():
    """the order of the lemmas and the conditions they need ( the hypotheses ` ( ph -> A ) ` )"""
    avail = set(PSH) | set(CHH)

    def add(s):
        avail.add(s)
        ps_ = conj_parts(s)
        if len(ps_) > 1:
            for x in ps_:
                add(x)
    order, done, phh = [], set(), []
    progress = True
    while progress:
        progress = False
        for nm, H, C in LEM:
            if nm in done:
                continue
            miss = [l for l in leaves(tinst(H, MV)) if l not in avail]
            if [l for l in miss if set(l.split()) & SEMV]:
                continue
            for l in miss:
                phh.append(l)
                avail.add(l)
            add(tinst(C, MV))
            done.add(nm)
            order.append(nm)
            progress = True
    assert len(done) == len(LEM), [nm for nm, H, C in LEM if nm not in done]
    return order, phh


ORDER, PHH = plan()
assert ORDER[-1] == "knmod"
KNMODF = tinst(tsub(k86c.KNMOD_C, FMAP), MV)
AGTa = tinst(k87d.AG, MV)
AGDc = tinst(k87f.AGD, MV)
AGB = lambda x: "( T ` o ) = ( %s ` o )" % x
AGX = "A. o e. %s %s" % (k87f.DE, AGB('c"'))
assert AGTa == "A. o e. %s %s" % (k87f.DE, AGB('a"')) and AGDc == "A. o e. %s ( c\" ` o ) = ( a\" ` o )" % k87f.DE
KNFIN_C = "( %s /\\ %s )" % (KNMODF, AGX)
TH = "( ( ph /\\ ps ) /\\ ch )"


class DCtx:
    """the context ( ( ph /\\ ps ) /\\ ch ) of knfin: get ( x ) lifts the hypothesis ( ph -> x ) , ( ps -> x ) or ( ch -> x )"""

    def __init__(self, p, labs):
        self.p, self.H, self.paths, self.memo = p, TH, labs, {}

    def get(self, x):
        if x in self.memo:
            return self.memo[x]
        kind, L = self.paths[x]
        if kind == "ph":
            a = self.p.st("adantr", [L], "( ( ph /\\ ps ) -> %s )" % x)
            r = self.p.st("adantr", [a], "( %s -> %s )" % (self.H, x))
        elif kind == "ps":
            a = self.p.st("adantl", [L], "( ( ph /\\ ps ) -> %s )" % x)
            r = self.p.st("adantr", [a], "( %s -> %s )" % (self.H, x))
        else:
            r = self.p.st("adantl", [L], "( %s -> %s )" % (self.H, x))
        self.memo[x] = r
        return r

    def st(self, rule, refs, x):
        return self.p.st(rule, refs, "( %s -> %s )" % (self.H, x))


def hyps(name):
    labs, hl = {}, []
    for kind, xs in (("ph", PHH), ("ps", PSH), ("ch", CHH)):
        for x in xs:
            if x in labs:
                continue
            lab = "%s.%d" % (name, len(hl) + 1)
            hl.append("%s |- ( %s -> %s )" % (lab, kind, x))
            labs[x] = (kind, lab)
    return labs, hl


def gen_knfin():
    labs, hl = hyps("knfin")
    p = P("knfin", "v1: the nested step's model ` T' ` satisfies the extended environment and agrees with the old model on the old names, from the nested declaration's conditions ( ` ph ` ), Step 4c's model ` U ` with its facts ( ` ps ` ) and the definitions of ` T1 ` , ` T' ` , ` V ` and ` L\" ` ( ` ch ` ).", hyps=hl)
    c = DCtx(p, labs)
    facts = {}
    LD = dict((nm, (H, C)) for nm, H, C in LEM)
    last = None
    for nm in ORDER:
        H, C = LD[nm]
        Hm, Cm = tinst(H, MV), tinst(C, MV)
        last = kasm.apply(p, c, nm, Hm, Cm, facts)
        split_all(p, c, last, Cm, facts)
    assert facts[KNMODF] == last
    both = c.st("jca", [facts[AGTa], facts[AGDc]], "( %s /\\ %s )" % (AGTa, AGDc))
    BB = '( %s /\\ ( c" ` o ) = ( a" ` o ) )' % AGB('a"')
    r = c.st("sylibr", [both, p.st("r19.26", [], "( A. o e. %s %s <-> ( %s /\\ %s ) )" % (k87f.DE, BB, AGTa, AGDc))], "A. o e. %s %s" % (k87f.DE, BB))
    agx = c.st("syl", [r, p.st("ralimi", [p.st("eqtr3", [], "( %s -> %s )" % (BB, AGB('c"')))], "( A. o e. %s %s -> %s )" % (k87f.DE, BB, AGX))], AGX)
    c.st("jca", [last, agx], KNFIN_C)
    p.done()


if __name__ == "__main__":
    gen_knfin()
    open("k87j.msrc", "w").write("\n".join(kh.L) + "\n")
