#!/usr/bin/env python3
"""v3 copy of k97h (k107, seventeenth part): krmall0wp, the restored iota
rules of every constructor at a level valuation ` s ` , from
` krmiorsthwp ` with its variables instantiated for the nested step as in
k97h: the rule telescope after the parameters ` E ` is the body of
` ( KMtl ` <. D , J >. ) ` after the ` P ` parameter binders, the minor
premise map ` W ` is ` ( KMmn ` D ) ` , the per-constructor data ` A ` ,
` G ` , ` B ` , ` X ` are the witness maps at the constructor, ` S ` the
level valuation ` SGs ` and ` Y ` the old names with the original formers'
names.  The hypotheses are grouped as in k97h: the Step 4c facts that do not
depend on the constructor, the restoration's data ( ` M' ` , ` T' ` , ` V ` ,
` O ` , ` L ` ), the per-constructor syntactic facts ( ` PJW ` , now with the
rule terms' shape for the restoration), the per-level per-constructor model
facts ( ` SEMS ` , among them the facts at every parameters' valuation, with
the minor premises' conversion ` Y' ` and the preimage map ` L' ` families
indexed by it).  Writes k107q.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import leaves, tinst
from k13b import up, rw
from k13c import ral_intro, rsp_at
from k33a import split_tree
from k44m import grp
from k41h import Mm, Pp
from k95a import SGs
from k79v import T0
from k41g import MNRF as MNRFx
from k81b import KMTL, KMMN
from k16a import BD
import k97h
import k107j
del kh.L[:]

KTW = k92b.KTW

FL = leaves(k107j.KRMH_H)
JW, JF, JC, TN = k97h.JW, k97h.JF, k97h.JC, k97h.TN
YNEW, SGN = k97h.YNEW, k97h.SGN
M0 = {"E": BD(KMTL, Pp), "W": KMMN, "X": "( X' ` J )", "A": '( A" ` J )', "G": '( G" ` J )', "B": '( B" ` J )', "Y": YNEW, "S": SGN}
I_L0 = [2, 4, 5, 6, 8, 55, 57, 59, 62, 65, 66, 67, 68, 69, 72, 76, 77, 78, 79, 81, 82, 83]
I_G = [3, 27, 75, 80, 84, 85, 86, 87, 88, 89, 90, 91]
I_PJW = [7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 56, 58, 60, 61, 63, 64, 71,
         92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103]
I_SEM = [28, 38, 46, 47, 48, 49, 50, 51, 52, 53, 54, 74]
I_CTX = {0: "s", 31: "J", 70: "J"}
I_EQ = [1, 34, 73]
assert sorted(I_L0 + I_G + I_PJW + I_SEM + list(I_CTX) + I_EQ) == list(range(len(FL)))
assert FL[1] == "S = %s" % SGs and FL[34] == "( X' ` J ) = X" and FL[73].startswith("E = ") and FL[31] == FL[70] == "J e. dom ( 2nd ` ( 2nd ` D ) )"
FI = [tinst(l, M0) for l in FL]
CF = lambda l: l.replace(T0, KMTL).replace(MNRFx, KMMN)
FC = [CF(l) for l in FI]
DIFF = [i for i in I_L0 if FC[i] != FI[i]]
assert DIFF == [65], DIFF
for _i in I_L0 + I_G:
    assert "J" not in FI[_i].split(), _i
_TOK = set(" ".join(FI).split()) | set(k107j.KRMH_C.split())
assert not set([JW, JF, JC]) & _TOK and TN not in set(" ".join(FL).split())
PJWt = lambda j: grp([tinst(FI[i], {"J": j}) for i in I_PJW])
PJW = lambda j: tstr(PJWt(j))
SEMSt = lambda j: grp([tinst(FI[i], {"J": j}) for i in I_SEM])
SEMS = lambda j: tstr(SEMSt(j))
PJWALL = "A. %s e. %s %s" % (JW, Mm, PJW(JW))
SEMSALL = "A. s e. %s A. %s e. %s %s" % (k97h.D1, JW, Mm, SEMS(JW))
KRMALL0P_L = [FC[i] for i in I_L0] + [FI[i] for i in I_G] + [PJWALL, SEMSALL]
KRMALL0P_H = (grp(KRMALL0P_L), "s e. %s" % k97h.D1)
RULE = lambda j: tinst(k107j.KRMH_C, {"J": j})
KRMALL0P_C = "A. %s e. %s %s" % (JC, Mm, RULE(JC))
assert tinst(k107j.KRMH_C, M0) == k107j.KRMH_C


def gen_krmall0wp():
    p = P("krmall0wp", "v3: the restored iota rule of every constructor of a nested block with one parameter at a level valuation, from ` krmiorsthwp ` with the rule telescope after the parameters, the minor premises, the per-constructor witness maps and the level valuation of the nested step.")
    c = Ctx(p, KRMALL0P_H)
    assert JF not in c.H.split() and JC not in c.H.split()
    D1 = k97h.D1
    sD = c.get("s e. %s" % D1)
    rs = p.st("rsp", [], "( %s -> ( s e. %s -> A. %s e. %s %s ) )" % (SEMSALL, D1, JW, Mm, SEMS(JW)))
    sem_s = c.st("mpd", [sD, c.st("syl", [c.get(SEMSALL), rs], "( s e. %s -> A. %s e. %s %s )" % (D1, JW, Mm, SEMS(JW)))], "A. %s e. %s %s" % (JW, Mm, SEMS(JW)))

    def prove(c2):
        ch = [c.H, c2.H]
        jM = c2.get("%s e. %s" % (JF, Mm))
        pj = rsp_at(p, c2, JW, JF, Mm, PJW, c2.get(PJWALL), jM)
        sj = rsp_at(p, c2, JW, JF, Mm, SEMS, up(p, sem_s, "A. %s e. %s %s" % (JW, Mm, SEMS(JW)), ch), jM)
        facts = split_tree(p, c2, pj, PJWt(JF))
        split_tree(p, c2, sj, SEMSt(JF), facts)
        mJ = {"J": JF}
        CB = p.st("cbvmptv", [p.st("!cong", [], "( n1 = n -> %s = %s )" % (SGN[len("( n1 e. _om |-> "):-2], SGs[len("( n e. _om |-> "):-2]))], "%s = %s" % (SGN, SGs))
        facts[tinst(FI[1], mJ)] = c2.st("a1i", [CB], "%s = %s" % (SGN, SGs))
        st = tinst(FI[34], mJ)
        half = st[:(len(st) - 3) // 2]
        assert st == "%s = %s" % (half, half), st[:200]
        facts[st] = c2.st("a1i", [p.st("eqid", [], st)], st)
        facts[tinst(FI[31], mJ)] = jM
        # the abbreviations unfolded
        dV = c2.get("D e. _V")
        jV = c2.st("elexd", [jM], "%s e. _V" % JF)
        TLJ, T0J = tinst(KMTL, mJ), tinst(T0, mJ)
        tv = c2.st("syl2anc", [dV, jV, p.st("kmtlval", [], "( ( D e. _V /\\ %s e. _V ) -> %s = %s )" % (JF, TLJ, T0J))], "%s = %s" % (TLJ, T0J))
        e73 = tinst(FI[73], mJ)
        assert e73 == "%s = %s" % (BD(TLJ, Pp), BD(T0J, Pp))
        facts[e73] = c2.st("fveq1d", [c2.st("fveq2d", [tv], "( KBd ` %s ) = ( KBd ` %s )" % (TLJ, T0J))], e73)
        mv = c2.st("syl", [dV, p.st("kmmnval", [], "( D e. _V -> %s = %s )" % (KMMN, MNRFx))], "%s = %s" % (KMMN, MNRFx))
        f65, s65 = rw(p, c2, c2.get(FC[65]), FC[65], mv, KMMN, MNRFx)
        assert s65 == FI[65]
        facts[s65] = f65
        H = tinst(tinst(k107j.KRMH_H, M0), mJ)
        C = tinst(tinst(k107j.KRMH_C, M0), mJ)
        return kasm.apply(p, c2, "krmiorsthwp", H, C, facts)
    ral_intro(p, c, JC, JF, Mm, RULE, prove)
    p.done()


if __name__ == "__main__":
    gen_krmall0wp()
    open("k107q.msrc", "w").write("\n".join(kh.L) + "\n")
