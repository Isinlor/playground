#!/usr/bin/env python3
"""v2 copy of Step 4d (k81, third part): krmall0w, the restored iota rules of every
constructor at a level valuation ` s ` , from ` krmiorsthw ` with its
variables instantiated for the nested step: the rule telescope ` E ` is
` ( KMtl ` <. D , J >. ) ` , the minor premise map ` W ` is ` ( KMmn ` D ) ` ,
the per-constructor data
` A ` , ` G ` , ` B ` , ` X ` are the witness maps ` A" ` , ` G" ` , ` B" ` ,
` X' ` at the constructor, ` Y' ` is ` YT ` , ` S ` the level valuation
` SGs ` and ` Y ` the old names with the original formers' names.  Its
hypotheses are grouped: the Step 4c facts that do not depend on the
constructor, the per-constructor syntactic facts ( ` PJW ` , under
` A. j1 e. Mm ` ), the per-level per-constructor model facts ( ` SEMS ` ,
under ` A. s e. D1 A. j1 e. Mm ` ) and the global model facts.  Writes
k97h.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import leaves, tinst
from k13b import up
from k13c import ral_intro, rsp_at
from k33a import split_tree
from k44m import grp
from k41h import Mm, NF, Ie
from k95a import SGs
from k96b import YT
from k79v import T0
from k41g import MNRF as MNRFx
from k81b import KMTL, KMMN
from k13b import rw
from kalpha import alpha
import k97f
del kh.L[:]

KTW = k92b.KTW

D1 = "( _om ^m _om )"
FL = leaves(k97f.KRMH_H)
JW, JF, JC, TN = "j1", "j0", "k1", "m1"
assert "n1" not in set(" ".join(leaves(k97f.KRMH_H)).split())
YNEW = "( dom ( 1st ` E ) u. ran ( %s e. N |-> %s ) )" % (TN, Ie(TN))
SGN = tinst(SGs, {"n": "n1"})
YTI = tinst(YT, {"W": KMMN, "S": SGN})
YREN = {"z1": "z'", "x0": "g0", "x1": "g1", "u0": "u1", "i0": "i1", "l1": "h0", "p0": "h1"}
YTA = tinst(YTI, YREN)
M0 = {"E": KMTL, "W": KMMN, "X": "( X' ` J )", "A": '( A" ` J )', "G": '( G" ` J )', "B": '( B" ` J )', "Y'": YTA, "Y": YNEW, "S": SGN}
I_L0 = [2, 4, 5, 6, 33, 55, 57, 59, 62, 65, 66, 67, 68, 69, 72, 76, 77, 78, 79, 81, 82, 83]
I_G = [28, 80, 34, 3, 75, 84, 85, 86, 87, 88]
I_PJW = [7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 35, 37, 41, 42, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 58, 60, 61, 63, 64, 71]
I_SEM = [15, 16, 29, 30, 31, 32, 36, 38, 47, 74]
I_CTX = {0: "s", 39: "J", 70: "J"}
I_EQ = [1, 40, 43, 73]
assert sorted(I_L0 + I_G + I_PJW + I_SEM + list(I_CTX) + I_EQ) == list(range(len(FL)))
FI = [tinst(l, M0) for l in FL]
CF = lambda l: l.replace(T0, KMTL).replace(MNRFx, KMMN)
FC = [CF(l) for l in FI]
assert [i for i in range(len(FL)) if FC[i] != FI[i]] == [65, 73, 74]
_TOK = set(" ".join(FI).split()) | set(k97f.KRMIORST_C.split())
assert not set([JW, JF, JC]) & _TOK and TN not in set(" ".join(FL).split())
PJWt = lambda j: grp([tinst(FI[i], {"J": j}) for i in I_PJW])
PJW = lambda j: tstr(PJWt(j))
SEMSt = lambda j: grp([tinst(FC[i], {"J": j}) for i in I_SEM])
SEMS = lambda j: tstr(SEMSt(j))
PJWALL = "A. %s e. %s %s" % (JW, Mm, PJW(JW))
SEMSALL = "A. s e. %s A. %s e. %s %s" % (D1, JW, Mm, SEMS(JW))
KRMALL0_L = [FC[i] for i in I_L0] + [FI[i] for i in I_G] + [PJWALL, SEMSALL]
KRMALL0_H = (grp(KRMALL0_L), "s e. %s" % D1)
RULE = lambda j: tinst(k97f.KRMIORST_C, {"J": j})
KRMALL0_C = "A. %s e. %s %s" % (JC, Mm, RULE(JC))
assert tinst(k97f.KRMIORST_C, M0) == k97f.KRMIORST_C


def gen_krmall0w():
    p = P("krmall0w", "The restored iota rule of every constructor of a nested block at a level valuation, from ` krmiorsth ` with the rule telescope, the minor premises, the per-constructor witness maps, the minor premises' conversion and the level valuation instantiated.")
    c = Ctx(p, KRMALL0_H)
    assert JF not in c.H.split() and JC not in c.H.split()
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
        al, ya = alpha(p, YTI, YREN)
        assert ya == YTA
        facts[tinst(FI[40], mJ)] = c2.st("a1i", [p.st("eqcomi", [al], "%s = %s" % (YTA, YTI))], "%s = %s" % (YTA, YTI))
        for i in [43]:
            st = tinst(FI[i], mJ)
            half = st[:(len(st) - 3) // 2]
            assert st == "%s = %s" % (half, half), st[:200]
            facts[st] = c2.st("a1i", [p.st("eqid", [], st)], st)
        facts[tinst(FI[39], mJ)] = jM
        # the abbreviations unfolded
        dV = c2.get("D e. _V")
        jV = c2.st("elexd", [jM], "%s e. _V" % JF)
        TLJ, T0J = tinst(KMTL, mJ), tinst(T0, mJ)
        tv = c2.st("syl2anc", [dV, jV, p.st("kmtlval", [], "( ( D e. _V /\\ %s e. _V ) -> %s = %s )" % (JF, TLJ, T0J))], "%s = %s" % (TLJ, T0J))
        facts[tinst(FI[73], mJ)] = tv
        f74, s74 = rw(p, c2, facts.pop(tinst(FC[74], mJ)), tinst(FC[74], mJ), tv, TLJ, T0J)
        assert s74 == tinst(FI[74], mJ)
        facts[s74] = f74
        mv = c2.st("syl", [dV, p.st("kmmnval", [], "( D e. _V -> %s = %s )" % (KMMN, MNRFx))], "%s = %s" % (KMMN, MNRFx))
        f65, s65 = rw(p, c2, c2.get(FC[65]), FC[65], mv, KMMN, MNRFx)
        assert s65 == FI[65]
        facts[s65] = f65
        H = tinst(tinst(k97f.KRMH_H, M0), mJ)
        C = tinst(tinst(k97f.KRMIORST_C, M0), mJ)
        return kasm.apply(p, c2, "krmiorsthw", H, C, facts)
    ral_intro(p, c, JC, JF, Mm, RULE, prove)
    p.done()


if __name__ == "__main__":
    gen_krmall0w()
    open("k97h.msrc", "w").write("\n".join(kh.L) + "\n")
