#!/usr/bin/env python3
"""v2 copy of Step 4d (k85, fifth part): kfamw, krmall0's per-level leaf 36 (` FAM ` ):
for every former ` t1 ` of the auxiliary block, krecty's hypotheses at the
former (with the restored model ` V ` , the auxiliary recursor's value
` ( ( U ` ( R ` t1 ) ) ` s ) ` and the preimage map ` ( L' ` t1 ) ` ) and
the restored recursor's value ` ( ( V ` ( R ` t1 ) ) ` s ) ` .  The model
facts come from ` khmvw ` (` HMT ` , ` HJ ` ), ` khnpw ` (` HN ` , its conversion
map's bound variables renamed to krmall0's) and ` krvrw ` (the value); the
auxiliary recursor's typing and the recursor type's shape are assumed for
every former.  Stated in krmall0's names, with konto's recorded blocks, level
lists, arguments and Step 4c's old names renamed ` W" ` , ` V" ` , ` R" ` , ` Y" ` .
Writes k99d.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import D1, D2, D3, KPS, up, rw
from k13c import ral_intro, rsp_at
from k20a import NMS
from k41h import NF, Mm
from k44m import grp
from k72a import RT, NS, Z1, Z2, Z4, Z5
from k95a import SGs
from k96a import KRECTY_H, HN, Z3w
from k97h import M0, FC, YTI, YREN, YTA, SGN
from k97j import H_NR, YR1
from k97k import KHMV_H, KHMV_C, HMTALL, HJVALL
from k99a import KHNP_H, KHNP_C
from k99c import KRVR_H, KRVR_C, RT1
from kalpha import alpha
from knamesw import MAPKW
del kh.L[:]

KTW = k92b.KTW

MAPK = MAPKW
KHMVm_H, KHMVm_C = tinst(KHMV_H, MAPK), tinst(KHMV_C, MAPK)
KHNPm_H, KHNPm_C = tinst(KHNP_H, M0), tinst(KHNP_C, M0)
mR = {"E": "t1", "G": "( ( U ` ( R ` t1 ) ) ` s )", "L": "( L' ` t1 )"}
KRt = tinst(tinst(KRECTY_H, mR), M0)
FAMS = FC[36]
PRE = "A. t1 e. %s " % NF
assert FAMS.startswith(PRE)
FAMB = FAMS[len(PRE):]
EQ = KRVR_C
VN = "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` t1 ) ) ) = (/)"
RO = "( R ` t1 ) e. _om"
assert FAMB == "( %s /\\ ( %s /\\ %s /\\ %s ) )" % (tstr(KRt), EQ, VN, RO)
# the facts assumed for every former
UR = "( ( U ` ( R ` t1 ) ) ` s ) e. ( ( KI ` %s ) ` <. s , <. ( _om X. { (/) } ) , U >. >. )" % RT1
ZS = [tinst(tinst(z, {"E": "t1"}), M0) for z in (Z1, Z2, Z3w, Z4, Z5)]
NMt = NMS(RT1, NS, YR1)
PERT = [UR] + ZS + [NMt]
ALLT = lambda l: "A. t1 e. %s %s" % (NF, l)
VNI = "A. e e. dom ( 1st ` D ) ( 2nd ` ( 2nd ` ( ( 1st ` D ) ` e ) ) ) = (/)"
_KRV = [l for l in leaves(KRVR_H) if "t1" not in l.split()]
_L = []
_HMTm, _HNk = tinst(HMTALL("V0"), MAPK), tinst(HN, M0)
for _l in (leaves(KHMVm_H) + leaves(KHNPm_H) + _KRV + [ALLT(l) for l in PERT] + [l for l in leaves(KRt) if "t1" not in l.split() and l not in (_HMTm, _HNk)] + [VNI]):
    if _l not in _L:
        _L.append(_l)
SGQ = "%s = %s" % (SGN, SGs)
assert SGQ in _L
_L.remove(SGQ)
KFAM_H = grp(_L)
KFAM_C = FAMS


def gen_kfamw():
    p = P("kfamw", "v2: for every former of the auxiliary block, krecty's hypotheses with the restored model and the restored recursor's value, krmall0's per-level fact about the recursors.")
    c = Ctx(p, KFAM_H)
    g = c.get
    used = set(c.H.split()) | set(KFAM_C.split())
    TV = [v for v in ("t0", "e0", "f1", "g0", "h0", "q0", "r0") if v not in used][0]
    # the level valuation's two spellings
    SGB = SGs[len("( n e. _om |-> "):-2]
    assert SGs == "( n e. _om |-> %s )" % SGB and SGN == "( n1 e. _om |-> %s )" % tinst(SGB, {"n": "n1"})
    sgq = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( n1 = n -> %s = %s )" % (tinst(SGB, {"n": "n1"}), SGB))], SGQ)], SGQ)
    # the model facts
    hm = kasm.apply(p, c, "khmvw", KHMVm_H, KHMVm_C, {})
    HMTm = tinst(HMTALL("V0"), MAPK)
    HJA = tinst(HJVALL("V0"), MAPK)
    assert KHMVm_C == "( %s /\\ %s )" % (HMTm, HJA)
    hmt = c.st("simpld", [hm], HMTm)
    hja = c.st("simprd", [hm], HJA)
    kn = kasm.apply(p, c, "khnpw", KHNPm_H, KHNPm_C, {})
    al, ya = alpha(p, YTI, YREN)
    assert ya == YTA
    kn2, KN2 = rw(p, c, kn, KHNPm_C, c.st("a1i", [al], "%s = %s" % (YTI, YTA)), YTI, YTA)
    HNk = tinst(HN, M0)
    assert KN2 == HNk
    KRl = leaves(KRt)
    assert HMTm in KRl and HNk in KRl

    def pt(ct):
        ch = [c.H, ct.H]
        L = lambda lab, st: up(p, lab, st, ch)
        tN = ct.get("%s e. %s" % (TV, NF))
        mt = {"t1": TV}
        fx = {}
        for l in PERT:
            fx[tinst(l, mt)] = rsp_at(p, ct, "t1", TV, NF, lambda t, l=l: tinst(l, {"t1": t}), ct.get(ALLT(l)), tN)
        fx[SGQ] = L(sgq, SGQ)
        fx[HMTm] = L(hmt, HMTm)
        fx[HNk] = L(kn2, HNk)
        HJt = [l for l in KRl if l.startswith("( -. t1 e. N -> ")][0]
        assert HJA == "A. t e. %s %s" % (NF, tinst(HJt, {"t1": "t"}))
        fx[tinst(HJt, mt)] = rsp_at(p, ct, "t", TV, NF, lambda t: tinst(HJt, {"t1": t}), L(hja, HJA), tN)
        z1 = fx[tinst(ZS[0], mt)]
        RTt = tinst(RT1, mt)
        assert tinst(ZS[0], mt) == "( %s e. KEx /\\ %s )" % (RTt, KPS(RTt, NS))
        fx["%s e. KEx" % RTt] = ct.st("simpld", [z1], "%s e. KEx" % RTt)
        fx[KPS(RTt, NS)] = ct.st("simprd", [z1], KPS(RTt, NS))
        kr = kasm.build(p, ct, tinst(KRt, mt), fx)
        eq = kasm.apply(p, ct, "krvrw", tinst(KRVR_H, mt), tinst(KRVR_C, mt), fx)
        vn = rsp_at(p, ct, "e", TV, "dom ( 1st ` D )", lambda e: "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) ) = (/)" % e, ct.get(VNI), tN)
        ro = rsp_at(p, ct, "e", TV, NF, lambda e: "( R ` %s ) e. _om" % e, ct.get(H_NR), tN)
        q = ct.st("3jca", [eq, vn, ro], tinst("( %s /\\ %s /\\ %s )" % (EQ, VN, RO), mt))
        return ct.st("jca", [kr, q], tinst(FAMB, mt))
    ral_intro(p, c, "t1", TV, NF, lambda t: tinst(FAMB, {"t1": t}), pt)
    p.done()


if __name__ == "__main__":
    gen_kfamw()
    open("k99d.msrc", "w").write("\n".join(kh.L) + "\n")
