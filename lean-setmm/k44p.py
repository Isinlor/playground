#!/usr/bin/env python3
"""Step 4c, M5 (k44, sixteenth part): the state of the induction hypotheses'
valuation after ` K ` fields of constructor ` J ` of a mutual block, for
` kmioih ` 's hypotheses (k30r for a mutual block).  ` kmihhi ` : k42k's
` kmihall ` stopped before ` kmias ` , keeping its fact ` HI ` ;
` kmiask ` : ` kmias ` at ` K ` : the state after ` K ` fields is a valuation
whose shift past the ` RRd ( K ) ` induction hypotheses is the fields'
valuation; ` kmvrbfv ` : k42n's ` kmvrbcoh ` stopped before ` kmvrbmin ` ,
with its facts about the tree's children, their values and the fields'
valuation ` FVS ` .  Writes k44p.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, KPS, up
from k13c import rsp_at
from k24a import KXT
import k41h as H
from k41b import MK, XK
from k42a import RRd, SQd
import k42f
import k42k
from k42k import KIHA_H, KIHA_C2, mSX
from k42j import xtshr
from k42c import fJ

HIf = tsub(k42f.HI(fJ), mSX)


def _src_kmihhi():
    src = inspect.getsource(k42k.gen_kmihall)
    src = src.replace("def gen_kmihall():", "def gen_kmihhi():", 1)
    a = src[src.index('    p = P("kmihall",'):src.index("\n    c = Ctx(p, KIHA_H)")]
    src = src.replace(a, '    p = P("kmihhi", "In the step of the value of a mutual block\'s recursor, each induction hypothesis\'s value lies in its type at every valuation '
                      'reached before it.")', 1)
    cut = "    mI = {"
    assert src.count(cut) == 1
    i = src.index(cut)
    return src[:i] + "    p.done()\n"


def gen_kmihhi():
    ns = dict(vars(k42k))
    ns.update(P=P)
    exec(_src_kmihhi(), ns)
    ns["gen_kmihhi"]()


KIHHI_C = HIf
IASs = lambda m: tsub(k42f.IAS(m), mSX)
RRK = RRd("D", "J", "K")
HSHs = "A. y e. _om ( %s ` ( %s +o y ) ) = ( W ` y )" % (IASs("K"), RRK)
KIASK_H = (KIHA_H, "K e. %s" % fJ)
KIASK_C = "( %s e. _om /\\ %s e. %s /\\ %s )" % (RRK, IASs("K"), D2, HSHs)


def gen_kmiask():
    p = P("kmiask", "The state of the valuation of the induction hypotheses' binders of a constructor of a mutual block after ` K ` fields is a valuation "
          "whose shift past the induction hypotheses of the first ` K ` fields is the valuation of the field binders.")
    c = Ctx(p, KIASK_H)
    g = c.get
    sU, ss, sW, sD, jM = g("U e. %s" % D3), g("s e. %s" % D1), g("W e. %s" % D2), g("D e. _V"), g("J e. %s" % k42k.Mm)
    kF = g("K e. %s" % fJ)
    from k40c import G3, g3_at
    fO, _, _ = g3_at(p, c, "J", jM, g(G3))
    ia = kasm.apply(p, c, "kmihall", KIHA_H, KIHA_C2, {})
    mkf = c.st("simpld", [ia], MK(fJ))
    hif = kasm.apply(p, c, "kmihhi", KIHA_H, KIHHI_C, {})
    ordf = c.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    kss = c.st("syl2anc", [ordf, kF, p.st("ordelss", [], "( ( Ord %s /\\ K e. %s ) -> K C_ %s )" % (fJ, fJ, fJ))], "K C_ %s" % fJ)
    sK = c.st("syl2anc", [kF, fO, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")

    def res(lab, A_, B_):
        return c.st("mpd", [lab, c.st("syl", [kss, p.st("ssralv", [], "( K C_ %s -> ( %s -> %s ) )" % (fJ, A_, B_))], "( %s -> %s )" % (A_, B_))], B_)
    mkK = res(mkf, MK(fJ), MK("K"))
    HIK = tsub(k42f.HI("K"), mSX)
    hiK = res(hif, HIf, HIK)
    mI = {"S": "s", "X": "W", "N": "K"}
    KIH = tinst((k42f.CTX_t, ("N e. _om", MK("N"), k42f.HI("N"))), mI)
    CLK = tsub(k42f.CL("K"), mSX)
    cl = kasm.apply(p, c, "kmias", KIH, CLK, {"K e. _om": sK, MK("K"): mkK, HIK: hiK})
    RRa, CHa = H.RR("J", "K"), H.CHF("J", "K")
    assert CLK == "%s e. %s" % (IASs("K"), KXT(CHa, RRa, "s", "W", "U"))
    CLA = "( %s e. %s /\\ %s )" % (H.SQF("J", "K"), XK, KPS(CHa, RRa))
    kq = c.st("syl2anc", [sK, mkK, p.st("kmseqf", [], "( ( K e. _om /\\ %s ) -> %s )" % (MK("K"), CLA))], CLA)
    sx = c.st("simpld", [kq], "%s e. %s" % (H.SQF("J", "K"), XK))
    kpc = c.st("simprd", [kq], KPS(CHa, RRa))
    rrO = c.st("syl", [sx, p.st("xp1st", [], "( %s e. %s -> %s e. _om )" % (H.SQF("J", "K"), XK, RRa))], "%s e. _om" % RRa)
    chK = c.st("syl", [sx, p.st("xp2nd", [], "( %s e. %s -> %s e. KEx )" % (H.SQF("J", "K"), XK, CHa))], "%s e. KEx" % CHa)
    sh = xtshr(p, c, "s", ss, "W", sW, "U", sU, CHa, chK, RRa, rrO, kpc, IASs("K"), cl, bv="y")
    iD = c.st("simpld", [sh], "%s e. %s" % (IASs("K"), D2))
    hs0 = c.st("simprd", [sh], "A. y e. _om ( %s ` ( %s +o y ) ) = ( W ` y )" % (IASs("K"), RRa))
    jO = c.st("syl2anc", [jM, g("%s e. _om" % k42k.Mm), p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (k42k.Mm, k42k.Mm))], "J e. _om")
    sq = c.st("syl3anc", [sD, c.st("elexd", [jO], "J e. _V"), c.st("elexd", [sK], "K e. _V"),
                          p.st("kmsqval", [], "( ( D e. _V /\\ J e. _V /\\ K e. _V ) -> %s = %s )" % (SQd("D", "J", "K"), H.SQF("J", "K")))], "%s = %s" % (SQd("D", "J", "K"), H.SQF("J", "K")))
    rr = c.st("fveq2d", [sq], "%s = %s" % (RRK, RRa))
    rrK = c.st("eqeltrd", [rr, rrO], "%s e. _om" % RRK)
    hs = c.st("mpbird", [hs0, c.st("syl", [rr, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (RRK, RRa, HSHs, "A. y e. _om ( %s ` ( %s +o y ) ) = ( W ` y )" % (IASs("K"), RRa)))],
                                   "( %s <-> A. y e. _om ( %s ` ( %s +o y ) ) = ( W ` y ) )" % (HSHs, IASs("K"), RRa))], HSHs)
    c.st("3jca", [rrK, iD, hs], KIASK_C)
    p.done()


# ------------------------------------------------------------------ kmvrbfv: kmvrbcoh's facts before kmvrbmin
import k42n


def _src_kmvrbfv():
    src = inspect.getsource(k42n.gen_kmvrbcoh)
    src = src.replace("def gen_kmvrbcoh():", "def gen_kmvrbfv():", 1)
    a = src[src.index('    p = P("kmvrbcoh",'):src.index("\n    c = Ctx(p, KVC_H)")]
    src = src.replace(a, '    p = P("kmvrbfv", "In the step of the value of a mutual block\'s recursor at a coherent tree: the tree\'s children and their values, and the '
                      'valuation ` FVS ` of the minor premise\'s field binders.")', 1)
    src = src.replace("    c = Ctx(p, KVC_H)", "    c = Ctx(p, KVFV_H)", 1)
    cut = "    # kvrbmin\n"
    assert src.count(cut) == 1
    i = src.index(cut)
    return src[:i] + "    c.st(\"3jca\", [c.st(\"3jca\", [fL, hf, hg], KVFV_C1), c.st(\"3jca\", [gL, fD, w1], KVFV_C2), c.st(\"3jca\", [w2, fshr, eta], KVFV_C3)], KVFV_C)\n    p.done()\n"


KVC_H = k42n.KVC_H
KVFV_H = (KVC_H[0], KVC_H[1], (KVC_H[2][1][0], KVC_H[2][2][0], KVC_H[2][2][2]))
assert KVFV_H[2][1] == k42n.SPJ and KVFV_H[2][0] == "%s e. _om" % k42n.Ks("J")
FVSn = k42n.FVS
YJJ = k42n.YJh("J")
KVFV_C1 = "( F e. LW /\\ %s /\\ %s )" % (k42n.HF, tinst(k42n.HG, {"O": "H"}))
KVFV_C2 = "( G e. LW /\\ %s e. %s /\\ %s )" % (FVSn, D2, tinst(k42n.W1, {"W": FVSn}))
FSHn = "A. r e. _om ( %s ` ( %s +o r ) ) = ( %s ` r )" % (FVSn, fJ, YJJ)
KVFV_C3 = "( %s /\\ %s /\\ %s )" % (tinst(k42n.W2, {"W": FVSn, "O": "H"}), FSHn, k42n.FETA)
KVFV_C = "( %s /\\ %s /\\ %s )" % (KVFV_C1, KVFV_C2, KVFV_C3)


def gen_kmvrbfv():
    ns = dict(vars(k42n))
    ns.update(P=P, KVFV_H=KVFV_H, KVFV_C=KVFV_C, KVFV_C1=KVFV_C1, KVFV_C2=KVFV_C2, KVFV_C3=KVFV_C3)
    exec(_src_kmvrbfv(), ns)
    ns["gen_kmvrbfv"]()


if __name__ == "__main__":
    gen_kmihhi()
    gen_kmiask()
    gen_kmvrbfv()
    open("k44p.msrc", "w").write("\n".join(kh.L) + "\n")
