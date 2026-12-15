#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), eighteenth part:
the state of the induction hypotheses' valuation after ` K ` fields, for
` kioih ` 's hypotheses.  ` kihhi ` : k28k's ` kihall ` stopped before
` kias ` , keeping its fact ` HI ` (each induction hypothesis's value lies
in its type at every valuation reached before it); ` kiask ` : ` kias ` at
` K ` (with ` MK ` and ` HI ` restricted to ` K ` ): the state after ` K `
fields is a valuation whose shift past the ` RRd ( K ) ` induction
hypotheses is the fields' valuation.  Writes k30r.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, KPS, up
from k13c import rsp_at
from k24a import KXT
import k27h as H
from k27a import MK, XK
from k28a import RRd, SQd
import k28i
import k28k
from k28k import KIHA_H, KIHA_C2, mSX, xtshr
from k28c import fJ

HIf = tsub(k28i.HI(fJ), mSX)


def _src_kihhi():
    src = inspect.getsource(k28k.gen_kihall)
    src = src.replace("def gen_kihall():", "def gen_kihhi():", 1)
    a = src[src.index('    p = P("kihall",'):src.index("\n    c = Ctx(p, KIHA_H)")]
    src = src.replace(a, '    p = P("kihhi", "In the step of the recursor\'s value, each induction hypothesis\'s value lies in its type at every valuation reached before it.")', 1)
    cut = "    mI = {"
    assert cut in src
    i = src.index(cut)
    return src[:i] + "    p.done()\n"


def gen_kihhi():
    ns = dict(vars(k28k))
    ns.update(P=P)
    exec(_src_kihhi(), ns)
    ns["gen_kihhi"]()


KIHHI_C = HIf
IASs = lambda m: tsub(k28i.IAS(m), mSX)
RRK = RRd("D", "J", "K")
HSHs = "A. y e. _om ( %s ` ( %s +o y ) ) = ( W ` y )" % (IASs("K"), RRK)
KIASK_H = (KIHA_H, "K e. %s" % fJ)
KIASK_C = "( %s e. _om /\\ %s e. %s /\\ %s )" % (RRK, IASs("K"), D2, HSHs)


def gen_kiask():
    p = P("kiask", "The state of the valuation of the induction hypotheses' binders after ` K ` fields is a valuation whose shift past the induction "
          "hypotheses of the first ` K ` fields is the valuation of the field binders.")
    c = Ctx(p, KIASK_H)
    g = c.get
    sU, ss, sW, sD, jM = g("U e. %s" % D3), g("s e. %s" % D1), g("W e. %s" % D2), g("D e. _V"), g("J e. %s" % k28k.Mm)
    kF = g("K e. %s" % fJ)
    from k24b import G3, g3_at
    fO, _, _ = g3_at(p, c, "J", jM, g(G3))
    ia = kasm.apply(p, c, "kihall", KIHA_H, KIHA_C2, {})
    mkf = c.st("simpld", [ia], MK(fJ))
    hif = kasm.apply(p, c, "kihhi", KIHA_H, KIHHI_C, {})
    ordf = c.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    kss = c.st("syl2anc", [ordf, kF, p.st("ordelss", [], "( ( Ord %s /\\ K e. %s ) -> K C_ %s )" % (fJ, fJ, fJ))], "K C_ %s" % fJ)
    sK = c.st("syl2anc", [kF, fO, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")

    def res(lab, A_, B_):
        return c.st("mpd", [lab, c.st("syl", [kss, p.st("ssralv", [], "( K C_ %s -> ( %s -> %s ) )" % (fJ, A_, B_))], "( %s -> %s )" % (A_, B_))], B_)
    mkK = res(mkf, MK(fJ), MK("K"))
    HIK = tsub(k28i.HI("K"), mSX)
    hiK = res(hif, HIf, HIK)
    mI = {"S": "s", "X": "W", "N": "K"}
    KIH = tinst((k28i.CTX_t, ("N e. _om", MK("N"), k28i.HI("N"))), mI)
    CLK = tsub(k28i.CL("K"), mSX)
    cl = kasm.apply(p, c, "kias", KIH, CLK, {"K e. _om": sK, MK("K"): mkK, HIK: hiK})
    RRa, CHa = H.RR("J", "K"), H.CHF("J", "K")
    assert CLK == "%s e. %s" % (IASs("K"), KXT(CHa, RRa, "s", "W", "U"))
    CLA = "( %s e. %s /\\ %s )" % (H.SQF("J", "K"), XK, KPS(CHa, RRa))
    kq = c.st("syl2anc", [sK, mkK, p.st("kseqf", [], "( ( K e. _om /\\ %s ) -> %s )" % (MK("K"), CLA))], CLA)
    sx = c.st("simpld", [kq], "%s e. %s" % (H.SQF("J", "K"), XK))
    kpc = c.st("simprd", [kq], KPS(CHa, RRa))
    rrO = c.st("syl", [sx, p.st("xp1st", [], "( %s e. %s -> %s e. _om )" % (H.SQF("J", "K"), XK, RRa))], "%s e. _om" % RRa)
    chK = c.st("syl", [sx, p.st("xp2nd", [], "( %s e. %s -> %s e. KEx )" % (H.SQF("J", "K"), XK, CHa))], "%s e. KEx" % CHa)
    sh = xtshr(p, c, "s", ss, "W", sW, "U", sU, CHa, chK, RRa, rrO, kpc, IASs("K"), cl, bv="y")
    iD = c.st("simpld", [sh], "%s e. %s" % (IASs("K"), D2))
    hs0 = c.st("simprd", [sh], "A. y e. _om ( %s ` ( %s +o y ) ) = ( W ` y )" % (IASs("K"), RRa))
    jO = c.st("syl2anc", [jM, g("%s e. _om" % k28k.Mm), p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (k28k.Mm, k28k.Mm))], "J e. _om")
    sq = c.st("syl3anc", [sD, c.st("elexd", [jO], "J e. _V"), c.st("elexd", [sK], "K e. _V"),
                          p.st("ksqval", [], "( ( D e. _V /\\ J e. _V /\\ K e. _V ) -> %s = %s )" % (SQd("D", "J", "K"), H.SQF("J", "K")))], "%s = %s" % (SQd("D", "J", "K"), H.SQF("J", "K")))
    rr = c.st("fveq2d", [sq], "%s = %s" % (RRK, RRa))
    rrK = c.st("eqeltrd", [rr, rrO], "%s e. _om" % RRK)
    hs = c.st("mpbird", [hs0, c.st("syl", [rr, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (RRK, RRa, HSHs, "A. y e. _om ( %s ` ( %s +o y ) ) = ( W ` y )" % (IASs("K"), RRa)))],
                                   "( %s <-> A. y e. _om ( %s ` ( %s +o y ) ) = ( W ` y ) )" % (HSHs, IASs("K"), RRa))], HSHs)
    c.st("3jca", [rrK, iD, hs], KIASK_C)
    p.done()



# ------------------------------------------------------------------ kvrbfv: kvrbcoh's facts before kvrbmin
import k28n


def _src_kvrbfv():
    src = inspect.getsource(k28n.gen_kvrbcoh)
    src = src.replace("def gen_kvrbcoh():", "def gen_kvrbfv():", 1)
    a = src[src.index('    p = P("kvrbcoh",'):src.index("\n    c = Ctx(p, KVC_H)")]
    src = src.replace(a, '    p = P("kvrbfv", "In the step of the recursor\'s value at a coherent tree: the tree\'s children and their values, and the valuation ` FVS ` of the minor premise\'s field binders.")', 1)
    src = src.replace("    c = Ctx(p, KVC_H)", "    c = Ctx(p, KVFV_H)", 1)
    cut = "    # kvrbmin\n"
    assert cut in src
    i = src.index(cut)
    return src[:i] + "    c.st(\"3jca\", [c.st(\"3jca\", [fL, hf, hg], KVFV_C1), c.st(\"3jca\", [gL, fD, w1], KVFV_C2), c.st(\"3jca\", [w2, c.st(\"simprd\", [fsh], FSH), eta], KVFV_C3)], KVFV_C)\n    p.done()\n"


KVC_H = k28n.KVC_H
KVFV_H = (KVC_H[0], KVC_H[1], (KVC_H[2][1][0], KVC_H[2][2][0]))
assert KVFV_H[2][1] == k28n.SPJ and KVFV_H[2][0] == "%s e. _om" % k28n.Ks("J")
FVSn = k28n.FVS
MOh = k28n.MOh
YJJ = k28n.YJh("J")
KVFV_C1 = "( F e. LW /\\ %s /\\ %s )" % (k28n.HF, tinst(k28k.HG, {"O": MOh}))
KVFV_C2 = "( G e. LW /\\ %s e. %s /\\ %s )" % (FVSn, D2, tinst(k28k.W1, {"W": FVSn}))
FSHn = "A. r e. _om ( %s ` ( %s +o r ) ) = ( %s ` r )" % (FVSn, fJ, YJJ)
KVFV_C3 = "( %s /\\ %s /\\ %s )" % (tinst(k28k.W2, {"W": FVSn, "O": MOh}), FSHn, k28n.FETA)
KVFV_C = "( %s /\\ %s /\\ %s )" % (KVFV_C1, KVFV_C2, KVFV_C3)


def gen_kvrbfv():
    ns = dict(vars(k28n))
    ns.update(P=P, KVFV_H=KVFV_H, KVFV_C=KVFV_C, KVFV_C1=KVFV_C1, KVFV_C2=KVFV_C2, KVFV_C3=KVFV_C3, FSH=FSHn)
    exec(_src_kvrbfv(), ns)
    ns["gen_kvrbfv"]()


if __name__ == "__main__":
    gen_kihhi()
    gen_kiask()
    gen_kvrbfv()
    open("k30r.msrc", "w").write("\n".join(kh.L) + "\n")
